"""Reproduce the research tables without writing to the supplied package.
The default is offline. To start from source files, supply --raw DIRECTORY.
No retrieval, software installation or execution of downloaded code here."""
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "src"
TABLES = ROOT / "tables"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path)
    parser.add_argument("--manifest", action="store_true",
                        help="First check SHA256SUMS from the software release")
    parser.add_argument("--rscript", type=Path, help="Optional Rscript executable, requires --raw")
    parser.add_argument("--pillow-python", type=Path, help="Interpreter with Pillow, requires --raw")
    parser.add_argument("--lean", type=Path, help="Optional Lean 4.37.1 SDK directory")
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit("Python 3.11+ with assertions enabled required")
    if args.manifest:
        listed = set()
        for item in (ROOT / "SHA256SUMS").read_text().splitlines():
            expected_hash, name = item.split("  ", 1)
            p = (ROOT / name).resolve(strict=True)
            if not p.is_relative_to(ROOT) or p in listed or sha(p) != expected_hash:
                raise ValueError("Manifest check failed for " + name)
            listed.add(p)
        if not {ROOT / name for name in ["paper.sha256", "replay.py", "guide-ru.html", "CITATION.cff"]} <= listed:
            raise ValueError("Required entry missing")
        print("PASS manifest", len(listed), "files", flush=True)
    if (args.rscript or args.pillow_python) and not args.raw:
        parser.error("source checks require --raw")
    raw = str(args.raw.resolve(strict=True)) if args.raw else "--derived"
    print("Input mode:", "from raw files" if args.raw else "from the pinned 202-row ledger", flush=True)
    with tempfile.TemporaryDirectory(prefix="rmr-check-") as location:
        dest = Path(location)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1",
                   OMP_NUM_THREADS="1", LC_ALL="C")

        def run(*cmd):
            subprocess.run(cmd, check=True, cwd=dest, env=env)

        def py(name, *extra):
            run(sys.executable, "-ESB", SOURCE / (name + ".py"), *extra)

        py("inputs", raw, dest)
        py("compare", raw, dest)
        py("study", raw, dest)
        py("certificates", raw, dest)
        py("stress", raw, dest)
        py("check_witnesses", dest)
        py("extension", dest)
        py("atlas", dest)
        py("contrasts", dest)
        py("revisions", dest)
        py("check_pairs", dest)
        py("reader_tables", dest, dest / "data.tex")
        if sha(dest / "data.tex") != sha(ROOT / "article"/"data.tex"):
            raise ValueError("Changed numerical appendix")
        py("priority", dest)
        py("window_check", dest)
        py("orders")
        for script in ["examples", "test_calendar", "test_connect", "test_profiles", "rank_check",
                       "order_oracle", "ordering_examples", "test_singletons"]:
            py(script)
        if args.rscript:
            run(args.rscript.resolve(), "--vanilla", SOURCE / "independent.R", raw, ROOT / "inputs", dest)
        if args.pillow_python:
            run(args.pillow_python.resolve(), "-IB", SOURCE / "pixels.py", raw, dest)
        files = {p.name for p in TABLES.iterdir() if p.is_file() and not p.name.startswith(".")}
        csv_names = ("budgets cases common components contrasts database design differences extension four joint "
                     "pixel_check profiles rectangles replica runs section shifts subset supplement")
        expected = {name + ".csv" for name in csv_names.split()} | {"witnesses.jsonl", "by_hand.json", "priority.json"}
        if files != expected:
            raise ValueError(sorted(files ^ expected))
        if not args.pillow_python:
            files.discard("pixel_check.csv")
        for name in sorted(files):
            if sha(dest / name) != sha(TABLES / name):
                raise ValueError("Changed output " + name)
        py("guide", dest / "guide-ru.html")
        if sha(dest / "guide-ru.html") != sha(ROOT / "guide-ru.html"):
            raise ValueError("Changed guide")
        if args.lean:
            py("lean_check", args.lean.resolve(strict=True))
        print("PASS", len(files), "tables match byte for byte")


if __name__ == "__main__":
    main()
