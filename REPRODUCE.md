# Reproducing the RMR1 analysis

Run from the extracted package. Use a disposable directory for any regenerated files. The numerical replay creates a new temporary directory and checks all its results against the supplied files. It does not write to the distribution. Never use Python's optimization flag, which disables assertions.

## Offline numerical replay

```sh
python3 -IB replay.py --manifest
```

Python 3.11 or later with its standard library is sufficient. If the system python3 is older, use the full interpreter name such as python3.14 in all examples. The reference interpreter was CPython 3.14.7. This command checks the package hashes, recomputes the analyses from the derived ledger and supplied coordinates, verifies all endpoint witnesses, runs the small-instance falsification suite, compares 22 files byte for byte and regenerates the numerical appendix and the self-contained Russian reader. Only the independent pixel check requires source images. No network calls, package installations, OpenResearch access or external solvers are required.

## Rebuild from originals

The five input hashes and URLs are in [inputs/sources.json](inputs/sources.json). The default replay never invokes the retrieval helper. To request just these public files in a new folder outside this distribution, use the following commands.

```sh
raw_dir="$(mktemp -d)"
python3 -IB src/acquire.py "$raw_dir"
python3 -IB replay.py --manifest --raw "$raw_dir"
```

The helper needs curl. It rejects different bytes, including images re-encoded by the original CDN. A different file cannot silently stand in for the referenced version. The SQLite reader checks the byte count and hash before use and opens the file in immutable read-only mode. The archived JSON provides source context only. It is not a second cohort. The independently rendered data ledger, rather than a copy of the upstream database or the full images, is included in the distribution.

For an additional independent check use a Python environment with Pillow, R with its standard distribution, and the SQLite command-line client supporting safe and read-only flags. The R helper uses a POSIX shell environment and /dev/null. From the same directory as above run the following.

```sh
python3 -IB replay.py --manifest --raw "$raw_dir" \
  --pillow-python "$(command -v python3)" --rscript "$(command -v Rscript)"
```

If Pillow is in a different interpreter, supply its path instead. The full command compares 23 data files. [Independent R](src/independent.R) extracts the ledger again via a separate SQLite client, derives time bounds and eligibility, enumerates date multisets in the fixed female calendar blocks and checks the exact 25 conditional supports. [Pixel test](src/pixels.py) checks the local color and center of the marked strokes. It does not assign the legend or choose the panels.

## Exact-count checks only

From the extracted root the following commands run the bridge and order tests without the source database.

```sh
python3 -ESB src/test_singletons.py
python3 -ESB src/ordering_examples.py
python3 -ESB src/order_oracle.py
python3 -ESB src/window_check.py tables
```

The first command prints the three grid results and exercises the sharp family. The second includes the failed greedy choices with one hit. The third checks reachability and transformations by a different enumeration. The fourth reads the supplied D tables and identifies which hypotheses are met in each female arm. These tasks also run in the normal replay.

## Formal checks

Only Lean 4.37.1 and its bundled Init are used. With that release selected, the following invokes the compiler, the independent imported contracts, negative controls and leanchecker in a fresh temporary directory.

```sh
python3 -IB src/lean_check.py "$(lean --print-prefix)"
```

Alternatively add the same SDK directory as the value of `--lean` to either replay command. The checker compiles the 20 content modules and [Contracts](formal/Contracts.lean). It rejects nonstandard axioms, missing inventory entries, modified test signatures and diagnostic failures. The final line must report 178 contracts. Lean release 4.37.1 was tested at commit 6be762c4573d467cf3159beda61a8e74cc269a36. No compiled object is required or shipped. See [scope and assumptions](VERIFICATION.md) before interpreting this test.

## Figures and paper

Use an expendable extracted copy for rendering. Tectonic can use local TeX resources only with the options below. The numerical replay does not need any TeX files installed.

```sh
python3 -B article/figs/draw.py
cd article
tectonic --only-cached --untrusted --keep-logs paper.tex
```

The reference rendering used Tectonic 0.17.0, Matplotlib 3.11.2 and NumPy 2.4.6. The four data figures are supplied as vector files. Figure 5 is drawn directly in the TeX source for Appendix A. The figure script is optional if only typesetting the paper. The target for comparison is the PDF linked in [README.md](README.md), with SHA-256 in [paper.sha256](paper.sha256). TeX resource versions and local fonts affect byte-level equality. Review rendered pages, references, margins and extracted text when rebuilding on a different host. The figure helper is distributed with its [upstream license](article/figs/ORX-LICENSE.txt).

## File map

| Source | Purpose |
| --- | --- |
| [inputs.py](src/inputs.py) | Source parsing, time policies, rational pixel boxes |
| [dag.py](src/dag.py) | Whole-curve feasibility, lifting, endpoint costs, integer support |
| [study.py](src/study.py) | Case registry, component counts, joint sets, role and date witnesses |
| [check_witnesses.py](src/check_witnesses.py) | Direct tests independent of graph transitions |
| [compare.py](src/compare.py) | Recompute the 1,080 starting specifications. Its optional comparison mode uses historical local tables and is not part of the portable replay |
| [stress.py](src/stress.py) | Four inequalities, budget scan, date perturbations, design-only and male checks |
| [certificates.py](src/certificates.py) | Short endpoint constructions and numerical demonstration |
| [extension.py](src/extension.py) | Test full selection against direct paths and the unit-slope subclass |
| [priority.py](src/priority.py) | Compressed rank-event decision algorithm and adversarial checks |
| [atlas.py](src/atlas.py) | Build and check every submaximal pair in the primary dated female arms |
| [singletons.py](src/singletons.py) | Theorem 8A. Build the event graph with at most one extra edge and sort by current indegrees |
| [test_singletons.py](src/test_singletons.py) | Compare literal continued profiles, complete words and prefix checks, with padding and impossible controls |
| [ordering_examples.py](src/ordering_examples.py) | Literal tests of the printed counterexamples |
| [order_oracle.py](src/order_oracle.py) | Independent generation of families, interval reachability and edits between successful words |
| [window_check.py](src/window_check.py) | Check the actual window widths, rank events and fixed counts at day 999 |
| [orders.py](src/orders.py) | Direct valid order search, priority, insertions, adjacent swaps |
| [check_pairs.py](src/check_pairs.py) | Check the two primary calendars independently using integer shifts on the two complete arm supports |
| [contrasts.py](src/contrasts.py) | Exact projection of the difference of two arm supports at fixed survivor differences |
| [reader_tables.py](src/reader_tables.py) | Rebuild Appendix B before selecting a plot denominator |
| [revisions.py](src/revisions.py) | Adversarial examples including the first-passage ambiguity |
| [guide.py](src/guide.py) | Rebuild the Russian reader from the template and tables |

The exact order of the scripts and flags is recorded in [replay.py](replay.py). The empirical results use the archived tables. The guide also regenerates the synthetic seven-record illustration. No null model is simulated to estimate an intervention effect.
