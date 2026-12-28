"""Retrieve only the identified public RMR1 files in a new local copy.

Network access is explicit and never used by the numerical replay.
"""
from pathlib import Path
from hashlib import sha256,sha1
from urllib.parse import urlsplit
import json,subprocess,sys
HERE=Path(__file__).resolve().parent.parent
def acquire(destination):
    destination=Path(destination)
    destination.mkdir(parents=True,exist_ok=True)
    assert not destination.is_symlink()
    manifest=json.loads((HERE/'inputs'/'sources.json').read_text())
    verified = []
    for entry in manifest:
        name=entry['name'];url=entry['url']
        assert name in ('mouse_study.db','group_description.csv','survival_data.json','short-F.jpg','short-M.jpg')
        link=urlsplit(url);assert link.scheme=='https'
        assert url.startswith('https://raw.githubusercontent.com/levfoundation/rmr1/80de8e5edde9597857690c872bdabf52bd8c6652/data/') or url.startswith('https://i0.wp.com/levf.org/wp-content/uploads/2026/04/')
        p=destination/name
        assert not p.is_symlink()
        if p.exists():
            blob=p.read_bytes()
        else:
            proc=subprocess.run(['curl','-qfsSL','--proto','=https','--proto-redir','=https','--max-redirs','4','--retry','1','--connect-timeout','9','--max-time','35','--max-filesize','1200000','--',url],capture_output=True)
            if proc.returncode:
                print(name,'not retrieved',proc.returncode,flush=True);continue
            blob=proc.stdout
        h=sha256(blob).hexdigest()
        if len(blob)!=entry['bytes']or h!=entry['sha256']:
            print(name,'different bytes',len(blob),h,flush=True);continue
        if 'git_blob'in entry:
            assert sha1(('blob %d\0'%len(blob)).encode()+blob).hexdigest()==entry['git_blob']
        if not p.exists():
            with p.open('xb') as f:f.write(blob)
        verified.append(name)
        print('OK',name,len(blob),h,flush=True)
    if verified != [r['name'] for r in manifest]:
        raise ValueError("Some pinned sources unavailable or mismatched. No replacements accepted.")
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:raise SystemExit('Run with assertions and a directory for the original files')
    acquire(sys.argv[1])
