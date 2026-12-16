#!/usr/bin/env python3
"""Regenerate the large Lean data files deterministically and compare all source hashes."""
import argparse
from pathlib import Path
import tempfile
import hashlib
import json
import subprocess as sp
import sys
import shutil
import re

root = Path(__file__).resolve().parent
formal = root / 'formal'
record = json.loads((root / 'verification.json').read_text(encoding='utf-8'))
files = record['evidence']
def sha(f):
    with f.open('rb') as src:
        return hashlib.file_digest(src,'sha256').hexdigest()
def valid(n,p):
    return p.is_file() and n in files and sha(p)==files[n]['source']
def check_or_build(k, check=False):
    names={n for n in files if files[n].get('expanded')==k}
    if not names:
        raise ValueError(f'No generated modules for k={k}')
    have=set()
    for n in sorted(names):
        p=formal/(n+'.lean')
        if not p.exists(): continue
        if not valid(n,p):
            raise ValueError(f'Refusing to overwrite a different source file: {p}')
        have.add(n)
    if have!=names or check:
        with tempfile.TemporaryDirectory(prefix='expanded-') as td:
            out=Path(td)
            sp.run([sys.executable,'-B',str(root/'ci'/'generate.py'),str(k),str(out),
                    str(root/f'certificates/{k}/path_5_{k}.txt.gz')],check=True)
            generated={p.stem for p in out.glob('*.lean')}
            if generated!=names: raise ValueError('Module list mismatch')
            for n in sorted(names):
                p=out/(n+'.lean')
                if not valid(n,p): raise ValueError(f'Source hash mismatch: {p}')
            for n in sorted(names-have):
                with (out/(n+'.lean')).open('rb') as src,(formal/(n+'.lean')).open('xb') as dst:
                    shutil.copyfileobj(src,dst)
    print(f'k={k}   verified {len(names)} generated Lean data modules',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true',help='Regenerate even if the existing hashes agree.')
    args=ap.parse_args()
    if any(not re.fullmatch('[A-Za-z][A-Za-z0-9_]*',key) for key in files):
        raise ValueError('Unexpected module name')
    for k in record['cases']:
        check_or_build(k,args.check)
    got={p.stem for p in formal.glob('*.lean')}
    if got!=files.keys():raise ValueError('Unexpected source inventory: '+repr(got^files.keys()))
    for n in sorted(got):
        if not valid(n,formal/(n+'.lean')):raise ValueError('Source hash mismatch: '+n)
    print(f'{len(got)} Lean source modules match the manifest.')
