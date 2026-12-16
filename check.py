"""Run both integer verifiers and all signed positive and negative controls."""
import subprocess as sp
from pathlib import Path
import json
import sys

def main():
    root=Path(__file__).resolve().parent
    for k in json.loads((root/'verification.json').read_text())['cases']:
        print('Forbidden matching size',k,flush=True)
        sp.run([sys.executable,'-B',str(root/f'certificates/{k}/test_certificate.py')],check=True)
if __name__=='__main__':main()
