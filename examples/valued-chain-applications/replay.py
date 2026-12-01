"""Rebuild the chain applications, then cross-check the finite classification."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-deps',action='store_true',help='build pinned Mathlib dependencies first')
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    own={p.stem:p for p in here.glob('*.lean')}
    inputs=dict(own)
    for sibling in ['valued-chains','valued-b2']:
        for path in (here.parent/sibling).glob('*.lean'):
            if path.stem in inputs:
                raise ValueError(f'Ambiguous module name {path.stem}.')
            inputs[path.stem]=path
    order,finished,external=[],set(),set()
    def visit(name):
        if name in finished:
            return
        path=inputs[name]
        for dep in re.findall(r'^import ([\w.]+)$',path.read_text(encoding='utf-8'),flags=re.M):
            if dep in inputs:
                visit(dep)
            else:
                external.add(dep)
        finished.add(name)
        order.append(path)
    for name in sorted(own):
        visit(name)
    if args.build_deps:
        subprocess.run(['lake','build',*sorted(external)],cwd=here.parents[1],check=True)
    with TemporaryDirectory() as output:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(p for p in (output,os.environ.get('LEAN_PATH')) if p))
        for p in order:
            print('Checking',p.stem,flush=True)
            subprocess.run(['lean','-DwarningAsError=true','--root='+str(p.parent),'-o',
                            str(Path(output)/(p.stem+'.olean')),str(p)],env=env,check=True)
    for script in ('check_finite.py','matrix_audit.py','audit.py'):
        subprocess.run([sys.executable,'-B',here/script],check=True)


if __name__=='__main__':
    main()
