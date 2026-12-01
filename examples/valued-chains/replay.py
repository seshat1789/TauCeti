"""Rebuild the chain proofs and run the independent finite-field checks."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-deps",action="store_true",help="build the pinned Mathlib imports first")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    sources = {p.stem:p for p in here.glob("*.lean")}
    quad = here.parent/"valued-b2"/"QuadraticSpeciesClassification.lean"
    sources[quad.stem] = quad
    done,imports,order = set(),set(),[]
    def visit(name):
        if name in done:
            return
        path = sources[name]
        for dep in re.findall(r"^import ([\w.]+)$",path.read_text(encoding="utf-8"),flags=re.M):
            if dep in sources:
                visit(dep)
            else:
                imports.add(dep)
        done.add(name)
        order.append(path)
    for name in sorted(sources):
        visit(name)
    if args.build_deps:
        subprocess.run(["lake","build",*sorted(imports)],cwd=here.parents[1],check=True)
    with TemporaryDirectory() as output:
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(p for p in (output,os.environ.get("LEAN_PATH")) if p))
        for p in order:
            print("Checking",p.stem,flush=True)
            subprocess.run(["lean","-DwarningAsError=true","--root="+str(p.parent),"-o",
                            str(Path(output)/(p.stem+".olean")),str(p)],env=env,check=True)
    for script,extra in [("certify.py",["--rank","8","--all-orientations-through","8"]),
                         ("orbit_check.py",[]),("full_flags.py",[])]:
        subprocess.run([sys.executable,"-B",here/script,*extra],check=True)


if __name__=="__main__":
    main()
