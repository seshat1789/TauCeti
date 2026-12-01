"""Reproduce the algebra-lifting proofs from a checkout of the accompanying research revision."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-deps", action="store_true", help="build the imported project and Mathlib modules using Lake")
    options = parser.parse_args()
    here = Path(__file__).resolve().parent
    sources = {p.stem: p for p in here.glob("*.lean")}
    imports = {m: re.findall(r"^import ([\w.]+)$", p.read_text(encoding="utf-8"), flags=re.M)
               for m, p in sources.items()}
    if options.build_deps:
        dependencies = sorted({d for ds in imports.values() for d in ds if d not in sources})
        subprocess.run(["lake", "build", *dependencies], cwd=here.parents[1], check=True)
    with TemporaryDirectory() as output:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(p for p in (output, os.environ.get("LEAN_PATH")) if p))
        done = set()

        def verify(module):
            if module in done:
                return
            for dependency in imports[module]:
                if dependency in sources:
                    verify(dependency)
            print("Checking", module, flush=True)
            subprocess.run(["lean", "-DwarningAsError=true", "--root=" + str(here),
                            "-o", str(Path(output) / (module + ".olean")), str(sources[module])], env=env, check=True)
            done.add(module)

        for module in sorted(sources):
            verify(module)
    subprocess.run([sys.executable, here / "arithmetic.py"], check=True)


if __name__ == "__main__":
    main()
