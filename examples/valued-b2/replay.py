"""Run from the fork checkout with `lake env python examples/valued-b2/replay.py`."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().parent
    with TemporaryDirectory() as output:
        paths = [output, os.environ.get("LEAN_PATH", "")]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(p for p in paths if p))
        for module in ["QuadraticSpeciesClassification", "QuadraticTriangularModules"]:
            subprocess.run(["lean", "-DwarningAsError=true", "--root=" + str(source), "-o",
                            str(Path(output) / f"{module}.olean"), str(source / f"{module}.lean")],
                           env=env, check=True)
    subprocess.run([sys.executable, str(source / "check_orbits.py")], check=True)


if __name__ == "__main__":
    main()
