"""Replay the finite-type classification with lake env python examples/valued-g2/replay.py."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    sources = [here.parent / "valued-b2" / filename for filename in (
        "QuadraticSpeciesClassification.lean", "QuadraticTriangularModules.lean")]
    sources.extend(here / (module + ".lean") for module in (
        "SpeciesBaseReflection", "SpeciesExtensionReflection", "SpeciesReflectionIndecomposables",
        "CubicSpeciesClassification", "CubicSpeciesChecks", "CubicTriangularModules",
        "FieldSpeciesFiniteType", "FieldTriangularFiniteType", "FieldSpeciesChecks"))
    with TemporaryDirectory() as output:
        paths = [output, os.environ.get("LEAN_PATH", "")]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(p for p in paths if p))
        for source in sources:
            subprocess.run(["lean", "-DwarningAsError=true", "--root=" + str(source.parent),
                            "-o", str(Path(output) / (source.stem + ".olean")), str(source)],
                           env=env, check=True)
    subprocess.run([sys.executable, here / "cubic_orbits.py"], check=True)


if __name__ == "__main__":
    main()
