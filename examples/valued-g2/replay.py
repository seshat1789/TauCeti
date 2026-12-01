"""Replay the finite-type classification with lake env python examples/valued-g2/replay.py."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--global-dimension", action="store_true",
                        help="also check Tau Ceti's categorical global dimension after building its module")
    options = parser.parse_args()
    sources = [here.parent / "valued-b2" / filename for filename in (
        "QuadraticSpeciesClassification.lean", "QuadraticTriangularModules.lean")]
    sources.extend(here / (module + ".lean") for module in (
        "SpeciesBaseReflection", "SpeciesExtensionReflection", "SpeciesReflectionIndecomposables",
        "CubicSpeciesClassification", "CubicSpeciesChecks", "CubicTriangularModules",
        "FieldSpeciesFiniteType", "FieldTriangularFiniteType", "FieldSpeciesChecks"))
    sources.append(here / "HereditaryTriangularModules.lean")
    if options.global_dimension:
        sources.append(here / "TriangularGlobalDimension.lean")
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
