"""Run from the fork checkout with `lake env python examples/valued-b2/replay.py`.

To include the existing Tau Ceti mesh, first build its project module with
`lake build TauCeti.Examples.RepresentationTheory.ArtinAlgebra.RealComplexTriangular`, then
run `lake env python examples/valued-b2/replay.py --mesh`.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mesh", action="store_true", help="check the public real–complex mesh adapter")
    options = parser.parse_args()
    source = Path(__file__).resolve().parent
    with TemporaryDirectory() as output:
        paths = [output, os.environ.get("LEAN_PATH", "")]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(p for p in paths if p))
        modules = ["QuadraticSpeciesClassification", "QuadraticTriangularModules"]
        if options.mesh:
            modules.append("RealComplexMeshBlocks")
        for module in modules:
            flags = ["-DwarningAsError=true"]
            if module == "RealComplexMeshBlocks":
                flags.extend(["-Dlinter.mathlibStandardSet=true", "-Dlinter.unusedVariables.analyzeTactics=true",
                              "-Dlinter.style.longFile=1500", "-Dlinter.style.longFileDefValue=1500",
                              "-Dlinter.style.header=true"])
            subprocess.run(["lean", *flags, "--root=" + str(source), "-o",
                            str(Path(output) / f"{module}.olean"), str(source / f"{module}.lean")],
                           env=env, check=True)
        if options.mesh:
            audits = ["firstVertex_isTarget", "secondVertex_isIdentity", "meshVertex_isCoordinate",
                      "cokernel_π_isoImag_hom"]
            audit_file = Path(output) / "Audit.lean"
            audit_file.write_text("import RealComplexMeshBlocks\n" + "".join(
                f"#print axioms ColumnComparison.{name}\n" for name in audits), encoding="utf-8")
            subprocess.run(["lean", str(audit_file)], env=env, check=True)
    subprocess.run([sys.executable, str(source / "check_orbits.py")], check=True)


if __name__ == "__main__":
    main()
