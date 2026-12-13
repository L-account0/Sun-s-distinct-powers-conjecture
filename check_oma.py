"""Check the optional Open Math Agents integration against a local checkout."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROBLEM = "arxiv-1811.10503"
SUFFIXES = ("", ".R2", ".R2.H2.R1", ".R2.H2.R1.H1.R1", ".R2.H2.R1.H1.R1.H2.R1")
EXPECTED = {
    "SunDistinctPowers.parity", "SunDistinctPowers.large_orders", "OMA.solution",
    "SunAudit.eight", "SunAudit.nine", "SunAudit.via_children", "SunAudit.remaining",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(checkout, work):
    env = os.environ.copy()
    paths = [str(work)] + [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(paths)
    sources = []
    for suffix in SUFFIXES:
        base = PROBLEM + suffix
        folder, prefix = ("reductions", "OMAReductions/R_") if suffix else ("statements", "OMAStatements/S_")
        src = checkout / folder / (base + ".lean")
        dst = work / (prefix + base.replace("-", "_").replace(".", "_") + ".lean")
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(src, dst)
        sources.append(dst.relative_to(work))
    for name in ("SunDistinctPowers.lean", "SunMiddle.lean", "Audit.lean"):
        shutil.copyfile(ROOT / name, work / name)
        sources.append(Path(name))

    for src in sources:
        print(f"Checking {src}", flush=True)
        cmd = ["lean", "-j1", "-o", str(src.with_suffix(".olean")), str(src)]
        result = subprocess.run(cmd, cwd=work, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)

    # Audit.lean prints the axiom dependencies of every declaration listed above.
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    if {name for name, _ in reports} != EXPECTED:
        raise SystemExit("Incomplete or unexpected axiom report")
    for name, axioms in reports:
        extra = set(map(str.strip, axioms.split(","))) - ALLOWED
        if extra:
            raise SystemExit(f"{name} depends on unexpected axioms {sorted(extra)}")
    print("All seven axiom checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Path to a trusted open-math-agents checkout")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(args.checkout.resolve(), Path(tmp))
