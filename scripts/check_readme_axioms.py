#!/usr/bin/env python3
"""Verify README.md axiom claims match live `lake env lean VerifyAxioms.lean` output."""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    candidate = Path.home().joinpath(".elan", "bin", "lake.exe" if sys.platform == "win32" else "lake")
    if candidate.exists():
        return str(candidate)
    return "lake"


def main() -> int:
    proc = subprocess.run(
        [find_lake(), "env", "lean", "VerifyAxioms.lean"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print("VerifyAxioms.lean failed:", proc.stdout, proc.stderr, file=sys.stderr)
        return 1

    out = proc.stdout + "\n" + proc.stderr
    # Normalize multi-line axiom lists
    norm = re.sub(r"\n\s+", " ", out)
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", norm)
    zero_entries = re.findall(r"'([^']+)' does not depend on any axioms", norm)
    all_entries = [(n, ax) for n, ax in entries] + [(n, "") for n in zero_entries]
    if len(all_entries) < 45:
        print(f"Expected >= 45 audited theorems in VerifyAxioms.lean, got {len(all_entries)}", file=sys.stderr)
        return 1

    readme = ROOT.joinpath("README.md").read_text(encoding="utf-8")
    for name, ax_str in all_entries:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = axs - ALLOWED_AXIOMS
        if disallowed:
            print(f"DISALLOWED AXIOMS on {name}: {sorted(disallowed)}", file=sys.stderr)
            return 1
        if name not in readme:
            print(f"README.md is missing audited theorem name: {name}", file=sys.stderr)
            return 1

    print(f"[OK] README axiom guard passed: all {len(all_entries)} audited theorems verified within {sorted(ALLOWED_AXIOMS)}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
