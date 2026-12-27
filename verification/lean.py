"""Build the project and check axiom coverage with the pinned Lean toolchain."""
from collections import Counter
from pathlib import Path
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1] / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = sorted((ROOT / "DeepSleep").glob("*.lean"))
DECL = re.compile(r"^(?:@\[[^\n]*?\]\s+)?(?:theorem|lemma)\s+([^\s({:]+)", re.M)
IMPORT = re.compile(r"^(?:public )?import (Mathlib\.[\w.]+)$", re.M)
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M)


def lake(*args, capture=False, replay=False):
    env = os.environ.copy()
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    if replay:
        env["LEAN_NUM_THREADS"] = "1"
    else:
        env.setdefault("LEAN_NUM_THREADS", "3")
    print("+ lake", *args, flush=True)
    run = subprocess.run(["lake", *args], cwd=ROOT, env=env, text=True,
                         stdout=subprocess.PIPE if capture else None)
    if capture:
        print(run.stdout, end="", flush=True)
    run.check_returncode()
    return run.stdout


def check_sources():
    # All project public theorems use one of these two namespaces.
    expected, imports = set(), set()
    for path in MODULES:
        source = path.read_text(encoding="utf-8")
        namespace = "Exponential" if path.stem == "Core" else "RealModel"
        expected.update(f"DeepSleep.{namespace}.{name}" for name in DECL.findall(source))
        imports.update(IMPORT.findall(source))
    for path in [*MODULES, ROOT / "DeepSleep.lean", ROOT / "Audit.lean"]:
        found = re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b",
                          path.read_text(encoding="utf-8"))
        if found:
            raise SystemExit(f"Review {found[0]} in {path.name}")
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", audit, re.M)
    if not expected or Counter(names) != Counter(expected):
        raise SystemExit(f"Audit inventory mismatch. Check {expected ^ set(names)} and duplicates.")
    return expected, sorted(imports)


def check_reports(expected, text):
    rows = REPORT.findall(text)
    if Counter(name for name, _ in rows) != Counter(expected):
        raise SystemExit("Missing, repeated or unexpected axiom report")
    used = set()
    for name, axioms in rows:
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        if deps - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name} {deps - ALLOWED}")
        used.update(deps)
    print(f"Checked {len(rows)} public theorems. Axioms used {sorted(used)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="Download the cache for the Mathlib modules actually imported")
    parser.add_argument("--fresh", action="store_true",
                        help="Also replay all transitive dependencies in an empty kernel")
    args = parser.parse_args()
    expected, imports = check_sources()
    if args.cache:
        lake("exe", "cache", "get", *imports)
    lake("build")
    check_reports(expected, lake("env", "lean", "Audit.lean", capture=True))
    lake("env", "leanchecker", "--verbose", "DeepSleep", replay=True)
    if args.fresh:
        lake("env", "leanchecker", "--fresh", "--verbose", "DeepSleep", replay=True)


if __name__ == "__main__":
    main()
