#!/usr/bin/env python3
"""Run every exact standalone certificate verifier in this repository."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(name, cmd, compare_log=None):
    print(f"=== {name} ===", flush=True)
    proc = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"FAILED: {name} (exit {proc.returncode})")
    if compare_log is not None:
        expected = (HERE / compare_log).read_text()
        if proc.stdout != expected:
            print("ACTUAL:\n" + proc.stdout)
            print("EXPECTED:\n" + expected)
            raise SystemExit(f"LOG MISMATCH: {name} vs {compare_log}")
    print(proc.stdout.rstrip(), flush=True)
    print(f"PASS: {name}\n", flush=True)


def main():
    py = sys.executable
    run("Walsh-capacity bounds B_4..B_10", [py, "-B", "capacity_verify.py"], "capacity_verify.log")
    run("Symmetric weighted split algebra (4,418,606 cases)", [py, "-B", "symmetric_check.py"])
    run("Cyclic arc signed witnesses A_{2d-1} (d=3..8)", [py, "-B", "verify.py", "3", "4", "5", "6", "7", "8"], "verify.log")
    run("Degree <= 3 exhaustive classification (27 orbits)", [py, "-B", "degree_verify.py"], "degree_verify.log")
    run("Anchor-shortcut Bareiss refutation on A_5", [py, "-B", "anchor_verify.py"])
    run("PAR_m + 0^m Bareiss additive-gap refutation (m=2,3,4)", [py, "-B", "parity_verify.py"])
    print("ALL 6 EXACT CERTIFICATE SUITES PASSED.")


if __name__ == "__main__":
    main()
