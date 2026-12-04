#!/usr/bin/env python3
"""
Unified pure-stdlib, zero-float verification runner for the unconditional
Erdos Problem #128 proof: beta(G) <= (1/40) n^2 = 0.0250 n^2.

Runs:
  1. Stage-1 zero-float verifier (3 rho-coupled N=8 certificates)
  2. Stage-1 negative-control mutation test (--mutate)
  3. Stage-2 zero-float verifier (4 2-colored N=6 certificates)
  4. Stage-2 negative-control mutation test (--mutate)
  5. Complete SHA-256 manifest of all 7 exact rational certificates
"""
import hashlib
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERTS_DIR = os.path.join(ROOT, "certs")

CERT_FILES = [
    "s1_bin1.json.gz",
    "s1_bin2.json.gz",
    "s1_bin3.json.gz",
    "s2_case1_global.json.gz",
    "s2_case2_bin1.json.gz",
    "s2_case2_bin2.json.gz",
    "s2_case2_bin3.json.gz",
]


def run_step(label, args):
    print("=" * 72)
    print(f"[STEP] {label}")
    print("=" * 72)
    res = subprocess.run([sys.executable, "-O"] + args, cwd=ROOT)
    if res.returncode != 0:
        raise SystemExit(f"[FAIL] {label} exited with code {res.returncode}")
    print(f"[PASS] {label}\n")


def print_manifest():
    print("=" * 72)
    print("SHA-256 CERTIFICATE MANIFEST (7 exact rational certificates)")
    print("=" * 72)
    total_bytes = 0
    for name in CERT_FILES:
        path = os.path.join(CERTS_DIR, name)
        with open(path, "rb") as f:
            data = f.read()
        total_bytes += len(data)
        digest = hashlib.sha256(data).hexdigest()
        print(f"  {digest}  {len(data):>8d} B  certs/{name}")
    print(f"  TOTAL: {total_bytes} bytes across {len(CERT_FILES)} certificates")
    print("=" * 72)


def main():
    run_step(
        "Stage 1 (N=8 uncolored, 3 rho-coupled bins) zero-float verification",
        [os.path.join("verify", "verify_stage1_zero_float.py")],
    )
    run_step(
        "Stage 1 negative-control mutation audit",
        [os.path.join("verify", "verify_stage1_zero_float.py"), "--mutate"],
    )
    run_step(
        "Stage 2 (N=6 2-colored, 4 refutation cases) zero-float verification",
        [os.path.join("verify", "verify_stage2_zero_float.py")],
    )
    run_step(
        "Stage 2 negative-control mutation audit",
        [os.path.join("verify", "verify_stage2_zero_float.py"), "--mutate"],
    )
    run_step(
        "Independent zero-float semantic graphon audit (C_5 Stage 1 & Stage 2)",
        [os.path.join("verify", "verify_semantic_audit.py")],
    )
    print_manifest()
    print("ALL ZERO-FLOAT CERTIFICATES, NEGATIVE CONTROLS, AND SEMANTIC AUDITS PASSED.")


if __name__ == "__main__":
    main()
