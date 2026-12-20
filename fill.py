#!/usr/bin/env python3
"""Consistency check of this folder (Python standard library only).

    python3 fill.py

Checks, and exits 1 at the first disagreement:
 1. every file listed in VALUES.json has the SHA-256 recorded there;
 2. the outputs in expected/ agree with VALUES.json: the certificate's fraction, q (the two checkers
    must give the same exact fraction), each checker's N and p, and N = the smaller of the two N;
 3. README.md and NOTE.md contain the values of VALUES.json (vertex bound, fractions, rho), and every
    number written as "at most X vertices" / "X vertices" in them is N or a value of earlier work
    listed in VALUES.json (so a stale N cannot remain in the text).
It changes no file.  (The texts are generated from VALUES.json when the folder is built; this
program is the check that the result is consistent.)
"""
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
errors = []


def need(cond, msg):
    if not cond:
        errors.append(msg)


def main():
    v = json.load(open(HERE / "VALUES.json"))
    # 1
    for name, h in v["files"].items():
        p = HERE / name
        need(p.exists(), f"missing file {name}")
        if p.exists():
            need(hashlib.sha256(p.read_bytes()).hexdigest() == h, f"hash of {name} differs from VALUES.json")
    # 2
    e = HERE / "expected"
    cc = (e / "check_certificate.out").read_text()
    ca = (e / "check_relaxed.out").read_text()
    cb = (e / "check_relaxed_2.out").read_text()
    cert = json.load(open(HERE / "data/i2-16931.cert.json"))
    need(Fraction(cert["uncoloured_fraction"]) == Fraction(v["q0"]), "q0 of the certificate != VALUES")
    need(f"CERTIFIED uncoloured fraction = {v['q0']}" in cc, "check_certificate.out does not certify q0")
    need("FAILED" in (e / "control_refuse.out").read_text(), "the must-refuse control was not refused")
    m = re.search(r"q <= (\d+/\d+)", ca)
    need(m and Fraction(m.group(1)) == Fraction(v["q"]), "q of checker 1 != VALUES")
    m = re.search(r"q = (\d+) / (\d+)", cb)
    need(m and Fraction(int(m.group(1)), int(m.group(2))) == Fraction(v["q"]), "q of checker 2 != VALUES")
    m = re.search(r"for N = (\d+):", ca)
    need(m and int(m.group(1)) == v["N_checker_1"], "N of checker 1 != VALUES")
    m = re.search(r"N = (\d+) \(largest", cb)
    need(m and int(m.group(1)) == v["N_checker_2"], "N of checker 2 != VALUES")
    need(v["N"] == min(v["N_checker_1"], v["N_checker_2"]), "N is not the smaller of the two checkers' N")
    need(f"p <= {v['p_checker_1']}" in ca, "p of checker 1 != VALUES")
    need(f"p <= {v['p_checker_2']}" in cb, "p of checker 2 != VALUES")
    need(f"VERIFIED" in ca and "EXIT 0" in ca and "EXIT 0" in cb, "a checker did not finish with success")
    # the Lean file with the numbers of the claimed N (lean/HN/Relaxed/Numbers*.lean): its q and p must be
    # upper bounds of the exact q and of program 1's printed p plus half a unit of its last digit
    found = False
    for nl in sorted((HERE / "lean/HN/Relaxed").glob("Numbers*.lean")):
        t = nl.read_text()
        if f"theorem vertex_bound_{v['N']} " not in t:
            continue
        found = True
        mq = re.search(r"def q[₀₁] : ℝ :=\s*\(\((\d+) / (\d+) : ℚ\)", t)
        mp = re.search(r"def p[₀₁] : ℝ :=\s*\(\((\d+) / (\d+) : ℚ\)", t)
        need(mq and Fraction(int(mq.group(1)), int(mq.group(2))) >= Fraction(v["q"]), f"{nl.name}: q is not >= the exact q")
        p1 = Fraction(v["p_checker_1"]) + Fraction(5, 10 ** 11) * Fraction(10) ** int(v["p_checker_1"].split("e")[1])
        need(mp and Fraction(int(mp.group(1)), int(mp.group(2))) >= p1, f"{nl.name}: p is not above program 1's p")
    need(found, f"no lean/HN/Relaxed/Numbers*.lean has the theorem vertex_bound_{v['N']}")
    rel = json.load(open(HERE / "data/i2-16931.relaxed.json"))
    m = re.search(r"relaxed: (\d+) patches", ca)
    need(m and int(m.group(1)) == len(rel["patches"]) == v["patches"],
         "the patch file in data/ is not the one the outputs in expected/ were made from")
    # 3
    allowed = {v["N"]} | set(v["other_vertex_bounds_allowed_in_text"])
    for doc in ("README.md", "NOTE.md"):
        t = (HERE / doc).read_text()
        for key in ("N_display", "q0", "q_approx", "rho_short"):
            need(str(v[key]) in t, f"{doc} does not contain {key} = {v[key]}")
        for m in re.finditer(r"(\d{1,3}(?:,\d{3})+|\d{4,6})\s+vertices", t):
            n = int(m.group(1).replace(",", ""))
            need(n in allowed, f"{doc}: '{m.group(0)}' is neither N nor a listed earlier value")
    if errors:
        print("NOT CONSISTENT:")
        for x in errors:
            print("  -", x)
        return 1
    print(f"CONSISTENT: {len(v['files'])} files with their hashes; vertex bound N = {v['N_display']} "
          f"(checker 1: {v['N_checker_1']}, checker 2: {v['N_checker_2']}); q, q0, p agree with expected/.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
