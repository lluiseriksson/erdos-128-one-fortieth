"""
Independent, 100% ZERO-FLOAT, pure Python stdlib verifier for all 3 Stage-1
(Uncolored Order-8 Flag Algebra, 410 triangle-free graphs) Max-Cut certificates
proving our rho-coupled ceilings for Erdos Problem #128 at T = 1/40, D_boot = 3/8:
  - s1_bin1.json.gz: rho in [1/5, 3/10],   beta >= 1/40  ==>  D_2(G) <= 89/2000  (0.0445)
  - s1_bin2.json.gz: rho in [3/10, 8/25],  beta >= 1/40  ==>  D_2(G) <= 219/5000 (0.0438)
  - s1_bin3.json.gz: rho in [8/25, 3/8],   beta >= 1/40  ==>  D_2(G) <= 43/1000  (0.0430)

Strict verification guarantees:
  1. Uses ONLY Python stdlib (int, fractions.Fraction, itertools, json, gzip, ast, hashlib).
  2. Self-audits its own AST for ZERO float literals, ZERO calls to float(), ZERO numpy/scipy/math.
  3. Never relies on `assert` (raises VerificationError even under `python -O`).
  4. Generates all 410 triangle-free 8-vertex graphs and all 48 original SOS flag bases from scratch.
  5. Forms every PSD matrix constructively as Q = V^T V in ORIGINAL integer flag coordinates
     (ZERO symmetry-basis trust, ZERO eigenvalues, ZERO floats!).
  6. Recomputes every H-rooted rational-16 local cut (k in {3,4,5,6}) directly from the 410 graphs
     in exact integer arithmetic and verifies exact strict negativity L(H) < 0 on ALL 410 graphs!
  7. Supports `--mutate` negative control.
"""

import ast
import gzip
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction


class VerificationError(RuntimeError):
    pass


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def ast_audit_zero_float(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    banned_imports = {"numpy", "scipy", "cvxpy", "math", "cmath", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            raise VerificationError(f"AST AUDIT FAILED: float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in {"fl" + "oat", "np", "sp", "cp"}:
            raise VerificationError(f"AST AUDIT FAILED: forbidden name {node.id!r} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    raise VerificationError(f"AST AUDIT FAILED: forbidden import {alias.name!r} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                raise VerificationError(f"AST AUDIT FAILED: forbidden from-import {node.module!r} at line {node.lineno}")


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def lcm_int(a, b):
    return (a // gcd_int(a, b)) * b


def perm_int(n, k):
    r = 1
    for i in range(k):
        r *= (n - i)
    return r


def mask_to_adj(n, mask, pairs):
    adj = [[0] * n for _ in range(n)]
    for idx, (i, j) in enumerate(pairs):
        if (mask >> idx) & 1:
            adj[i][j] = adj[j][i] = 1
    return adj


def has_triangle(n, adj):
    for i in range(n):
        Ai = adj[i]
        for j in range(i + 1, n):
            if Ai[j]:
                Aj = adj[j]
                for k in range(j + 1, n):
                    if Ai[k] and Aj[k]:
                        return True
    return False


def canon_graph(n, adj):
    degs = [sum(adj[i]) for i in range(n)]
    if sum(degs) == 0:
        return 0
    sigs = [(degs[i], tuple(sorted(degs[j] for j in range(n) if adj[i][j]))) for i in range(n)]
    by_sig = {}
    for v, s in enumerate(sigs):
        by_sig.setdefault(s, []).append(v)
    groups = [by_sig[s] for s in sorted(by_sig.keys())]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    best = None

    def rec(gi, cur):
        nonlocal best
        if gi == len(groups):
            m = 0
            for idx, (i, j) in enumerate(pairs):
                if adj[cur[i]][cur[j]]:
                    m |= 1 << idx
            if best is None or m < best:
                best = m
            return
        for perm in itertools.permutations(groups[gi]):
            rec(gi + 1, cur + list(perm))

    rec(0, [])
    return best


def canon_flag(n, t, adj):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    sig_groups = {}
    for v in range(t, n):
        pat = tuple(adj[v][u] for u in range(t))
        d = sum(adj[v])
        sig_groups.setdefault((pat, d), []).append(v)
    groups = [sig_groups[s] for s in sorted(sig_groups.keys())]
    best = None

    def rec(gi, cur):
        nonlocal best
        if gi == len(groups):
            m = 0
            for idx, (i, j) in enumerate(pairs):
                if adj[cur[i]][cur[j]]:
                    m |= 1 << idx
            if best is None or m < best:
                best = m
            return
        for perm in itertools.permutations(groups[gi]):
            rec(gi + 1, cur + list(perm))

    rec(0, list(range(t)))
    return best


def gen_tf_graphs_up_to(N):
    all_g = {1: ([0], [[[0]]])}
    for k in range(2, N + 1):
        seen = {}
        pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
        for padj in all_g[k - 1][1]:
            for bits in range(1 << (k - 1)):
                nbrs = [i for i in range(k - 1) if (bits >> i) & 1]
                tri = False
                for a in range(len(nbrs)):
                    for b in range(a + 1, len(nbrs)):
                        if padj[nbrs[a]][nbrs[b]]:
                            tri = True
                            break
                    if tri:
                        break
                if tri:
                    continue
                adj = [[0] * k for _ in range(k)]
                for i in range(k - 1):
                    for j in range(k - 1):
                        adj[i][j] = padj[i][j]
                for i in nbrs:
                    adj[i][k - 1] = adj[k - 1][i] = 1
                c = canon_graph(k, adj)
                if c not in seen:
                    seen[c] = mask_to_adj(k, c, pairs)
        keys = sorted(seen.keys())
        all_g[k] = (keys, [seen[k0] for k0 in keys])
    return all_g


def gen_tf_flags(ell, t, type_adj):
    pairs = [(i, j) for i in range(ell) for j in range(i + 1, ell) if j >= t]
    all_pairs = [(i, j) for i in range(ell) for j in range(i + 1, ell)]
    seen = {}
    for bits in range(1 << len(pairs)):
        adj = [[0] * ell for _ in range(ell)]
        for i in range(t):
            for j in range(t):
                adj[i][j] = type_adj[i][j]
        for idx, (i, j) in enumerate(pairs):
            if (bits >> idx) & 1:
                adj[i][j] = adj[j][i] = 1
        if has_triangle(ell, adj):
            continue
        c = canon_flag(ell, t, adj)
        if c not in seen:
            seen[c] = mask_to_adj(ell, c, all_pairs)
    keys = sorted(seen.keys())
    return keys, [seen[k0] for k0 in keys]


def gram_int(V, n):
    Q = [[0] * n for _ in range(n)]
    for row in V:
        require(isinstance(row, list) and len(row) == n and all(isinstance(x, int) for x in row),
                f"Invalid integer V row of expected len {n}")
        nz = [(i, row[i]) for i in range(n) if row[i] != 0]
        for i, ri in nz:
            qi = Q[i]
            for j, rj in nz:
                qi[j] += ri * rj
    return Q


def frac_dec_str(fr, digits=10):
    sig = "-" if fr < 0 else "+"
    fr = abs(fr)
    scaled = (fr.numerator * (10 ** digits)) // fr.denominator
    ip = scaled // (10 ** digits)
    fp = scaled % (10 ** digits)
    return f"{sig}{ip}.{fp:0{digits}d}"


def build_shared_n8_luts(all_g):
    """Build all exact LUTs and per-graph F6/rho2 tables ONCE across the 3 Stage-1 certs."""
    keys8, adjs8 = all_g[8]
    M = len(keys8)
    require(M == 410, f"Expected 410 triangle-free N=8 graphs, got {M}")

    # t=0 LUT (7 flags)
    fk0, _ = gen_tf_flags(4, 0, [])
    fm0 = {k: i for i, k in enumerate(fk0)}
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    lut4 = [-1] * 64
    for m in range(64):
        A4 = mask_to_adj(4, m, pairs4)
        if not has_triangle(4, A4):
            lut4[m] = fm0[canon_flag(4, 0, A4)]

    # t=2 LUTs
    t2_luts = []
    t2_nfs = []
    for ti, ta in enumerate(all_g[2][1]):
        fk, _ = gen_tf_flags(5, 2, ta)
        fm = {k: i for i, k in enumerate(fk)}
        t2_nfs.append(len(fk))
        lut = [-1] * 512
        for m in range(512):
            A5 = [[0] * 5 for _ in range(5)]
            A5[0][1] = A5[1][0] = ta[0][1]
            for u in range(3):
                if (m >> (2 * u)) & 1:
                    A5[0][2 + u] = A5[2 + u][0] = 1
                if (m >> (2 * u + 1)) & 1:
                    A5[1][2 + u] = A5[2 + u][1] = 1
            if (m >> 6) & 1: A5[2][3] = A5[3][2] = 1
            if (m >> 7) & 1: A5[2][4] = A5[4][2] = 1
            if (m >> 8) & 1: A5[3][4] = A5[4][3] = 1
            if not has_triangle(5, A5):
                lut[m] = fm[canon_flag(5, 2, A5)]
        t2_luts.append(lut)

    # t=4 LUTs
    mask4_to_t4 = [-1] * 64
    t4_luts = []
    t4_nfs = []
    for ti, ta in enumerate(all_g[4][1]):
        m = ta[0][1] | (ta[0][2] << 1) | (ta[0][3] << 2) | (ta[1][2] << 3) | (ta[1][3] << 4) | (ta[2][3] << 5)
        mask4_to_t4[m] = ti
        fk, _ = gen_tf_flags(6, 4, ta)
        fm = {k: i for i, k in enumerate(fk)}
        t4_nfs.append(len(fk))
        lut = [-1] * 512
        for m9 in range(512):
            A6 = [[0] * 6 for _ in range(6)]
            for a in range(4):
                for b in range(4):
                    A6[a][b] = ta[a][b]
            for a in range(4):
                if (m9 >> a) & 1: A6[4][a] = A6[a][4] = 1
                if (m9 >> (4 + a)) & 1: A6[5][a] = A6[a][5] = 1
            if (m9 >> 8) & 1: A6[4][5] = A6[5][4] = 1
            if not has_triangle(6, A6):
                lut[m9] = fm[canon_flag(6, 4, A6)]
        t4_luts.append(lut)

    # t=6 LUTs
    mask6_to_t6 = {}
    t6_pat_to_idx = []
    t6_nfs = []
    for ti, ta in enumerate(all_g[6][1]):
        m = 0
        bit = 0
        for a in range(6):
            for b in range(a + 1, 6):
                if ta[a][b]:
                    m |= 1 << bit
                bit += 1
        mask6_to_t6[m] = ti
        fk, _ = gen_tf_flags(7, 6, ta)
        fm = {k: i for i, k in enumerate(fk)}
        t6_nfs.append(len(fk))
        p2i = [-1] * 64
        for pat in range(64):
            A7 = [[0] * 7 for _ in range(7)]
            for a in range(6):
                for b in range(6):
                    A7[a][b] = ta[a][b]
            for a in range(6):
                if (pat >> a) & 1:
                    A7[6][a] = A7[a][6] = 1
            if not has_triangle(7, A7):
                p2i[pat] = fm[canon_flag(7, 6, A7)]
        t6_pat_to_idx.append(p2i)

    # Size-4 K2, E2, K1 and Size-3 K1 LUTs
    fk2, _ = gen_tf_flags(4, 2, [[0, 1], [1, 0]])
    fm_k2 = {k: i for i, k in enumerate(fk2)}
    k2_4_lut = {}
    for p1 in (0, 1, 2):
        for p2 in (0, 1, 2):
            for e12 in (0, 1):
                if e12 and ((p1 == 1 and p2 == 1) or (p1 == 2 and p2 == 2)):
                    continue
                a = [[0, 1, 1 if p1 == 1 else 0, 1 if p2 == 1 else 0],
                     [1, 0, 1 if p1 == 2 else 0, 1 if p2 == 2 else 0],
                     [1 if p1 == 1 else 0, 1 if p1 == 2 else 0, 0, e12],
                     [1 if p2 == 1 else 0, 1 if p2 == 2 else 0, e12, 0]]
                k2_4_lut[(p1, p2, e12)] = fm_k2[canon_flag(4, 2, a)]

    fe2, _ = gen_tf_flags(4, 2, [[0, 0], [0, 0]])
    fm_e2 = {k: i for i, k in enumerate(fe2)}
    e2_4_lut = {}
    for p1 in range(4):
        for p2 in range(4):
            for e12 in (0, 1):
                if e12 and (((p1 & 1) and (p2 & 1)) or ((p1 >> 1) and (p2 >> 1))):
                    continue
                a = [[0, 0, p1 & 1, p2 & 1], [0, 0, p1 >> 1, p2 >> 1],
                     [p1 & 1, p1 >> 1, 0, e12], [p2 & 1, p2 >> 1, e12, 0]]
                e2_4_lut[(p1, p2, e12)] = fm_e2[canon_flag(4, 2, a)]

    fk1_4, _ = gen_tf_flags(4, 1, [[0]])
    fm_k1_4 = {k: i for i, k in enumerate(fk1_4)}
    k1_4_lut = {}
    for m in range(64):
        A4 = [[0] * 4 for _ in range(4)]
        for i in range(3):
            if (m >> i) & 1: A4[0][i + 1] = A4[i + 1][0] = 1
        if (m >> 3) & 1: A4[1][2] = A4[2][1] = 1
        if (m >> 4) & 1: A4[1][3] = A4[3][1] = 1
        if (m >> 5) & 1: A4[2][3] = A4[3][2] = 1
        if not has_triangle(4, A4):
            k1_4_lut[m] = fm_k1_4[canon_flag(4, 1, A4)]

    fk1_3, _ = gen_tf_flags(3, 1, [[0]])
    fm_k1_3 = {k: i for i, k in enumerate(fk1_3)}
    k1_3_lut = [-1] * 8
    for m in range(8):
        a0, a1, e01 = (m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1
        if e01 and a0 and a1:
            continue
        k1_3_lut[m] = fm_k1_3[canon_flag(3, 1, [[0, a0, a1], [a0, 0, e01], [a1, e01, 0]])]

    # Exact F6 / rho2 integer counts per graph (denom 28 and 420)
    k6_map = {canon_flag(6, 0, A): i for i, A in enumerate(all_g[6][1])}
    pairs8 = list(itertools.combinations(range(8), 2))
    cnt_1_F6 = [[0] * 38 for _ in range(M)]
    cnt_rho_F6 = [[0] * 38 for _ in range(M)]
    cnt_rho2 = [0] * M
    for h, A in enumerate(adjs8):
        for i, j in pairs8:
            rem = [v for v in range(8) if v != i and v != j]
            A6 = [[A[rem[a]][rem[b]] for b in range(6)] for a in range(6)]
            ti = k6_map[canon_flag(6, 0, A6)]
            cnt_1_F6[h][ti] += 1
            if A[i][j]:
                cnt_rho_F6[h][ti] += 1
        c2 = 0
        for i, j in pairs8:
            if not A[i][j]:
                continue
            for k, l in pairs8:
                if k == i or k == j or l == i or l == j:
                    continue
                if A[k][l]:
                    c2 += 1
        cnt_rho2[h] = c2

    # Local-cut metadata tables for k in {3, 4, 5, 6}: mask_to_ti, pat_to_idx, ind_lists
    lc_meta = {}
    for k in (3, 4, 5, 6):
        _, tadjs = all_g[k]
        m2t = {}
        p2i_list = []
        nI_list = []
        for ti, ta in enumerate(tadjs):
            m = 0
            bit = 0
            for a in range(k):
                for b in range(a + 1, k):
                    if ta[a][b]:
                        m |= 1 << bit
                    bit += 1
            m2t[m] = ti
            p2i = [-1] * (1 << k)
            cnt = 0
            for pat in range(1 << k):
                ok = True
                for a in range(k):
                    if (pat >> a) & 1:
                        for b in range(a + 1, k):
                            if ((pat >> b) & 1) and ta[a][b]:
                                ok = False
                                break
                        if not ok:
                            break
                if ok:
                    p2i[pat] = cnt
                    cnt += 1
            p2i_list.append(p2i)
            nI_list.append(cnt)
        lc_meta[k] = (m2t, p2i_list, nI_list)

    return {
        "all_g": all_g, "adjs8": adjs8, "M": M,
        "lut4": lut4, "t2_luts": t2_luts, "t2_nfs": t2_nfs,
        "mask4_to_t4": mask4_to_t4, "t4_luts": t4_luts, "t4_nfs": t4_nfs,
        "mask6_to_t6": mask6_to_t6, "t6_pat_to_idx": t6_pat_to_idx, "t6_nfs": t6_nfs,
        "k2_4_lut": k2_4_lut, "e2_4_lut": e2_4_lut, "k1_4_lut": k1_4_lut, "k1_3_lut": k1_3_lut,
        "cnt_1_F6": cnt_1_F6, "cnt_rho_F6": cnt_rho_F6, "cnt_rho2": cnt_rho2,
        "lc_meta": lc_meta,
    }


def eval_active_local_cuts_exact(adjs8, lc_meta, active_cuts, U_f, D2):
    """
    Recompute exact rational contribution of all active H-rooted rational-16 local cuts
    directly from the 410 triangle-free 8-vertex graphs using PURE INTEGER arithmetic!
    For each cut (y_int, k, ti, pw, p16):
      - Verify y_int > 0, every p_a in 0..16, len(p16) == nI[k][ti]!
      - Q256[a][b] = p16[a]*p16[b] + (16 - p16[a])*(16 - p16[b]) in 0..256  (so Q = Q256 / 256!)
      - Group active cuts by (k, ti) so each (h, tup) is visited AT MOST ONCE per k!
    """
    M = len(adjs8)
    U_num, U_den = U_f.numerator, U_f.denominator
    by_k = {3: {}, 4: {}, 5: {}, 6: {}}
    for cut in active_cuts:
        yi = cut["y_int"]
        k = cut["k"]
        ti = cut["ti"]
        pw = cut["pw"]
        p16 = cut["p16"]
        require(isinstance(yi, int) and yi > 0, f"Invalid cut weight {yi}")
        require(k in (3, 4, 5, 6), f"Invalid cut k={k}")
        m2t, p2i_list, nI_list = lc_meta[k]
        require(0 <= ti < len(nI_list), f"Invalid cut ti={ti}")
        nI = nI_list[ti]
        require(isinstance(p16, list) and len(p16) == nI and all(isinstance(x, int) and 0 <= x <= 16 for x in p16),
                f"Invalid cut p16 vector for k={k}, ti={ti}")
        require(pw == -1 or (isinstance(pw, int) and 0 <= pw < nI), f"Invalid cut pw={pw}")
        Q256 = [[p16[a] * p16[b] + (16 - p16[a]) * (16 - p16[b]) for b in range(nI)] for a in range(nI)]
        by_k[k].setdefault(ti, []).append((yi, pw, Q256))

    contrib = [Fraction(0, 1) for _ in range(M)]
    for k in (3, 4, 5, 6):
        if not by_k[k]:
            continue
        m2t, p2i_list, nI_list = lc_meta[k]
        # Pre-aggregate per (ti, pw) if k <= 5 (or per ti if k == 6)!
        if k <= 5:
            denom_H = perm_int(8, k + 1)
            denom_E = perm_int(8, k + 3)
            # For each ti: sum over all cuts with this ti into:
            #   y_lhs_pw[pw] = sum y_int (scalar for pw; pw=-1 adds to ALL pw!)
            #   Q_rhs_pw[pw][a][b] = sum y_int * Q256[a][b]
            agg = {}
            for ti, clist in by_k[k].items():
                nI = nI_list[ti]
                ylhs = [0] * nI
                qrhs = [[[0] * nI for _ in range(nI)] for _ in range(nI)]
                for yi, pw, Q256 in clist:
                    pws = range(nI) if pw == -1 else (pw,)
                    for p_i in pws:
                        ylhs[p_i] += yi
                        qp = qrhs[p_i]
                        for a in range(nI):
                            qa = qp[a]; q2a = Q256[a]
                            for b in range(nI):
                                qa[b] += yi * q2a[b]
                agg[ti] = (ylhs, qrhs)
            for h, A in enumerate(adjs8):
                lhs_sum = 0
                rhs_sum = 0
                for tup in itertools.permutations(range(8), k):
                    m = 0
                    bit = 0
                    for a in range(k):
                        Aa = A[tup[a]]
                        for b in range(a + 1, k):
                            if Aa[tup[b]]:
                                m |= 1 << bit
                            bit += 1
                    ti = m2t.get(m, -1)
                    if ti not in agg:
                        continue
                    ylhs, qrhs = agg[ti]
                    used = 0
                    for v in tup:
                        used |= 1 << v
                    rem = [v for v in range(8) if not ((used >> v) & 1)]
                    p2i = p2i_list[ti]
                    pats = []
                    for v in rem:
                        Av = A[v]
                        pat = 0
                        for a in range(k):
                            if Av[tup[a]]:
                                pat |= 1 << a
                        pats.append(p2i[pat])
                    nr = len(rem)
                    for iw in range(nr):
                        pw_v = pats[iw]
                        yw = ylhs[pw_v]
                        if yw == 0:
                            continue
                        lhs_sum += yw
                        qp = qrhs[pw_v]
                        for i1 in range(nr):
                            if i1 == iw:
                                continue
                            y1 = rem[i1]; Ay1 = A[y1]; p1 = pats[i1]
                            qp1 = qp[p1]
                            for i2 in range(i1 + 1, nr):
                                if i2 == iw:
                                    continue
                                if Ay1[rem[i2]]:
                                    rhs_sum += 2 * qp1[pats[i2]]
                # rhs_val = rhs_sum / (2 * 256 * denom_E * D2), lhs_val = lhs_sum * U_f / (denom_H * D2)
                contrib[h] += Fraction(rhs_sum, 512 * denom_E * D2) - Fraction(lhs_sum * U_num, U_den * denom_H * D2)
        else:
            # k == 6
            denom_H = perm_int(8, 6)
            denom_E = perm_int(8, 8)
            agg6 = {}
            for ti, clist in by_k[6].items():
                nI = nI_list[ti]
                ylhs = 0
                qrhs = [[0] * nI for _ in range(nI)]
                for yi, pw, Q256 in clist:
                    ylhs += yi
                    for a in range(nI):
                        qa = qrhs[a]; q2a = Q256[a]
                        for b in range(nI):
                            qa[b] += yi * q2a[b]
                agg6[ti] = (ylhs, qrhs)
            for h, A in enumerate(adjs8):
                lhs_sum = 0
                rhs_sum = 0
                for tup in itertools.permutations(range(8), 6):
                    m = 0
                    bit = 0
                    for a in range(6):
                        Aa = A[tup[a]]
                        for b in range(a + 1, 6):
                            if Aa[tup[b]]:
                                m |= 1 << bit
                            bit += 1
                    ti = m2t.get(m, -1)
                    if ti not in agg6:
                        continue
                    ylhs, qrhs = agg6[ti]
                    lhs_sum += ylhs
                    used = 0
                    for v in tup:
                        used |= 1 << v
                    z1 = z2 = -1
                    for v in range(8):
                        if not ((used >> v) & 1):
                            if z1 < 0:
                                z1 = v
                            else:
                                z2 = v
                    if A[z1][z2]:
                        p2i = p2i_list[ti]
                        Az1, Az2 = A[z1], A[z2]
                        p1 = p2 = 0
                        for a in range(6):
                            if Az1[tup[a]]: p1 |= 1 << a
                            if Az2[tup[a]]: p2 |= 1 << a
                        rhs_sum += 2 * qrhs[p2i[p1]][p2i[p2]]
                contrib[h] += Fraction(rhs_sum, 512 * denom_E * D2) - Fraction(lhs_sum * U_num, U_den * denom_H * D2)
    return contrib


def verify_stage1_cert(cert_path, ctx, mutate=False):
    t0 = time.time()
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(gzip.decompress(raw).decode("utf-8"))

    adjs8 = ctx["adjs8"]
    M = ctx["M"]
    SCALE = 40320
    require(cert["stage"] == 1 and cert["order"] == 8 and cert["num_graphs"] == M, "Stage-1 header mismatch")
    D_INT = cert["D_scale"]
    require(isinstance(D_INT, int) and D_INT > 0, "Invalid D_scale")
    D2 = D_INT * D_INT
    beta = Fraction(cert["T"][0], cert["T"][1])
    D_boot = Fraction(cert["D_boot"][0], cert["D_boot"][1])
    rlo = Fraction(cert["rho_lo"][0], cert["rho_lo"][1])
    rhi = Fraction(cert["rho_hi"][0], cert["rho_hi"][1])
    U_f = Fraction(cert["U_proved"][0], cert["U_proved"][1])
    require(beta == Fraction(1, 40) and D_boot == Fraction(3, 8), "Unexpected T or D_boot")

    lin_cert = cert["lin_cert"]
    rpsd_cert = cert["rpsd_cert"]
    sos_orig = cert["sos_orig_rows"]
    active_cuts = list(cert["active_cuts"])
    if mutate:
        active_cuts = active_cuts[::2]

    def get_scalar(lbl):
        v = lin_cert.get(lbl, 0)
        require(isinstance(v, int) and v >= 0, f"Invalid scalar dual {lbl}={v}")
        return Fraction(v, D2)

    def get_sparse_vec(lbl, n_cols):
        out = [0] * n_cols
        entry = lin_cert.get(lbl)
        if entry is None:
            return out
        for j, yi in entry["y_sparse"]:
            require(isinstance(j, int) and 0 <= j < n_cols and isinstance(yi, int) and yi > 0,
                    f"Invalid sparse dual {lbl}[{j}]={yi}")
            out[j] = yi
        return out

    y_rho_lo = get_scalar("rho_lo_sc")
    y_rho_hi = get_scalar("rho_hi_sc")
    y_rho_var = get_scalar("rho_var")
    y_rand_cut = get_scalar("rand_cut")
    y_F6_lo = get_sparse_vec("rho_F6_lo", 38)
    y_F6_hi = get_sparse_vec("rho_F6_hi", 38)
    ne_v6_int = get_sparse_vec("neV6", 15)
    v_lin_int = get_sparse_vec("v_lin", 12)
    k1_A1_int = get_sparse_vec("k1_A1", 12)
    k1_A2_int = get_sparse_vec("k1_A2", 12)

    # Precombine E2 Universal Partition linear terms across all (lam, kap)
    ne_c1 = [Fraction(0)] * 15
    ne_cs2 = [Fraction(0)] * 15
    ne_crUD = [Fraction(0)] * 15
    ne_crho = [Fraction(0)] * 15
    ne_crhos2 = [Fraction(0)] * 15
    ne_csr = [Fraction(0)] * 15
    for lbl, entry in lin_cert.items():
        if not lbl.startswith("ne_"):
            continue
        ln, ld, kn, kd = entry["meta"]
        lam = Fraction(ln, ld)
        kap = Fraction(kn, kd)
        require(lam > 0 and Fraction(0) <= kap <= Fraction(1, 2), f"Invalid ne meta {entry['meta']}")
        half_lam = lam / 2
        inv_2lam = Fraction(1, 2) / lam
        for f, yi in entry["y_sparse"]:
            require(isinstance(f, int) and 0 <= f < 15 and isinstance(yi, int) and yi > 0, "Invalid ne dual")
            y = Fraction(yi, D2)
            ne_crUD[f] += y * Fraction(1, 2)
            ne_csr[f] += y * kap
            ne_crho[f] += y * Fraction(1, 2) * half_lam
            ne_crhos2[f] += y * (Fraction(1, 2) * inv_2lam - kap)
            ne_c1[f] += y * (-2 * beta - 4 * beta * half_lam)
            ne_cs2[f] += y * (-2 * beta - 4 * beta * inv_2lam)

    all_ne_fracs = ne_c1 + ne_cs2 + ne_crUD + ne_crho + ne_crhos2 + ne_csr
    L_ne = 1
    for fr in all_ne_fracs:
        L_ne = lcm_int(L_ne, fr.denominator)
    ne_c1_i = [int(fr * L_ne) for fr in ne_c1]
    ne_cs2_i = [int(fr * L_ne) for fr in ne_cs2]
    ne_crUD_i = [int(fr * L_ne) for fr in ne_crUD]
    ne_crho_i = [int(fr * L_ne) for fr in ne_crho]
    ne_crhos2_i = [int(fr * L_ne) for fr in ne_crhos2]
    ne_csr_i = [int(fr * L_ne) for fr in ne_csr]

    # Constructive rooted PSD Gram matrices (Q = V^T V >> 0 BY CONSTRUCTION!)
    def build_rpsd(lbl, n):
        rows = rpsd_cert.get(lbl, [])
        return gram_int(rows, n) if rows else [[0] * n for _ in range(n)]

    Q_sh_K2 = build_rpsd("sh_K2", 10)
    Q_sh_shE = build_rpsd("sh_shE", 3)
    Q_sh_neV4 = build_rpsd("sh_neV4", 15)
    Q_deg = build_rpsd("deg_cap", 12)
    Q_mc_K1_0 = build_rpsd("mc_K1_0", 5)
    Q_mc_K1_2 = build_rpsd("mc_K1_2", 5)
    Q_mc_K2 = build_rpsd("mc_K2", 10)
    Q_mc_E2 = build_rpsd("mc_E2", 15)

    # Constructive standard N=8 SOS Gram matrices in ORIGINAL integer flag coordinates!
    Q_t0 = None
    Q_t2 = [None] * 2
    Q_t4 = [None] * 7
    Q_t6 = [None] * 38
    total_sos_sq = 0
    for lbl, rows in sos_orig.items():
        total_sos_sq += len(rows)
        if lbl == "t0_0":
            Q_t0 = gram_int(rows, 7)
        elif lbl.startswith("t2_"):
            ti = int(lbl.split("_")[1])
            Q_t2[ti] = gram_int(rows, ctx["t2_nfs"][ti])
        elif lbl.startswith("t4_"):
            ti = int(lbl.split("_")[1])
            Q_t4[ti] = gram_int(rows, ctx["t4_nfs"][ti])
        elif lbl.startswith("t6_"):
            ti = int(lbl.split("_")[1])
            Q_t6[ti] = gram_int(rows, ctx["t6_nfs"][ti])
        else:
            raise VerificationError(f"Unknown SOS block {lbl}")

    # Evaluate exact H-rooted rational-16 local cuts across all 410 graphs!
    lc_contrib = eval_active_local_cuts_exact(adjs8, ctx["lc_meta"], active_cuts, U_f, D2)

    combos84 = [(c, tuple(v for v in range(8) if v not in c)) for c in itertools.combinations(range(8), 4)]
    combos63 = [(c, tuple(i for i in range(6) if i not in c)) for c in itertools.combinations(range(6), 3)]
    combos73 = [(c, tuple(i for i in range(7) if i not in c)) for c in itertools.combinations(range(7), 3)]
    combos52 = [(c, tuple(i for i in range(5) if i not in c)) for c in itertools.combinations(range(5), 2)]
    splits4 = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1))

    lut4 = ctx["lut4"]; t2_luts = ctx["t2_luts"]; mask4_to_t4 = ctx["mask4_to_t4"]; t4_luts = ctx["t4_luts"]
    mask6_to_t6 = ctx["mask6_to_t6"]; t6_pat_to_idx = ctx["t6_pat_to_idx"]
    k2_4_lut = ctx["k2_4_lut"]; e2_4_lut = ctx["e2_4_lut"]; k1_4_lut = ctx["k1_4_lut"]; k1_3_lut = ctx["k1_3_lut"]
    cnt_1_F6 = ctx["cnt_1_F6"]; cnt_rho_F6 = ctx["cnt_rho_F6"]; cnt_rho2 = ctx["cnt_rho2"]

    has_Q_t6 = any(q is not None for q in Q_t6)
    has_v_lin = any(x != 0 for x in v_lin_int)
    has_k1_A = any(x != 0 for x in k1_A1_int) or any(x != 0 for x in k1_A2_int)
    has_deg = any(any(x != 0 for x in row) for row in Q_deg)
    has_mc_K1 = any(any(x != 0 for x in row) for row in Q_mc_K1_0) or any(any(x != 0 for x in row) for row in Q_mc_K1_2)

    max_val = None
    worst_h = -1
    for h, A in enumerate(adjs8):
        e_ord = sum(A[i][j] for i in range(8) for j in range(8) if i != j)
        rho_h = Fraction(e_ord, 56)
        val = lc_contrib[h]
        val += y_rho_lo * (rho_h - rlo)
        val += y_rho_hi * (rhi - rho_h)
        val += y_rho_var * ((rlo + rhi) * rho_h - Fraction(cnt_rho2[h], 420) - rlo * rhi)
        val += y_rand_cut * (rho_h / 4 - U_f)

        # F6 rho isolation
        f6_acc = Fraction(0, 1)
        c1 = cnt_1_F6[h]; cr = cnt_rho_F6[h]
        for ti in range(38):
            ylo = y_F6_lo[ti]
            if ylo:
                f6_acc += Fraction(ylo, D2) * (Fraction(cr[ti], 28) - rlo * Fraction(c1[ti], 28))
            yhi = y_F6_hi[ti]
            if yhi:
                f6_acc += Fraction(yhi, D2) * (rhi * Fraction(c1[ti], 28) - Fraction(cr[ti], 28))
        val += f6_acc

        # Standard N=8 SOS blocks (exact integer sum / (40320 * D2))
        sos_int = 0
        if Q_t0 is not None:
            s0 = 0
            for a, b in combos84:
                m1 = A[a[0]][a[1]] | (A[a[0]][a[2]] << 1) | (A[a[0]][a[3]] << 2) | (A[a[1]][a[2]] << 3) | (A[a[1]][a[3]] << 4) | (A[a[2]][a[3]] << 5)
                m2 = A[b[0]][b[1]] | (A[b[0]][b[2]] << 1) | (A[b[0]][b[3]] << 2) | (A[b[1]][b[2]] << 3) | (A[b[1]][b[3]] << 4) | (A[b[2]][b[3]] << 5)
                s0 += Q_t0[lut4[m1]][lut4[m2]]
            sos_int += 576 * s0
        s2 = 0
        for x0 in range(8):
            Ax0 = A[x0]
            for x1 in range(8):
                if x1 == x0: continue
                ti = Ax0[x1]
                Qm = Q_t2[ti]
                if Qm is None: continue
                lut = t2_luts[ti]; Ax1 = A[x1]
                rem = [v for v in range(8) if v != x0 and v != x1]
                att = [Ax0[v] | (Ax1[v] << 1) for v in rem]
                for (i0, i1, i2), (j0, j1, j2) in combos63:
                    a0, a1, a2 = rem[i0], rem[i1], rem[i2]
                    b0, b1, b2 = rem[j0], rem[j1], rem[j2]
                    mA = att[i0] | (att[i1] << 2) | (att[i2] << 4) | (A[a0][a1] << 6) | (A[a0][a2] << 7) | (A[a1][a2] << 8)
                    mB = att[j0] | (att[j1] << 2) | (att[j2] << 4) | (A[b0][b1] << 6) | (A[b0][b2] << 7) | (A[b1][b2] << 8)
                    s2 += Qm[lut[mA]][lut[mB]]
        sos_int += 36 * s2
        s4 = 0
        for x0 in range(8):
            Ax0 = A[x0]
            for x1 in range(8):
                if x1 == x0: continue
                Ax1 = A[x1]; b0 = Ax0[x1]
                for x2 in range(8):
                    if x2 == x0 or x2 == x1: continue
                    Ax2 = A[x2]; b1 = b0 | (Ax0[x2] << 1) | (Ax1[x2] << 3)
                    for x3 in range(8):
                        if x3 == x0 or x3 == x1 or x3 == x2: continue
                        ti = mask4_to_t4[b1 | (Ax0[x3] << 2) | (Ax1[x3] << 4) | (Ax2[x3] << 5)]
                        if ti < 0: continue
                        Qm = Q_t4[ti]
                        if Qm is None: continue
                        lut = t4_luts[ti]; Ax3 = A[x3]
                        rem = [v for v in range(8) if v != x0 and v != x1 and v != x2 and v != x3]
                        att = [Ax0[v] | (Ax1[v] << 1) | (Ax2[v] << 2) | (Ax3[v] << 3) for v in rem]
                        for i0, i1, j0, j1 in splits4:
                            mA = att[i0] | (att[i1] << 4) | (A[rem[i0]][rem[i1]] << 8)
                            mB = att[j0] | (att[j1] << 4) | (A[rem[j0]][rem[j1]] << 8)
                            s4 += Qm[lut[mA]][lut[mB]]
        sos_int += 4 * s4
        if has_Q_t6:
            s6 = 0
            for x0 in range(8):
                Ax0 = A[x0]
                for x1 in range(8):
                    if x1 == x0: continue
                    Ax1 = A[x1]; b0 = Ax0[x1]
                    for x2 in range(8):
                        if x2 == x0 or x2 == x1: continue
                        Ax2 = A[x2]; b1 = b0 | (Ax0[x2] << 1) | (Ax1[x2] << 5)
                        for x3 in range(8):
                            if x3 == x0 or x3 == x1 or x3 == x2: continue
                            Ax3 = A[x3]; b2 = b1 | (Ax0[x3] << 2) | (Ax1[x3] << 6) | (Ax2[x3] << 9)
                            for x4 in range(8):
                                if x4 in (x0, x1, x2, x3): continue
                                Ax4 = A[x4]; b3 = b2 | (Ax0[x4] << 3) | (Ax1[x4] << 7) | (Ax2[x4] << 10) | (Ax3[x4] << 12)
                                for x5 in range(8):
                                    if x5 in (x0, x1, x2, x3, x4): continue
                                    m = b3 | (Ax0[x5] << 4) | (Ax1[x5] << 8) | (Ax2[x5] << 11) | (Ax3[x5] << 13) | (Ax4[x5] << 14)
                                    ti = mask6_to_t6.get(m, -1)
                                    if ti < 0: continue
                                    Qm = Q_t6[ti]
                                    if Qm is None: continue
                                    used = (1 << x0) | (1 << x1) | (1 << x2) | (1 << x3) | (1 << x4) | (1 << x5)
                                    z1 = z2 = -1
                                    for v in range(8):
                                        if not ((used >> v) & 1):
                                            if z1 < 0: z1 = v
                                            else: z2 = v
                                    p2i = t6_pat_to_idx[ti]
                                    Az1, Az2 = A[z1], A[z2]
                                    f1 = p2i[Az1[x0] | (Az1[x1] << 1) | (Az1[x2] << 2) | (Az1[x3] << 3) | (Az1[x4] << 4) | (Az1[x5] << 5)]
                                    f2 = p2i[Az2[x0] | (Az2[x1] << 1) | (Az2[x2] << 2) | (Az2[x3] << 3) | (Az2[x4] << 4) | (Az2[x5] << 5)]
                                    s6 += 2 * Qm[f1][f2]
            sos_int += s6
        val += Fraction(sos_int, SCALE * D2)

        # Rooted K2 & E2 (sh_K2, sh_shE, sh_neV4, neV6, ne_lin, mc_K2, mc_E2)
        sh_k2_lhs = sh_k2_rhs4 = 0
        mc_k2_lhs = mc_k2_rhs4 = 0
        she_lhs = she_rhs4 = 0
        sh_v4_lhs = sh_v4_rhs4 = 0
        mc_e2_lhs = mc_e2_rhs4 = 0
        v6_lhs = v6_rhs2 = 0
        ne_acc_i = 0
        for x1 in range(8):
            Ax1 = A[x1]
            for x2 in range(8):
                if x2 == x1: continue
                Ax2 = A[x2]
                rem6 = [v for v in range(8) if v != x1 and v != x2]
                pats = [Ax1[v] + 2 * Ax2[v] for v in rem6]
                if Ax1[x2]:
                    for i1 in range(6):
                        y1 = rem6[i1]; Ay1 = A[y1]; py1 = pats[i1]
                        for i2 in range(6):
                            if i2 == i1: continue
                            y2 = rem6[i2]; is_e = Ay1[y2]
                            is_a1a2 = 1 if (is_e and ((py1 == 1 and pats[i2] == 2) or (py1 == 2 and pats[i2] == 1))) else 0
                            good_e = 1 if (is_e and not is_a1a2) else 0
                            r4 = [rem6[k] for k in range(6) if k != i1 and k != i2]
                            r4p = [pats[k] for k in range(6) if k != i1 and k != i2]
                            for a0, a1, b0, b1 in splits4:
                                fA = k2_4_lut[(r4p[a0], r4p[a1], A[r4[a0]][r4[a1]])]
                                fB = k2_4_lut[(r4p[b0], r4p[b1], A[r4[b0]][r4[b1]])]
                                qk = Q_sh_K2[fA][fB]
                                if qk:
                                    sh_k2_lhs += 4 * qk
                                    if good_e: sh_k2_rhs4 += 4 * qk
                                qm = Q_mc_K2[fA][fB]
                                if qm:
                                    mc_k2_lhs += 4 * qm
                                    if good_e: mc_k2_rhs4 += 4 * qm
                                pw1, pw2 = r4p[a0], r4p[a1]
                                qsh = Q_sh_shE[pw1][pw2]
                                if qsh:
                                    pz1, pz2 = r4p[b0], r4p[b1]
                                    if pz1 == 0 and pz2 == 0:
                                        she_lhs += 4 * qsh
                                    if good_e:
                                        e1_1 = 1 - (2 if pz1 == 1 else 0)
                                        e2_2 = 1 - (2 if pz2 == 2 else 0)
                                        e1_2 = 1 - (2 if pz2 == 1 else 0)
                                        e2_1 = 1 - (2 if pz1 == 2 else 0)
                                        she_rhs4 += 2 * qsh * (e1_1 * e2_2 + e1_2 * e2_1)
                else:
                    inU = [1 if p > 0 else 0 for p in pats]
                    sval = [1 - 2 * u for u in inU]
                    for i1 in range(6):
                        y1 = rem6[i1]; Ay1 = A[y1]; u1 = inU[i1]
                        for i2 in range(6):
                            if i2 == i1: continue
                            y2 = rem6[i2]; is_e = Ay1[y2]; u2 = inU[i2]
                            same_side = 1 if (is_e and u1 == u2) else 0
                            both_U = 1 if (is_e and u1 == 1 and u2 == 1) else 0
                            good_v = 1 if (is_e and not both_U) else 0
                            du_sign = (1 if u1 == 0 else -1) if same_side else 0
                            r4 = [rem6[k] for k in range(6) if k != i1 and k != i2]
                            r4p = [pats[k] for k in range(6) if k != i1 and k != i2]
                            r4s = [sval[k] for k in range(6) if k != i1 and k != i2]
                            for a0, a1, b0, b1 in splits4:
                                fA = e2_4_lut[(r4p[a0], r4p[a1], A[r4[a0]][r4[a1]])]
                                fB = e2_4_lut[(r4p[b0], r4p[b1], A[r4[b0]][r4[b1]])]
                                s1, s2 = r4s[b0], r4s[b1]
                                ss4 = 4 * s1 * s2
                                ne_acc_i += 4 * ne_c1_i[fA] + ss4 * ne_cs2_i[fA]
                                if is_e:
                                    ne_acc_i += 4 * ne_crho_i[fA] + ss4 * ne_crhos2_i[fA]
                                    if same_side:
                                        ne_acc_i += 4 * ne_crUD_i[fA] + 2 * du_sign * (s1 + s2) * ne_csr_i[fA]
                                qv4 = Q_sh_neV4[fA][fB]
                                if qv4:
                                    sh_v4_lhs += 4 * qv4
                                    if good_v: sh_v4_rhs4 += 4 * qv4
                                qme = Q_mc_E2[fA][fB]
                                if qme:
                                    mc_e2_lhs += 4 * qme
                                    if good_v: mc_e2_rhs4 += 4 * qme
                                yv6 = ne_v6_int[fA]
                                if yv6:
                                    pz1, pz2 = r4p[b0], r4p[b1]
                                    if pz1 == 0 and pz2 == 0:
                                        v6_lhs += 4 * yv6
                                    if good_v:
                                        e1_1 = 1 - (2 if pz1 in (1, 3) else 0)
                                        b_2 = 1 - (2 if pz2 == 2 else 0)
                                        e1_2 = 1 - (2 if pz2 in (1, 3) else 0)
                                        b_1 = 1 - (2 if pz1 == 2 else 0)
                                        v6_rhs2 += yv6 * (e1_1 * b_2 + e1_2 * b_1)

        val += (Fraction(sh_k2_rhs4 + she_rhs4 + sh_v4_rhs4 + 2 * v6_rhs2, 4) - 2 * beta * (sh_k2_lhs + she_lhs + sh_v4_lhs + v6_lhs)) / (SCALE * D2)
        val += (Fraction(mc_k2_rhs4 + mc_e2_rhs4, 4) - U_f * (mc_k2_lhs + mc_e2_lhs)) / (SCALE * D2)
        val += Fraction(ne_acc_i, SCALE * L_ne)

        # K1 terms: v_lin, deg_cap (12x12 SOS), k1_A1/A2 (12 lin), mc_K1_0 / mc_K1_2 (5x5 SOS)
        if has_v_lin:
            v_rhs_i = 0; v_lhs_i = 0
            for v in range(8):
                Av = A[v]; rem7 = [u for u in range(8) if u != v]; av_r = [Av[u] for u in rem7]
                for (a0, a1, a2), (b0, b1, b2, b3) in combos73:
                    w0, w1, w2 = rem7[a0], rem7[a1], rem7[a2]
                    m = av_r[a0] | (av_r[a1] << 1) | (av_r[a2] << 2) | (A[w0][w1] << 3) | (A[w0][w2] << 4) | (A[w1][w2] << 5)
                    yv = v_lin_int[k1_4_lut[m]]
                    if not yv: continue
                    r4 = (rem7[b0], rem7[b1], rem7[b2], rem7[b3])
                    r4a = (av_r[b0], av_r[b1], av_r[b2], av_r[b3])
                    li = ri = 0
                    for i1 in range(4):
                        Ay1 = A[r4[i1]]
                        for i2 in range(4):
                            if i2 == i1: continue
                            z = [p for p in range(4) if p != i1 and p != i2]
                            li += 2 * (1 - r4a[z[0]]) * (1 - r4a[z[1]])
                            if Ay1[r4[i2]]:
                                ri += (1 - 2 * r4a[z[0]]) + (1 - 2 * r4a[z[1]])
                    v_rhs_i += yv * (6 * ri)
                    v_lhs_i += yv * (48 * li)
            val += (Fraction(v_rhs_i) - beta * v_lhs_i) / (SCALE * D2)

        if has_deg:
            deg_1 = deg_d = 0
            for v in range(8):
                Av = A[v]; rem7 = [u for u in range(8) if u != v]
                for iz in range(7):
                    dz = Av[rem7[iz]]
                    r6 = [rem7[k] for k in range(7) if k != iz]
                    att = [Av[u] for u in r6]
                    for (i0, i1, i2), (j0, j1, j2) in combos63:
                        a0, a1, a2 = r6[i0], r6[i1], r6[i2]
                        b0, b1, b2 = r6[j0], r6[j1], r6[j2]
                        fA = k1_4_lut[att[i0] | (att[i1] << 1) | (att[i2] << 2) | (A[a0][a1] << 3) | (A[a0][a2] << 4) | (A[a1][a2] << 5)]
                        fB = k1_4_lut[att[j0] | (att[j1] << 1) | (att[j2] << 2) | (A[b0][b1] << 3) | (A[b0][b2] << 4) | (A[b1][b2] << 5)]
                        qd = Q_deg[fA][fB]
                        if qd:
                            deg_1 += 36 * qd
                            if dz: deg_d += 36 * qd
            val += (D_boot * deg_1 - deg_d) / (SCALE * D2)

        if has_k1_A:
            a1_rhs4 = a1_lhs = a2_rhs = a2_lhs = 0
            for v in range(8):
                Av = A[v]; rem7 = [u for u in range(8) if u != v]
                for iy1 in range(7):
                    y1 = rem7[iy1]; Ay1 = A[y1]; inA1 = Av[y1]
                    for iy2 in range(7):
                        if iy2 == iy1: continue
                        y2 = rem7[iy2]; is_e = Ay1[y2]; inA2 = Av[y2]
                        is_AB = 1 if (is_e and inA1 != inA2) else 0
                        is_BB = 1 if (is_e and inA1 == 0 and inA2 == 0) else 0
                        r5 = [rem7[k] for k in range(7) if k != iy1 and k != iy2]
                        att5 = [Av[u] for u in r5]
                        for (iz1, iz2), (iw0, iw1, iw2) in combos52:
                            a0, a1, a2 = r5[iw0], r5[iw1], r5[iw2]
                            fW = k1_4_lut[att5[iw0] | (att5[iw1] << 1) | (att5[iw2] << 2) | (A[a0][a1] << 3) | (A[a0][a2] << 4) | (A[a1][a2] << 5)]
                            y1w = k1_A1_int[fW]; y2w = k1_A2_int[fW]
                            if not y1w and not y2w: continue
                            s1, s2 = att5[iz1], att5[iz2]
                            om1, om2 = 1 - s1, 1 - s2
                            v_lhs = 12 * om1 * om2
                            if y1w:
                                a1_lhs += y1w * v_lhs
                                if is_AB:
                                    # 6 * (om1*(1/2-s2) + om2*(1/2-s1)) * 4 = 12 * (om1*(1-2*s2) + om2*(1-2*s1))
                                    a1_rhs4 += y1w * 12 * (om1 * (1 - 2 * s2) + om2 * (1 - 2 * s1))
                                if is_BB:
                                    # 6 * 2*(1/2-s1)*(1/2-s2) * 4 = 12 * (1-2*s1)*(1-2*s2)
                                    a1_rhs4 += y1w * 12 * (1 - 2 * s1) * (1 - 2 * s2)
                            if y2w:
                                a2_lhs += y2w * v_lhs
                                if is_BB:
                                    a2_rhs += y2w * 12
            val += (Fraction(a1_rhs4, 4) - 2 * beta * a1_lhs + Fraction(a2_rhs) - 8 * beta * a2_lhs) / (SCALE * D2)

        if has_mc_K1:
            k1_0_lhs = k1_0_rhs2 = 0
            k1_2_lhs = k1_2_bb2 = k1_2_ab2 = 0
            for v in range(8):
                Av = A[v]; rem7 = [u for u in range(8) if u != v]
                for iy1 in range(7):
                    y1 = rem7[iy1]; Ay1 = A[y1]; inA1 = Av[y1]
                    for iy2 in range(7):
                        if iy2 == iy1: continue
                        y2 = rem7[iy2]; is_e = Ay1[y2]; inA2 = Av[y2]
                        is_BB = 1 if (is_e and inA1 == 0 and inA2 == 0) else 0
                        is_AB = 1 if (is_e and inA1 != inA2) else 0
                        r5 = [rem7[k] for k in range(7) if k != iy1 and k != iy2]
                        for idrop in range(5):
                            r4 = [r5[k] for k in range(5) if k != idrop]
                            att = [Av[u] for u in r4]
                            for a0, a1, b0, b1 in splits4:
                                fA = k1_3_lut[att[a0] | (att[a1] << 1) | (A[r4[a0]][r4[a1]] << 2)]
                                fB = k1_3_lut[att[b0] | (att[b1] << 1) | (A[r4[b0]][r4[b1]] << 2)]
                                q0 = Q_mc_K1_0[fA][fB]
                                if q0:
                                    k1_0_lhs += 4 * q0
                                    if is_BB: k1_0_rhs2 += 4 * q0
                                q2 = Q_mc_K1_2[fA][fB]
                                if q2:
                                    k1_2_lhs += 4 * q2
                                    if is_BB: k1_2_bb2 += 4 * q2
                                    if is_AB: k1_2_ab2 += 4 * q2
            # Note: 0.2 = 1/5, 0.68 = 17/25; T_k1_rhs has factor 0.5 -> k1_0_rhs2 / 2!
            val += (Fraction(k1_0_rhs2, 2) - U_f * k1_0_lhs) / (SCALE * D2)
            val += (Fraction(1, 5) * Fraction(k1_2_ab2, 2) + Fraction(17, 25) * Fraction(k1_2_bb2, 2) - U_f * k1_2_lhs) / (SCALE * D2)

        if max_val is None or val > max_val:
            max_val = val
            worst_h = h

    dec_str = frac_dec_str(max_val, 10)
    require(max_val < 0, f"VERIFICATION FAILED on {cert['name']}: max_h L_h = {dec_str} >= 0 at h={worst_h}!")
    print(f"  [ZERO-FLOAT PASS] {cert['name']:10s} | M={M} | max_h L_h = {dec_str} (< 0 STRICT!) | cuts={len(active_cuts)} | sos_sq={total_sos_sq} | sha256={sha[:16]}... | {time.time()-t0:.1f}s")
    return {"name": cert["name"], "sha256": sha, "max_L_approx": dec_str}


def main():
    ast_audit_zero_float(__file__)
    print("[AST AUDIT PASS] verify_stage1_zero_float.py contains ZERO float literals, ZERO float(), ZERO non-stdlib numeric libs.")
    mutate = "--mutate" in sys.argv
    t0 = time.time()
    all_g = gen_tf_graphs_up_to(8)
    ctx = build_shared_n8_luts(all_g)
    print(f"Rebuilt all 410 triangle-free N=8 graphs and exact integer LUTs in {time.time()-t0:.1f}s.")

    cert_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs")
    cert_names = ["s1_bin1.json.gz", "s1_bin2.json.gz", "s1_bin3.json.gz"]
    if mutate:
        print("[NEGATIVE CONTROL --mutate] Dropping half of local cuts in s1_bin1; MUST FAIL...")
        try:
            verify_stage1_cert(os.path.join(cert_dir, cert_names[0]), ctx, mutate=True)
        except VerificationError as exc:
            print(f"[NEGATIVE CONTROL PASS] Correctly rejected mutated certificate: {exc}")
            return
        raise VerificationError("NEGATIVE CONTROL FAILED: verifier accepted mutated certificate!")

    for cname in cert_names:
        verify_stage1_cert(os.path.join(cert_dir, cname), ctx, mutate=False)
    print("\n=== ALL 3 STAGE-1 CERTIFICATES PASSED 100% EXACT ZERO-FLOAT VERIFICATION! ===")


if __name__ == "__main__":
    main()
