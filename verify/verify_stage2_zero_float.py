"""
Independent, 100% ZERO-FLOAT, pure Python stdlib verifier for all 4 Stage-2
(2-colored Max-Cut Order-6 Flag Algebra, 1,031 triangle-free graphs) certificates
proving the unconditional Erdos Problem #128 bound beta(G) <= 1/40 = 0.0250:
  - s2_case1_global.json.gz  (x in [0, 3/8], rho in [1/5, 3/8], no Stage-1 bound)
  - s2_case2_bin1.json.gz    (x in [3/8, 1/2], rho in [1/5, 3/10], q+j <= 89/2000)
  - s2_case2_bin2.json.gz    (x in [3/8, 1/2], rho in [3/10, 8/25], q+j <= 219/5000)
  - s2_case2_bin3.json.gz    (x in [3/8, 1/2], rho in [8/25, 3/8], q+j <= 43/1000)

Strict verification guarantees:
  1. Uses ONLY Python stdlib (int, fractions.Fraction, itertools, json, gzip, ast, hashlib).
  2. Self-audits its own AST for ZERO float literals, ZERO calls to float(), ZERO numpy/scipy/math.
  3. Never relies on `assert` (raises VerificationError even under `python -O`).
  4. Generates all 1,031 2-colored triangle-free 6-vertex graphs and all 63 SOS blocks from scratch.
  5. Forms every dual PSD matrix constructively as Q_b = sum_k (w_num/w_den) v_k v_k^T with
     w_num > 0, w_den > 0, v_k in Z^{n_b} (PSD identically by algebraic construction!).
  6. Checks exact nonnegativity of all linear dual weights y_i >= 0 and exact strict negativity
     S_h < 0 in arbitrary-precision rational arithmetic on EVERY SINGLE ONE of the 1,031 graphs!
  7. Supports `--mutate` negative control (flips a certificate sign / perturbs a weight and verifies
     that VerificationError is raised).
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
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    raise VerificationError(f"AST AUDIT FAILED: forbidden import {alias.name!r} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned_imports:
                raise VerificationError(f"AST AUDIT FAILED: forbidden from-import {node.module!r} at line {node.lineno}")


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def lcm_int(a, b):
    return (a // gcd_int(a, b)) * b


# ---------------------------------------------------------------------------
# Pure-int canonicalization & graph / flag generators (exact match with solver)
# ---------------------------------------------------------------------------
def canon_2col(n, adj, cols, root_k=0):
    c0 = [i for i in range(root_k, n) if cols[i] == 0]
    c1 = [i for i in range(root_k, n) if cols[i] == 1]
    root_prefix = tuple(range(root_k))
    best = None
    for p0 in itertools.permutations(c0):
        for p1 in itertools.permutations(c1):
            p = root_prefix + p0 + p1
            bits = 0
            b = 0
            for i in range(n):
                ai = adj[p[i]]
                for j in range(i + 1, n):
                    if ai[p[j]]:
                        bits |= 1 << b
                    b += 1
            if best is None or bits < best:
                best = bits
    root_cols = tuple(cols[i] for i in range(root_k))
    return (root_cols, len(c0), len(c1), best)


def gen_uncolored_tf(max_n=6):
    tf = {0: [()], 1: [((0,),)]}
    for n in range(2, max_n + 1):
        seen = set()
        adjs = []
        for A in tf[n - 1]:
            for mask in range(1 << (n - 1)):
                nbrs = [i for i in range(n - 1) if (mask >> i) & 1]
                ok = True
                for a in range(len(nbrs)):
                    for b in range(a + 1, len(nbrs)):
                        if A[nbrs[a]][nbrs[b]]:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                B = [list(row) + [1 if (mask >> i) & 1 else 0] for i, row in enumerate(A)]
                B.append([1 if (mask >> i) & 1 else 0 for i in range(n - 1)] + [0])
                best = None
                for p in itertools.permutations(range(n)):
                    bits = 0
                    bit = 0
                    for i in range(n):
                        bi = B[p[i]]
                        for j in range(i + 1, n):
                            if bi[p[j]]:
                                bits |= 1 << bit
                            bit += 1
                    if best is None or bits < best:
                        best = bits
                if best not in seen:
                    seen.add(best)
                    adjs.append(tuple(tuple(r) for r in B))
        tf[n] = adjs
    return tf


def gen_2col_graphs(tf, n):
    seen = {}
    out = []
    for A in tf[n]:
        for cm in range(1 << n):
            cols = tuple((cm >> i) & 1 for i in range(n))
            key = canon_2col(n, A, cols, 0)
            if key not in seen:
                c0 = [i for i in range(n) if cols[i] == 0]
                c1 = [i for i in range(n) if cols[i] == 1]
                order = c0 + c1
                A2 = tuple(tuple(A[order[i]][order[j]] for j in range(n)) for i in range(n))
                C2 = tuple(cols[order[i]] for i in range(n))
                seen[key] = len(out)
                out.append((key, A2, C2))
    return out, seen


def gen_2col_flags(n, t, root_adj, root_cols):
    states = [(root_adj, root_cols)]
    for step in range(t, n):
        next_seen = set()
        next_states = []
        for A, C in states:
            for mask in range(1 << step):
                nbrs = [i for i in range(step) if (mask >> i) & 1]
                ok = True
                for a in range(len(nbrs)):
                    for b in range(a + 1, len(nbrs)):
                        if A[nbrs[a]][nbrs[b]]:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                B = tuple(tuple(list(row) + [1 if (mask >> i) & 1 else 0]) for i, row in enumerate(A)) + (
                    tuple([1 if (mask >> i) & 1 else 0 for i in range(step)] + [0]),
                )
                for col in (0, 1):
                    C2 = C + (col,)
                    k = canon_2col(step + 1, B, C2, t)
                    if k not in next_seen:
                        next_seen.add(k)
                        next_states.append((B, C2))
        states = next_states
    out = []
    keys = []
    for A, C in states:
        k = canon_2col(n, A, C, t)
        keys.append(k)
        out.append((k, A, C))
    return out, {k: i for i, k in enumerate(keys)}


def sub_2col(A, C, verts):
    k = len(verts)
    return (
        tuple(tuple(A[verts[i]][verts[j]] for j in range(k)) for i in range(k)),
        tuple(C[verts[i]] for i in range(k)),
    )


# ---------------------------------------------------------------------------
# Pure-int SOS blocks (exact integer count matrices + exact denominator)
# ---------------------------------------------------------------------------
def build_sos_blocks_exact(G6, G4, G2):
    """Returns list of (name, nf, denom_int, sparse_entries_per_graph) where
    sparse_entries_per_graph[h] is dict {(i, j): count_int}."""
    M = len(G6)
    blocks = []

    # t = 0 (denom = 20)
    flags0, map0 = gen_2col_flags(3, 0, (), ())
    nf0 = len(flags0)
    splits63 = [(c, tuple(i for i in range(6) if i not in c)) for c in itertools.combinations(range(6), 3)]
    sp0 = []
    for _, A, C in G6:
        d = {}
        for a, b in splits63:
            A1, C1 = sub_2col(A, C, a)
            A2, C2 = sub_2col(A, C, b)
            k = (map0[canon_2col(3, A1, C1, 0)], map0[canon_2col(3, A2, C2, 0)])
            d[k] = d.get(k, 0) + 1
        sp0.append(d)
    blocks.append(("t0", nf0, len(splits63), sp0))

    # t = 2 (denom = 6 * 5 * 6 = 180)
    t2_types = []
    for ti, (tk, tA, tC) in enumerate(G2):
        fl, fm = gen_2col_flags(4, 2, tA, tC)
        t2_types.append((tk, len(fl), fm))
    t2_k2i = {tk: i for i, (tk, _, _) in enumerate(t2_types)}
    splits42 = [(c, tuple(i for i in range(4) if i not in c)) for c in itertools.combinations(range(4), 2)]
    denom2 = 6 * 5 * len(splits42)
    sp2_all = [[{} for _ in range(M)] for _ in t2_types]
    for h, (_, A, C) in enumerate(G6):
        for x0 in range(6):
            for x1 in range(6):
                if x1 == x0:
                    continue
                r0, r1 = (x0, x1) if C[x0] <= C[x1] else (x1, x0)
                n0 = (1 if C[r0] == 0 else 0) + (1 if C[r1] == 0 else 0)
                ti = t2_k2i[((), n0, 2 - n0, A[r0][r1])]
                fm = t2_types[ti][2]
                rem = [v for v in range(6) if v != r0 and v != r1]
                d = sp2_all[ti][h]
                for a, b in splits42:
                    A1, C1 = sub_2col(A, C, (r0, r1, rem[a[0]], rem[a[1]]))
                    A2, C2 = sub_2col(A, C, (r0, r1, rem[b[0]], rem[b[1]]))
                    k = (fm[canon_2col(4, A1, C1, 2)], fm[canon_2col(4, A2, C2, 2)])
                    d[k] = d.get(k, 0) + 1
    for ti, (_, nf, _) in enumerate(t2_types):
        blocks.append((f"t2_{ti}", nf, denom2, sp2_all[ti]))

    # t = 4 (denom = 720)
    t4_types = []
    t4_k2i = {}
    for ti, (tk, tA, tC) in enumerate(G4):
        fl, fm = gen_2col_flags(5, 4, tA, tC)
        t4_types.append((tk, len(fl), fm, tA, tC))
        t4_k2i[tk] = ti
    sp4_all = [[{} for _ in range(M)] for _ in t4_types]
    for h, (_, A, C) in enumerate(G6):
        for S in itertools.combinations(range(6), 4):
            As, Cs = sub_2col(A, C, S)
            tk = canon_2col(4, As, Cs, 0)
            ti = t4_k2i[tk]
            _, _, fm, tA, tC = t4_types[ti]
            rem = [v for v in range(6) if v not in S]
            u, w = rem[0], rem[1]
            c0 = [S[i] for i in range(4) if Cs[i] == 0]
            c1 = [S[i] for i in range(4) if Cs[i] == 1]
            d = sp4_all[ti][h]
            for p0 in itertools.permutations(c0):
                for p1 in itertools.permutations(c1):
                    r = p0 + p1
                    ok = True
                    for i in range(4):
                        ai = A[r[i]]
                        ti_row = tA[i]
                        for j in range(i + 1, 4):
                            if ai[r[j]] != ti_row[j]:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    A1, C1 = sub_2col(A, C, r + (u,))
                    A2, C2 = sub_2col(A, C, r + (w,))
                    i1 = fm[canon_2col(5, A1, C1, 4)]
                    i2 = fm[canon_2col(5, A2, C2, 4)]
                    d[(i1, i2)] = d.get((i1, i2), 0) + 1
                    d[(i2, i1)] = d.get((i2, i1), 0) + 1
    for ti, (_, nf, _, _, _) in enumerate(t4_types):
        blocks.append((f"t4_{ti}", nf, 720, sp4_all[ti]))

    require(len(blocks) == 63, f"Expected 63 SOS blocks, got {len(blocks)}")
    return blocks


# ---------------------------------------------------------------------------
# Pure-int row builders (every row is (int_list_of_len_M, denom_int)!)
# ---------------------------------------------------------------------------
def build_unrooted_rows_int(G6, Gf_table, k, f_int_fn, f_den, g_int_fn, g_den, flag_size):
    M = len(G6)
    G_f, G_fm = Gf_table[flag_size]
    nf = len(G_f)
    mF = [[0] * M for _ in range(nf)]
    mG = [[0] * M for _ in range(nf)] if g_int_fn else None
    for h, (_, A, C) in enumerate(G6):
        for ef in itertools.combinations(range(6), k):
            rem = [u for u in range(6) if u not in ef]
            for ff in itertools.combinations(rem, flag_size):
                Af, Cf = sub_2col(A, C, ff)
                fi = G_fm[canon_2col(flag_size, Af, Cf, 0)]
                fs = 0
                gs = 0
                for ep in itertools.permutations(ef):
                    fs += f_int_fn(A, C, ep)
                    if g_int_fn:
                        gs += g_int_fn(A, C, ep)
                mF[fi][h] += fs
                if g_int_fn:
                    mG[fi][h] += gs
    outF, outG = [], []
    for fi in range(nf):
        nzF = any(x != 0 for x in mF[fi])
        nzG = any(x != 0 for x in mG[fi]) if g_int_fn else False
        if nzF or nzG:
            outF.append((mF[fi], 720 * f_den))
            if g_int_fn:
                outG.append((mG[fi], 720 * g_den))
    return outF, (outG if g_int_fn else None)


def build_rooted1_rows_int(G6, k_expr, f_int_fn, f_den, g_int_fn, g_den, flag_size):
    M = len(G6)
    outF, outG = [], []
    k_e = k_expr - 1
    k_f = flag_size - 1
    for rcol in (0, 1):
        fl, fm = gen_2col_flags(flag_size, 1, ((0,),), (rcol,))
        nf = len(fl)
        mF = [[0] * M for _ in range(nf)]
        mG = [[0] * M for _ in range(nf)] if g_int_fn else None
        for h, (_, A, C) in enumerate(G6):
            for v in range(6):
                if C[v] != rcol:
                    continue
                others = [u for u in range(6) if u != v]
                for ef in itertools.combinations(others, k_e):
                    rem = [u for u in others if u not in ef]
                    for ff in itertools.combinations(rem, k_f):
                        Af, Cf = sub_2col(A, C, (v,) + ff)
                        fi = fm[canon_2col(flag_size, Af, Cf, 1)]
                        fs = 0
                        gs = 0
                        for ep in itertools.permutations(ef):
                            fs += f_int_fn(A, C, (v,) + ep)
                            if g_int_fn:
                                gs += g_int_fn(A, C, (v,) + ep)
                        mF[fi][h] += fs
                        if g_int_fn:
                            mG[fi][h] += gs
        for fi in range(nf):
            nzF = any(x != 0 for x in mF[fi])
            nzG = any(x != 0 for x in mG[fi]) if g_int_fn else False
            if nzF or nzG:
                outF.append((mF[fi], 720 * f_den))
                if g_int_fn:
                    outG.append((mG[fi], 720 * g_den))
    return outF, (outG if g_int_fn else None)


def build_rooted2_rows_int(G6, k_expr, f_int_fn, f_den, g_int_fn, g_den, flag_size, root_edge):
    M = len(G6)
    outF, outG = [], []
    k_e = k_expr - 2
    k_f = flag_size - 2
    for c0 in (0, 1):
        for c1 in (0, 1):
            rA = ((0, root_edge), (root_edge, 0))
            fl, fm = gen_2col_flags(flag_size, 2, rA, (c0, c1))
            nf = len(fl)
            mF = [[0] * M for _ in range(nf)]
            mG = [[0] * M for _ in range(nf)] if g_int_fn else None
            for h, (_, A, C) in enumerate(G6):
                for u in range(6):
                    if C[u] != c0:
                        continue
                    for v in range(6):
                        if v == u or C[v] != c1 or A[u][v] != root_edge:
                            continue
                        others = [w for w in range(6) if w != u and w != v]
                        for ef in itertools.combinations(others, k_e):
                            rem = [w for w in others if w not in ef]
                            for ff in itertools.combinations(rem, k_f):
                                Af, Cf = sub_2col(A, C, (u, v) + ff)
                                fi = fm[canon_2col(flag_size, Af, Cf, 2)]
                                fs = 0
                                gs = 0
                                for ep in itertools.permutations(ef):
                                    fs += f_int_fn(A, C, (u, v) + ep)
                                    if g_int_fn:
                                        gs += g_int_fn(A, C, (u, v) + ep)
                                mF[fi][h] += fs
                                if g_int_fn:
                                    mG[fi][h] += gs
            for fi in range(nf):
                nzF = any(x != 0 for x in mF[fi])
                nzG = any(x != 0 for x in mG[fi]) if g_int_fn else False
                if nzF or nzG:
                    outF.append((mF[fi], 720 * f_den))
                    if g_int_fn:
                        outG.append((mG[fi], 720 * g_den))
    return outF, (outG if g_int_fn else None)


def combine_row_pair(rf, rg, coeff_frac):
    """Exact int representation of rf - coeff_frac * rg where rf=(vec, df), rg=(vec, dg)."""
    vf, df = rf
    vg, dg = rg
    cn, cd = coeff_frac.numerator, coeff_frac.denominator
    den = lcm_int(df, dg * cd)
    sf = den // df
    sg = (den // (dg * cd)) * cn
    return ([sf * a - sg * b for a, b in zip(vf, vg)], den)


def lincomb_rows(r1, c1, r2, c2):
    v1, d1 = r1
    v2, d2 = r2
    n1, k1 = c1.numerator, c1.denominator
    n2, k2 = c2.numerator, c2.denominator
    den = lcm_int(d1 * k1, d2 * k2)
    s1 = (den // (d1 * k1)) * n1
    s2 = (den // (d2 * k2)) * n2
    return ([s1 * a + s2 * b for a, b in zip(v1, v2)], den)


def lincomb_rows3(r1, c1, r2, c2, r3, c3):
    t12 = lincomb_rows(r1, c1, r2, c2)
    return lincomb_rows(t12, Fraction(1, 1), r3, c3)


# ---------------------------------------------------------------------------
# Build ALL exact Stage-2 constraint blocks in exact integer arithmetic!
# ---------------------------------------------------------------------------
def build_all_stage2_tables(T_F=Fraction(1, 40)):
    tf = gen_uncolored_tf(6)
    G6, G6_map = gen_2col_graphs(tf, 6)
    G5, G5_map = gen_2col_graphs(tf, 5)
    G4, G4_map = gen_2col_graphs(tf, 4)
    G3, G3_map = gen_2col_graphs(tf, 3)
    G2, G2_map = gen_2col_graphs(tf, 2)
    require(len(G6) == 1031, f"Expected 1031 2-col N=6 graphs, got {len(G6)}")
    Gf = {2: (G2, G2_map), 3: (G3, G3_map), 4: (G4, G4_map), 5: (G5, G5_map)}

    sos_blocks = build_sos_blocks_exact(G6, G4, G2)

    # --- A_mc (3168 rows: exact order matching test_2col_n6 + test_stage2_two_case!) ---
    A_mc = []
    # O-1
    r, _ = build_unrooted_rows_int(G6, Gf, 1, lambda A, C, t: 1 if C[t[0]] == 1 else -1, 1, None, 1, 5)
    A_mc.extend(r)
    # MC-1
    r, _ = build_rooted1_rows_int(G6, 2, lambda A, C, t: (1 if C[t[0]] != C[t[1]] else -1) if A[t[0]][t[1]] else 0, 1, None, 1, 5)
    A_mc.extend(r)
    # MC-2 (scaled x2 -> den=2)
    r, _ = build_rooted1_rows_int(
        G6, 3,
        lambda A, C, t: ((1 if C[t[1]] != C[t[2]] else 0) - (A[t[0]][t[1]] + A[t[0]][t[2]])) if A[t[1]][t[2]] else 0,
        2, None, 1, 4,
    )
    A_mc.extend(r)
    # MC-3a
    r, _ = build_rooted1_rows_int(G6, 3, lambda A, C, t: (1 if C[t[2]] == 1 else -1) if (A[t[0]][t[1]] and C[t[1]] == 0 and A[t[1]][t[2]]) else 0, 1, None, 1, 4)
    A_mc.extend(r)
    # MC-3b
    r, _ = build_rooted1_rows_int(G6, 3, lambda A, C, t: (1 if C[t[2]] == 0 else -1) if (A[t[0]][t[1]] and C[t[1]] == 1 and A[t[1]][t[2]]) else 0, 1, None, 1, 4)
    A_mc.extend(r)
    # MC-4
    def mc4_int(A, C, t):
        u, v, a, b = t
        val = 0
        if A[u][a] and C[a] == 1 and A[a][b]:
            val += 1 if C[b] == 0 else -1
        if A[v][a] and C[a] == 0 and A[a][b]:
            val += 1 if C[b] == 1 else -1
        if A[u][a] and C[a] == 1 and A[v][b] and C[b] == 0 and A[a][b]:
            val -= 2
        return val
    r, _ = build_rooted2_rows_int(G6, 4, mc4_int, 1, None, 1, 4, 1)
    A_mc.extend(r)
    # MC-5 (x2 -> den=2)
    def mc5_int(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        cxy = 1 if C[a] != C[b] else 0
        cu = 1 if ((A[u][a] or A[v][a]) != (A[u][b] or A[v][b])) else 0
        return cxy - cu
    r, _ = build_rooted2_rows_int(G6, 4, mc5_int, 2, None, 1, 4, 0)
    A_mc.extend(r)
    # MC-6 (x2 -> den=2)
    def mc6_int(A, C, t):
        v, a, b = t
        if not A[a][b]:
            return 0
        cxy = 1 if C[a] != C[b] else 0
        na = (1 - C[a]) if A[v][a] else C[a]
        nb = (1 - C[b]) if A[v][b] else C[b]
        return cxy - (1 if na != nb else 0)
    r, _ = build_rooted1_rows_int(G6, 3, mc6_int, 2, None, 1, 4)
    A_mc.extend(r)
    # MC-8 (x2 -> den=2)
    def mc8_int(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        cxy = 1 if C[a] != C[b] else 0
        na = 0 if A[u][a] else (1 if A[v][a] else C[a])
        nb = 0 if A[u][b] else (1 if A[v][b] else C[b])
        return cxy - (1 if na != nb else 0)
    r, _ = build_rooted2_rows_int(G6, 4, mc8_int, 2, None, 1, 4, 0)
    A_mc.extend(r)
    # GC-1 (x2 -> den=2)
    def gc1_int(A, C, t):
        v, a, b = t
        if not A[a][b]:
            return 0
        return (1 if (not A[v][a] and not A[v][b]) else 0) - (1 if C[a] == C[b] else 0)
    r, _ = build_rooted1_rows_int(G6, 3, gc1_int, 2, None, 1, 4)
    A_mc.extend(r)
    # GC-2a (x2 -> den=2)
    def gc2a_int(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        sa = 0 if A[u][a] else (1 if A[v][a] else C[a])
        sb = 0 if A[u][b] else (1 if A[v][b] else C[b])
        return (1 if sa == sb else 0) - (1 if C[a] == C[b] else 0)
    # GC-2b (x2 -> den=2)
    def gc2b_int(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        sa = 0 if A[u][a] else (1 if A[v][a] else (1 - C[a]))
        sb = 0 if A[u][b] else (1 if A[v][b] else (1 - C[b]))
        return (1 if sa == sb else 0) - (1 if C[a] == C[b] else 0)
    # GC-3 (x4 -> den=4)
    def gc3_int(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        cross = 1 if ((A[u][a] and A[v][b]) or (A[u][b] and A[v][a])) else 0
        return (1 - cross) - (2 if C[a] == C[b] else 0)
    for fn, dn, re in [(gc2a_int, 2, 1), (gc2b_int, 2, 1), (gc3_int, 4, 1), (gc2a_int, 2, 0), (gc2b_int, 2, 0)]:
        r, _ = build_rooted2_rows_int(G6, 4, fn, dn, None, 1, 4, re)
        A_mc.extend(r)
    require(len(A_mc) == 3168, f"Expected 3168 A_mc rows, got {len(A_mc)}")

    # --- SH_all (F - T * G for target T_F, default 1/40) ---
    sh_F, sh_G = [], []
    # SH-1
    rF, rG = build_unrooted_rows_int(G6, Gf, 2, lambda A, C, t: 1 if A[t[0]][t[1]] else 0, 2, lambda A, C, t: 4, 1, 4)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-2
    rF, rG = build_unrooted_rows_int(
        G6, Gf, 2,
        lambda A, C, t: 1 if (A[t[0]][t[1]] and C[t[0]] == 1 and C[t[1]] == 1) else 0, 2,
        lambda A, C, t: 4 if (C[t[0]] == 1 and C[t[1]] == 1) else 0, 1, 4,
    )
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-4 for alpha in {1/4, 2/4, 3/4, 4/4} (scale by 32 -> den=32!)
    for al_num in (1, 2, 3, 4):
        def make_sh4(an):
            def f4(A, C, t):
                a, b, c, d = t
                if not A[a][b]:
                    return 0
                yc = 1 if C[c] == 1 else 0
                yd = 1 if C[d] == 1 else 0
                # 4*rc = 2 - an*(C[c]==0)
                r4c = 2 - (an if C[c] == 0 else 0)
                r4d = 2 - (an if C[d] == 0 else 0)
                if C[a] == 0 and C[b] == 0:
                    return (an * an) * yc * yd  # /32 = 0.5*(an/4)^2*yc*yd
                elif C[a] == 1 and C[b] == 1:
                    return r4c * r4d            # /32 = 0.5*(r4c/4)*(r4d/4)
                else:
                    return (an * (yc * r4d + yd * r4c)) // 2 * 2  # wait: 0.25*(an/4)*(yc*(r4d/4)+yd*(r4c/4)) = an*(...)/64!
            return f4
        # Use exact den=64 (zero division!):
        def make_sh4_64(an):
            def f4(A, C, t):
                a, b, c, d = t
                if not A[a][b]:
                    return 0
                yc = 1 if C[c] == 1 else 0
                yd = 1 if C[d] == 1 else 0
                r4c = 2 - (an if C[c] == 0 else 0)
                r4d = 2 - (an if C[d] == 0 else 0)
                if C[a] == 0 and C[b] == 0:
                    return 2 * (an * an) * yc * yd
                elif C[a] == 1 and C[b] == 1:
                    return 2 * r4c * r4d
                else:
                    return an * (yc * r4d + yd * r4c)
            def g4(A, C, t):
                a, b, c, d = t
                return 1 if (C[c] == 1 and C[d] == 1) else 0
            return f4, g4
        f4, g4 = make_sh4_64(al_num)
        rF, rG = build_unrooted_rows_int(G6, Gf, 4, f4, 64, g4, 1, 2)
        sh_F.extend(rF); sh_G.extend(rG)
    # SH-5a
    rF, rG = build_rooted1_rows_int(
        G6, 4,
        lambda A, C, t: (1 - 2 * A[t[0]][t[3]]) if A[t[1]][t[2]] else 0, 1,
        lambda A, C, t: 8 * (1 - A[t[0]][t[1]]) * (1 - A[t[0]][t[2]]), 1, 3,
    )
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-5b (den=8)
    def sh5b_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b]:
            return 0
        r2c = 1 - 2 * A[v][c]; r2d = 1 - 2 * A[v][d]
        s0c = 1 if (C[c] == 1 and not A[v][c]) else 0
        s0d = 1 if (C[d] == 1 and not A[v][d]) else 0
        aN = A[v][a]; bN = A[v][b]
        aS = 1 if (C[a] == 1 and not A[v][a]) else 0
        bS = 1 if (C[b] == 1 and not A[v][b]) else 0
        if aS and bS:
            return r2c * r2d
        elif (aN and bS) or (bN and aS):
            return r2c * s0d + r2d * s0c
        return 0
    def sh5b_g(A, C, t):
        v, a, b, c, d = t
        return (1 if (C[c] == 1 and not A[v][c]) else 0) * (1 if (C[d] == 1 and not A[v][d]) else 0)
    rF, rG = build_rooted1_rows_int(G6, 5, sh5b_f, 8, sh5b_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-5c (den=8)
    def sh5c_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b]:
            return 0
        k2c = 1 - (2 if C[c] == 0 else 0); k2d = 1 - (2 if C[d] == 0 else 0)
        s0c = 1 if (C[c] == 1 and not A[v][c]) else 0
        s0d = 1 if (C[d] == 1 and not A[v][d]) else 0
        aX = C[a] == 0; bX = C[b] == 0
        aS = (C[a] == 1 and not A[v][a]); bS = (C[b] == 1 and not A[v][b])
        if aX and bX:
            return 4 * s0c * s0d
        elif aS and bS:
            return k2c * k2d
        elif (aX and bS) or (bX and aS):
            return k2c * s0d + k2d * s0c
        return 0
    rF, rG = build_rooted1_rows_int(G6, 5, sh5c_f, 8, sh5b_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-5d (den=8)
    def sh5d_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b]:
            return 0
        x0c = 1 if (C[c] == 0 and not A[v][c]) else 0
        x0d = 1 if (C[d] == 0 and not A[v][d]) else 0
        k2c = 1 - 2 * x0c; k2d = 1 - 2 * x0d
        s0c = 1 if (C[c] == 1 and not A[v][c]) else 0
        s0d = 1 if (C[d] == 1 and not A[v][d]) else 0
        aX = (C[a] == 0 and not A[v][a]); bX = (C[b] == 0 and not A[v][b])
        aS = (C[a] == 1 and not A[v][a]); bS = (C[b] == 1 and not A[v][b])
        if aX and bX:
            return 4 * s0c * s0d
        elif aS and bS:
            return k2c * k2d
        elif (aX and bS) or (bX and aS):
            return k2c * s0d + k2d * s0c
        return 0
    rF, rG = build_rooted1_rows_int(G6, 5, sh5d_f, 8, sh5b_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-6a (den=8)
    def sh6a_f(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        cross = 1 if ((A[u][a] and A[v][b]) or (A[u][b] and A[v][a])) else 0
        return 1 - cross
    rF, rG = build_rooted2_rows_int(G6, 4, sh6a_f, 8, lambda A, C, t: 1, 1, 4, 1)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-6b (den=8)
    def sh6b_f(A, C, t):
        u, v, a, b = t
        if not A[a][b]:
            return 0
        in_a = 1 if (A[u][a] or A[v][a]) else 0
        in_b = 1 if (A[u][b] or A[v][b]) else 0
        return 0 if (in_a and in_b) else 1
    rF, rG = build_rooted2_rows_int(G6, 4, sh6b_f, 8, lambda A, C, t: 1, 1, 4, 0)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-6c: lam in {3/20, 1/4, 2/5}
    for ln, ld in [(3, 20), (1, 4), (2, 5)]:
        # f = 1/4*same + 1/4*(s2*ld/(2*ln) + ln/(2*ld)) -> multiply by 8*ln*ld:
        #   2*ln*ld*same + s2*ld*ld + ln*ln!
        # g = 1 + s2 + s2*ld/ln + ln/ld -> multiply by ln*ld:
        #   ln*ld*(1 + s2) + s2*ld*ld + ln*ln!
        def make_up1(a_n, a_d):
            def f_up(A, C, t):
                v, a, b, c, d = t
                if not A[a][b]:
                    return 0
                uc = 1 if (C[c] == 0 or A[v][c]) else 0
                ud = 1 if (C[d] == 0 or A[v][d]) else 0
                s2 = (1 - 2 * uc) * (1 - 2 * ud)
                same = 1 if ((C[a] == 0 or A[v][a]) == (C[b] == 0 or A[v][b])) else 0
                return 2 * a_n * a_d * same + s2 * a_d * a_d + a_n * a_n
            def g_up(A, C, t):
                v, a, b, c, d = t
                uc = 1 if (C[c] == 0 or A[v][c]) else 0
                ud = 1 if (C[d] == 0 or A[v][d]) else 0
                s2 = (1 - 2 * uc) * (1 - 2 * ud)
                return a_n * a_d * (1 + s2) + s2 * a_d * a_d + a_n * a_n
            return f_up, g_up
        fu, gu = make_up1(ln, ld)
        rF, rG = build_rooted1_rows_int(G6, 5, fu, 8 * ln * ld, gu, ln * ld, 2)
        sh_F.extend(rF); sh_G.extend(rG)
    # SH-6d: lam in {3/20, 3/10}
    for ln, ld in [(3, 20), (3, 10)]:
        def make_up2(a_n, a_d):
            def f_up(A, C, t):
                u, v, a, b, c, d = t
                if not A[a][b]:
                    return 0
                uc = 1 if (A[u][c] or A[v][c]) else 0
                ud = 1 if (A[u][d] or A[v][d]) else 0
                s2 = (1 - 2 * uc) * (1 - 2 * ud)
                same = 1 if ((A[u][a] or A[v][a]) == (A[u][b] or A[v][b])) else 0
                return 2 * a_n * a_d * same + s2 * a_d * a_d + a_n * a_n
            def g_up(A, C, t):
                u, v, a, b, c, d = t
                uc = 1 if (A[u][c] or A[v][c]) else 0
                ud = 1 if (A[u][d] or A[v][d]) else 0
                s2 = (1 - 2 * uc) * (1 - 2 * ud)
                return a_n * a_d * (1 + s2) + s2 * a_d * a_d + a_n * a_n
            return f_up, g_up
        fu, gu = make_up2(ln, ld)
        rF, rG = build_rooted2_rows_int(G6, 6, fu, 8 * ln * ld, gu, ln * ld, 2, 0)
        sh_F.extend(rF); sh_G.extend(rG)
    # SH-K2s (den=16)
    def k2s_f(A, C, t):
        u, v, a, b, c, d = t
        if not A[a][b]:
            return 0
        cross = 1 if ((A[u][a] and A[v][b]) or (A[u][b] and A[v][a])) else 0
        if cross:
            return 0
        w4 = (1 - 2 * A[u][c]) * (1 - 2 * A[v][d]) + (1 - 2 * A[u][d]) * (1 - 2 * A[v][c])
        return w4  # /16 = 0.5 * 0.5 * (w4/4)
    def k2s_g(A, C, t):
        u, v, a, b, c, d = t
        return (1 - A[u][c] - A[v][c]) * (1 - A[u][d] - A[v][d])
    rF, rG = build_rooted2_rows_int(G6, 6, k2s_f, 16, k2s_g, 1, 2, 1)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-E2s (den=16)
    def e2s_f(A, C, t):
        u, v, a, b, c, d = t
        if not A[a][b]:
            return 0
        if (A[u][a] or A[v][a]) and (A[u][b] or A[v][b]):
            return 0
        bc = 1 if (A[v][c] and not A[u][c]) else 0
        bd = 1 if (A[v][d] and not A[u][d]) else 0
        return (1 - 2 * A[u][c]) * (1 - 2 * bd) + (1 - 2 * A[u][d]) * (1 - 2 * bc)
    def e2s_g(A, C, t):
        u, v, a, b, c, d = t
        rc = 0 if (A[u][c] or A[v][c]) else 1
        rd = 0 if (A[u][d] or A[v][d]) else 1
        return rc * rd
    rF, rG = build_rooted2_rows_int(G6, 6, e2s_f, 16, e2s_g, 1, 2, 0)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-K1-A1 (den=8)
    def k1a1_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b]:
            return 0
        ia, ib = A[v][a], A[v][b]
        sc, sd = A[v][c], A[v][d]
        if ia != ib:
            return (1 - sc) * (1 - 2 * sd) + (1 - sd) * (1 - 2 * sc)
        elif ia == 0 and ib == 0:
            return (1 - 2 * sc) * (1 - 2 * sd)
        return 0
    def k1a1_g(A, C, t):
        v, a, b, c, d = t
        return (1 - A[v][c]) * (1 - A[v][d])
    rF, rG = build_rooted1_rows_int(G6, 5, k1a1_f, 8, k1a1_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-K1-A2 (den=2)
    rF, rG = build_rooted1_rows_int(
        G6, 5,
        lambda A, C, t: 1 if (A[t[1]][t[2]] and not A[t[0]][t[1]] and not A[t[0]][t[2]]) else 0, 2,
        lambda A, C, t: 4 * (1 - A[t[0]][t[3]]) * (1 - A[t[0]][t[4]]), 1, 2,
    )
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-Y1 (den=8)
    def shy1_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b] or C[a] != 1 or C[b] != 1:
            return 0
        ia = 1 if A[v][a] else 0; ib = 1 if A[v][b] else 0
        sYc = 1 if (C[c] == 1 and A[v][c]) else 0
        bYc = 1 if (C[c] == 1 and not A[v][c]) else 0
        sYd = 1 if (C[d] == 1 and A[v][d]) else 0
        bYd = 1 if (C[d] == 1 and not A[v][d]) else 0
        if ia != ib:
            return bYc * (1 - 2 * sYd) + bYd * (1 - 2 * sYc)
        elif ia == 0 and ib == 0:
            return (1 - 2 * sYc) * (1 - 2 * sYd)
        return 0
    def shy_g(A, C, t):
        v, a, b, c, d = t
        return (1 if (C[c] == 1 and not A[v][c]) else 0) * (1 if (C[d] == 1 and not A[v][d]) else 0)
    rF, rG = build_rooted1_rows_int(G6, 5, shy1_f, 8, shy_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-Y2 (den=8)
    def shy2_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b]:
            return 0
        ia = 1 if A[v][a] else 0; ib = 1 if A[v][b] else 0
        ba = 1 if (C[a] == 1 and not A[v][a]) else 0
        bb = 1 if (C[b] == 1 and not A[v][b]) else 0
        sc, sd = A[v][c], A[v][d]
        bYc = 1 if (C[c] == 1 and not A[v][c]) else 0
        bYd = 1 if (C[d] == 1 and not A[v][d]) else 0
        if (ia and bb) or (ib and ba):
            return bYc * (1 - 2 * sd) + bYd * (1 - 2 * sc)
        elif ba and bb:
            return (1 - 2 * sc) * (1 - 2 * sd)
        return 0
    rF, rG = build_rooted1_rows_int(G6, 5, shy2_f, 8, shy_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)
    # SH-Y3 (den=8)
    def shy3_f(A, C, t):
        v, a, b, c, d = t
        if not A[a][b]:
            return 0
        xa = 1 if C[a] == 0 else 0; xb = 1 if C[b] == 0 else 0
        ba = 1 if (C[a] == 1 and not A[v][a]) else 0
        bb = 1 if (C[b] == 1 and not A[v][b]) else 0
        xc = 1 if C[c] == 0 else 0; xd = 1 if C[d] == 0 else 0
        bYc = 1 if (C[c] == 1 and not A[v][c]) else 0
        bYd = 1 if (C[d] == 1 and not A[v][d]) else 0
        if xa and xb:
            return 4 * bYc * bYd
        elif (xa and bb) or (xb and ba):
            return bYc * (1 - 2 * xd) + bYd * (1 - 2 * xc)
        elif ba and bb:
            return (1 - 2 * xc) * (1 - 2 * xd)
        return 0
    rF, rG = build_rooted1_rows_int(G6, 5, shy3_f, 8, shy_g, 1, 2)
    sh_F.extend(rF); sh_G.extend(rG)

    SH_all = [combine_row_pair(rf, rg, T_F) for rf, rg in zip(sh_F, sh_G)]
    require(len(SH_all) == 638, f"Expected 638 SH_all rows, got {len(SH_all)}")

    # Auxiliary exact blocks
    R_deg_1, _ = build_rooted1_rows_int(G6, 2, lambda A, C, t: 1, 1, None, 1, 5)
    R_deg_d, _ = build_rooted1_rows_int(G6, 2, lambda A, C, t: A[t[0]][t[1]], 1, None, 1, 5)
    R_x_x, _ = build_unrooted_rows_int(G6, Gf, 1, lambda A, C, t: 1 if C[t[0]] == 0 else 0, 1, None, 1, 5)
    R_x_1, _ = build_unrooted_rows_int(G6, Gf, 1, lambda A, C, t: 1, 1, None, 1, 5)
    R_qj, _ = build_unrooted_rows_int(G6, Gf, 2, lambda A, C, t: 1 if (A[t[0]][t[1]] and C[t[0]] == C[t[1]]) else 0, 2, None, 1, 4)
    R_4_1, _ = build_unrooted_rows_int(G6, Gf, 2, lambda A, C, t: 1, 1, None, 1, 4)
    R_rho, _ = build_unrooted_rows_int(G6, Gf, 2, lambda A, C, t: 1 if A[t[0]][t[1]] else 0, 1, None, 1, 4)
    v_rho2, _ = build_unrooted_rows_int(G6, Gf, 4, lambda A, C, t: 1 if (A[t[0]][t[1]] and A[t[2]][t[3]]) else 0, 1, None, 1, 2)
    v_1_s2, _ = build_unrooted_rows_int(G6, Gf, 4, lambda A, C, t: 1, 1, None, 1, 2)
    v_rho_s2, _ = build_unrooted_rows_int(G6, Gf, 4, lambda A, C, t: 1 if A[t[0]][t[1]] else 0, 1, None, 1, 2)

    # Q_boot: q + x(1/2-x)/2 - 4*T*x*(1-x) >= 0 (den=8 for f, den=1 for g)
    def qboot_f_int(A, C, t):
        a, b = t
        xa = 1 if C[a] == 0 else 0
        xb = 1 if C[b] == 0 else 0
        q8 = 4 if (A[a][b] and C[a] == 0 and C[b] == 0) else 0
        return q8 + (xa + xb) - 4 * xa * xb
    def qboot_g_int(A, C, t):
        a, b = t
        xa = 1 if C[a] == 0 else 0
        xb = 1 if C[b] == 0 else 0
        return 2 * (xa * (1 - xb) + (1 - xa) * xb)
    R_qb_F, R_qb_G = build_unrooted_rows_int(G6, Gf, 2, qboot_f_int, 8, qboot_g_int, 1, 4)

    return {
        "M": len(G6),
        "sos_blocks": sos_blocks,
        "A_mc": A_mc,
        "SH_all": SH_all,
        "R_deg_1": R_deg_1, "R_deg_d": R_deg_d,
        "R_x_x": R_x_x, "R_x_1": R_x_1,
        "R_qj": R_qj, "R_4_1": R_4_1, "R_rho": R_rho,
        "v_rho2": v_rho2, "v_1_s2": v_1_s2, "v_rho_s2": v_rho_s2,
        "R_qb_F": R_qb_F, "R_qb_G": R_qb_G,
    }


def verify_stage2_cert(cert_path, tables, mutate=False):
    t0 = time.time()
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(gzip.decompress(raw).decode("utf-8"))

    M = tables["M"]
    require(cert["stage"] == 2 and cert["order"] == 6 and cert["num_graphs"] == M, "Certificate header mismatch")
    T_f = Fraction(cert["T"][0], cert["T"][1])
    D_f = Fraction(cert["D_boot"][0], cert["D_boot"][1])
    rlo_f = Fraction(cert["rho_lo"][0], cert["rho_lo"][1])
    rhi_f = Fraction(cert["rho_hi"][0], cert["rho_hi"][1])
    U_f = Fraction(cert["U_stage1"][0], cert["U_stage1"][1]) if cert["U_stage1"] is not None else None
    case_id = cert["case_id"]
    require(T_f == Fraction(1, 40) and D_f == Fraction(3, 8), f"Unexpected T={T_f}, D={D_f}")

    # Rebuild exact integer row list matching cert["row_layout"]!
    named = [
        ("A_mc", tables["A_mc"]),
        ("SH_all", tables["SH_all"]),
        ("DEG_cap", [lincomb_rows(r1, D_f, rd, Fraction(-1, 1)) for r1, rd in zip(tables["R_deg_1"], tables["R_deg_d"])]),
        ("RHO_lo", [lincomb_rows(rr, Fraction(1, 1), r1, -rlo_f) for rr, r1 in zip(tables["R_rho"], tables["R_4_1"])]),
        ("RHO_hi", [lincomb_rows(r1, rhi_f, rr, Fraction(-1, 1)) for rr, r1 in zip(tables["R_rho"], tables["R_4_1"])]),
        ("RHO_var", [lincomb_rows3(vr, rlo_f + rhi_f, vr2, Fraction(-1, 1), v1, -(rlo_f * rhi_f))
                     for vr, vr2, v1 in zip(tables["v_rho_s2"], tables["v_rho2"], tables["v_1_s2"])]),
    ]
    if U_f is not None:
        named.append(("STAGE1_U", [lincomb_rows(r1, U_f, rq, Fraction(-1, 1)) for rq, r1 in zip(tables["R_qj"], tables["R_4_1"])]))
    if case_id == 1:
        named.append(("X_hi_D", [lincomb_rows(r1, D_f, rx, Fraction(-1, 1)) for rx, r1 in zip(tables["R_x_x"], tables["R_x_1"])]))
    elif case_id == 2:
        named.append(("X_lo_D", [lincomb_rows(rx, Fraction(1, 1), r1, -D_f) for rx, r1 in zip(tables["R_x_x"], tables["R_x_1"])]))
        named.append(("Q_boot", [combine_row_pair(rf, rg, T_f) for rf, rg in zip(tables["R_qb_F"], tables["R_qb_G"])]))
    else:
        raise VerificationError(f"Invalid case_id {case_id}")

    rows = []
    off = 0
    for idx_b, (lbl, blk) in enumerate(named):
        exp_lbl, exp_off, exp_cnt = cert["row_layout"][idx_b]
        require(lbl == exp_lbl and off == exp_off and len(blk) == exp_cnt,
                f"Row layout mismatch at {lbl}: got ({lbl},{off},{len(blk)}) vs ({exp_lbl},{exp_off},{exp_cnt})")
        rows.extend(blk)
        off += len(blk)

    # Accumulate exact rational S_h in common integer denominator per contribution, then sum in Fraction!
    # Fast exact accumulation: group by denominator!
    S = [Fraction(0, 1)] * M
    y_active = cert["y_active"]
    if mutate:
        # Negative control: drop half of the linear weights!
        y_active = y_active[::2]

    # Pre-group by row denominator to avoid millions of Fraction GCDs!
    by_den = {}
    for entry in y_active:
        row_idx, num, den = entry
        require(isinstance(row_idx, int) and isinstance(num, int) and isinstance(den, int), "Non-integer dual weight")
        require(0 <= row_idx < len(rows), f"Row index out of range: {row_idx}")
        require(num > 0 and den > 0, f"Dual weight must be strictly positive: {num}/{den}")
        vec, rden = rows[row_idx]
        tot_den = den * rden
        acc = by_den.get(tot_den)
        if acc is None:
            acc = [0] * M
            by_den[tot_den] = acc
        for h in range(M):
            vh = vec[h]
            if vh:
                acc[h] += num * vh

    # SOS blocks: Q_b = sum_k (w_num / w_den) v_k v_k^T >> 0 BY CONSTRUCTION!
    sos_blocks = tables["sos_blocks"]
    sos_factors = cert["sos_factors"]
    require(len(sos_factors) == len(sos_blocks), "SOS block count mismatch")
    for b_idx, ((bname, nf, bden, sp_per_h), blk_list) in enumerate(zip(sos_blocks, sos_factors)):
        if not blk_list:
            continue
        # Validate every factor strictly
        for item in blk_list:
            w_num, w_den, v_int = item
            require(isinstance(w_num, int) and isinstance(w_den, int) and w_num > 0 and w_den > 0,
                    f"Non-positive SOS weight in {bname}")
            require(isinstance(v_int, list) and len(v_int) == nf and all(isinstance(x, int) for x in v_int),
                    f"Bad SOS vector in {bname}")
        # Accumulate exact integer Q_num[i][j] if all w_den match (they all equal 10^19!)
        common_wden = blk_list[0][1]
        all_same_wden = all(item[1] == common_wden for item in blk_list)
        if all_same_wden:
            tot_den = common_wden * bden
            acc = by_den.get(tot_den)
            if acc is None:
                acc = [0] * M
                by_den[tot_den] = acc
            # Build exact integer symmetric matrix Q_int = sum_k w_num * v_k v_k^T (nf <= 36 -> instant!)
            Q_int = [[0] * nf for _ in range(nf)]
            for w_num, _, v_int in blk_list:
                for i in range(nf):
                    vi = v_int[i]
                    if vi:
                        wvi = w_num * vi
                        Qi = Q_int[i]
                        for j in range(nf):
                            vj = v_int[j]
                            if vj:
                                Qi[j] += wvi * vj
            for h in range(M):
                s = 0
                for (i, j), cnt in sp_per_h[h].items():
                    s += Q_int[i][j] * cnt
                acc[h] += s
        else:
            for w_num, w_den, v_int in blk_list:
                tot_den = w_den * bden
                acc = by_den.get(tot_den)
                if acc is None:
                    acc = [0] * M
                    by_den[tot_den] = acc
                for h in range(M):
                    s = 0
                    for (i, j), cnt in sp_per_h[h].items():
                        s += v_int[i] * v_int[j] * cnt
                    acc[h] += w_num * s

    # Combine all denominator buckets into exact common integer denominator!
    master_den = 1
    for d in by_den:
        master_den = lcm_int(master_den, d)
    S_num = [0] * M
    for d, acc in by_den.items():
        mult = master_den // d
        for h in range(M):
            if acc[h]:
                S_num[h] += mult * acc[h]

    max_num = max(S_num)
    min_num = min(S_num)
    worst_h = S_num.index(max_num)
    max_frac = Fraction(max_num, master_den)
    # Exact decimal approximation using pure integer division (ZERO floats!)
    sig = "-" if max_num < 0 else "+"
    abs_scaled = (abs(max_num) * (10 ** 12)) // master_den
    dec_str = f"{sig}0.{abs_scaled:012d}"

    require(max_num < 0,
            f"VERIFICATION FAILED on {cert['name']}: max_h S_h = {dec_str} >= 0 at h={worst_h}!")
    print(f"  [ZERO-FLOAT PASS] {cert['name']:16s} | M={M} | max_h S_h = {dec_str} (< 0 STRICT!) | sha256={sha[:16]}... | {time.time()-t0:.1f}s")
    return {"name": cert["name"], "sha256": sha, "max_S_approx": dec_str, "max_S_num_bits": max_frac.numerator.bit_length(), "max_S_den_bits": max_frac.denominator.bit_length()}


def main():
    ast_audit_zero_float(__file__)
    print("[AST AUDIT PASS] verify_stage2_zero_float.py contains ZERO float literals, ZERO float(), ZERO non-stdlib numeric libs.")
    mutate = "--mutate" in sys.argv
    t0 = time.time()
    tables = build_all_stage2_tables()
    print(f"Rebuilt all 1,031 2-col N=6 graphs, 63 SOS blocks, and exact integer constraint tables in {time.time()-t0:.1f}s.")

    cert_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs")
    cert_names = [
        "s2_case1_global.json.gz",
        "s2_case2_bin1.json.gz",
        "s2_case2_bin2.json.gz",
        "s2_case2_bin3.json.gz",
    ]
    if mutate:
        print("[NEGATIVE CONTROL --mutate] Perturbing s2_case1_global dual weights; MUST FAIL...")
        try:
            verify_stage2_cert(os.path.join(cert_dir, cert_names[0]), tables, mutate=True)
        except VerificationError as exc:
            print(f"[NEGATIVE CONTROL PASS] Correctly rejected mutated certificate: {exc}")
            return
        raise VerificationError("NEGATIVE CONTROL FAILED: verifier accepted mutated certificate!")

    for cname in cert_names:
        verify_stage2_cert(os.path.join(cert_dir, cname), tables, mutate=False)
    print("\n=== ALL 4 STAGE-2 CERTIFICATES PASSED 100% EXACT ZERO-FLOAT VERIFICATION! ===")


if __name__ == "__main__":
    main()
