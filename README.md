# Unconditional Proof of $\beta(G) \le \frac{1}{40} n^2$ for Erdős Problem #128

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![AIRR Working Paper](https://img.shields.io/badge/AIRR-ARR--2026--2V7YEC5KJJ8M1S46-0F4C81)](https://airr.science/papers/ARR-2026-2V7YEC5KJJ8M1S46/)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Working Paper:** [`ARR-2026-2V7YEC5KJJ8M1S46`](https://airr.science/papers/ARR-2026-2V7YEC5KJJ8M1S46/)

## Headline Result

Every finite triangle-free graph $G$ on $n \ge 1$ vertices contains an induced subgraph on $\lfloor n/2 \rfloor$ vertices with at most
$$\beta(G) \le \frac{1}{40} n^2 = 0.0250\, n^2$$
edges.

This breaks the historic $n^2/40$ barrier **unconditionally** — with **zero** external citation to Balogh–Clemen–Lidický (2021) or Razborov (2022), **zero** floating-point arithmetic in verification, and **zero** asymptotic $n \ge n_0$ threshold (valid for every $n \ge 1$ via exact balanced blow-up invariance and pipage rounding).

| Bound on $\beta(G)/n^2$ | Reference | Status |
| :--- | :--- | :--- |
| $1/30 \approx 0.03333$ | Erdős–Faudree–Rousseau–Schelp (1994) | Unconditional |
| $1/36 \approx 0.02778$ | Krivelevich (1995) | Unconditional |
| $27/1024 \approx 0.02637$ | Razborov (2022) | Unconditional |
| $251/10000 = 0.02510$ | Eriksson (2026a) | Unconditional (Lean 4 + zero-float) |
| **$1/40 = 0.02500$** | **This work (2026b)** | **Unconditional (Lean 4 + zero-float)** |
| $0.02435$ | Garman (2026, conditional preprint) | Conditional on BCL (2021) |
| $1/50 = 0.02000$ | Conjectured optimum ($C_5$ blow-up) | Lower bound |

## Four Original Ingredients

1. **9-Line Self-Bootstrapping Independence & Degree Cap (`Erdos128OneFortieth/SelfBootstrap.lean`):**
   Any triangle-free graphon achieving $\beta^* \ge T$ satisfies $\alpha(W), \Delta(W) \le D_{\mathrm{boot}}(T) = \frac{1-16T}{2(1-8T)}$. At $T = 1/40$, this gives the exact cap $\alpha, \Delta \le 3/8$ and restricts counterexamples to edge densities $\rho \in [1/5, 3/8]$.
2. **6-Line Exact Quadratic Self-Bootstrapping $q$-Bound (`Erdos128OneFortieth/SelfBootstrap.lean`):**
   For any bipartition $(X, Y)$ with $x = \mu(X) \in [3/8, 1/2]$ (even when $X$ has internal edges $q = e(X) > 0$), $Y_{\mathrm{hi}}(X) = \{u \in Y : d_X(u) > x/2\}$ remains independent by triangle-freeness, yielding the single degree-2 inequality $q + \frac{x(1/2-x)}{2} - 4Tx(1-x) \ge 0$ without $x$-slicing.
3. **Sharp-on-$C_5$ Neighborhood-in-$Y$ Completions (`Erdos128OneFortieth/SharpYCompletions.lean`):**
   Completing $N(v)\cap Y$, $N(v)$, or $X$ inside $Y \setminus N(v)$ (`SH-Y1`, `SH-Y2`, `SH-Y3`) achieves zero slack on the $C_5$ blow-up ($1/50 = 0.020000$).
4. **$\rho$-Coupled Two-Stage Flag-Algebra Architecture (7 Exact Rational Certificates, 751 KB gzipped):**
   - **Stage 1 ($N=8$, uncolored, 410 triangle-free graphs, 48 SOS blocks, 96 exact rational-16 $H$-rooted local cuts, exact $\rho$-isolation):** proves tighter-than-worst-case Max-Cut ceilings $D_2(G) \le U_b$ specifically under $\beta(G) \ge 1/40$ on 3 rational bins covering $[1/5, 3/8]$:
     - Bin 1 $[1/5, 3/10]$: $U_1 = 89/2000 = 0.0445$
     - Bin 2 $[3/10, 8/25]$: $U_2 = 219/5000 = 0.0438$
     - Bin 3 $[8/25, 3/8]$: $U_3 = 43/1000 = 0.0430$
   - **Stage 2 ($N=6$, 2-colored Max-Cut, 1,031 graphs, 63 SOS blocks, constructive $Q = \sum_k w_k v_k v_k^\top$ PSD factors):**
     - `s2_case1_global`: refutes $x \in [0, 3/8]$ globally on $\rho \in [1/5, 3/8]$ with zero Stage-1 input.
     - `s2_case2_bin1..3`: refute $x \in [3/8, 1/2]$ in each bin using $D_2 \le U_b$.

## Independent Zero-Float Verification (Python 3 Stdlib Only)

Verification requires **only Python 3** (zero third-party packages, zero floating-point literals or calls, self-enforced via AST audit):

```bash
python -O verify/verify_all.py
```

### Verified Certificate Manifest

| Certificate | Regime | Exact Strict Worst-Case Slack | Size (gz) | SHA-256 |
| :--- | :--- | ---: | ---: | :--- |
| `certs/s1_bin1.json.gz` | Stage 1, $\rho \in [1/5, 3/10]$, $U_1 = 89/2000$ | $-2.800321 \times 10^{-4} < 0$ | 132,753 B | `fb3f6ab40ccf06f5697abf73f72c7a94f39200b4a1a30c90854de900fe7695e1` |
| `certs/s1_bin2.json.gz` | Stage 1, $\rho \in [3/10, 8/25]$, $U_2 = 219/5000$ | $-3.178375 \times 10^{-4} < 0$ | 134,074 B | `c5a0ab8818b8babddc45106c4b9b2fe6f896e68db682545ce3a8a2f3a2db2d33` |
| `certs/s1_bin3.json.gz` | Stage 1, $\rho \in [8/25, 3/8]$, $U_3 = 43/1000$ | $-3.276593 \times 10^{-4} < 0$ | 129,973 B | `0bf790df816894f0440a5a865c275d8d8c2286c1a9c7d396f433cbd6e910648a` |
| `certs/s2_case1_global.json.gz` | Stage 2, $x \in [0, 3/8]$, $\rho \in [1/5, 3/8]$ | $-2.06876 \times 10^{-7} < 0$ | 100,353 B | `0b5a39adeaa6dbb2bcd66a3ed8a01960d7192c372e4a1cbf0e01ceac1307f9b2` |
| `certs/s2_case2_bin1.json.gz` | Stage 2, $x \in [3/8, 1/2]$, Bin 1 | $-1.34237 \times 10^{-7} < 0$ | 81,577 B | `cbe40dd505d99ae18d13af64c9106888ae3c28e0540206ee9cb7f5da10f9c5cd` |
| `certs/s2_case2_bin2.json.gz` | Stage 2, $x \in [3/8, 1/2]$, Bin 2 | $-3.74594 \times 10^{-7} < 0$ | 92,590 B | `27431a21dbf929b3c129311e27e146d0464b96fa86a2c4874f689a2b3a156b05` |
| `certs/s2_case2_bin3.json.gz` | Stage 2, $x \in [3/8, 1/2]$, Bin 3 | $-9.14116 \times 10^{-7} < 0$ | 98,088 B | `a8f16bb93f285c4f2b4972b2710fd82bbc069699c673cd6cb51e2b0df6c6d163` |

## Lean 4.31.0 Formalization & Axiom Audit

All analytical engines — uniform half base case, exact balanced blow-up invariance, exact pipage rounding for every $n \ge 1$ (even and odd), self-bootstrapping cap $D_{\mathrm{boot}}(1/40) = 3/8$, quadratic $q$-bound, sharp-on-$C_5$ `SH-Y1`/`SH-Y2`/`SH-Y3`, local-cut spin identity, $\rho$-interval isolation, and two-stage master contradiction assembly — are formalized in Lean 4 (`v4.31.0`) with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## License & Disclosure

- Code & certificates: MIT License (`LICENSE`).
- Research assistance disclosure: Developed by Lluis Eriksson with computational, formalization, and drafting assistance from Google Antigravity; all mathematical proofs, Lean 4 modules, and exact zero-float certificates are independently machine-verified.
