# Certificate Discovery Methodology (Untrusted Oracle)

The exact rational certificates in [`../certs/`](../certs/) were discovered using an untrusted floating-point interior-point SDP solver (Clarabel via CVXPY) and then rounded into constructive exact-integer certificates verified **without any trust in the solver** by [`../verify/verify_all.py`](../verify/verify_all.py).

## Stage 1 ($N = 8$, Uncolored Triangle-Free Graphs, 410 Graphs)

- **Flag-algebra basis:** 48 symmetry-reduced PSD blocks (unlabeled flags of order $N=8$ over all types of orders $0, 2, 4, 6$) lifted back into original flag coordinates $Q_b = \frac{1}{D^2} V_b^\top V_b \succeq 0$ ($D = 10^5$, $V_b \in \mathbb{Z}^{r_b \times m_b}$), plus 8 rooted PSD blocks.
- **Exact sparse-half & $\rho$-isolation linear constraints:** All local completion inequalities (`N(v)`, `A1`, `A2`, `E2` at exact rationals $\lambda \in \{1/50, 3/50, 7/50, 3/10, 7/10\}$), degree cap $d(v) \le 3/8$, and exact $\rho$-interval isolation $(\rho - \rho_{\mathrm{lo}})F_6 \ge 0$, $(\rho_{\mathrm{hi}} - \rho)F_6 \ge 0$, $(\rho_{\mathrm{lo}}+\rho_{\mathrm{hi}})\rho - \rho^2 - \rho_{\mathrm{lo}}\rho_{\mathrm{hi}} \ge 0$.
- **Exact rational-16 $H$-rooted local cuts:** Iterative cutting-plane separation discovers 96 $H$-rooted probabilistic Max-Cut inequalities for $k \in \{3, 4, 5, 6\}$ whose probability vectors $p \in [0, 1]^k$ are snapped to exact multiples of $1/16$ *before* the final SDP solve and stored explicitly as integers $m_a \in \{0, \dots, 16\}$ inside each certificate.

## Stage 2 ($N = 6$, 2-Colored Max-Cut Triangle-Free Graphs, 1,031 Graphs)

- **Flag-algebra basis:** 63 PSD blocks over all 2-colored triangle-free types up to order $N=6$, factored constructively as $Q_b = \sum_k w_{b,k} v_{b,k} v_{b,k}^\top$ with exact positive rational weights $w_{b,k} \in \mathbb{Q}_{>0}$ and integer vectors $v_{b,k} \in \mathbb{Z}^{m_b}$.
- **Linear inequalities:** Exact self-bootstrapping quadratic $q$-bound $q + \frac{x(1/2-x)}{2} - 4Tx(1-x) \ge 0$, sharp-on-$C_5$ degree-5 completions `SH-Y1`, `SH-Y2`, `SH-Y3`, local Max-Cut optimality (`MC1`/`MC2`), and the Stage-1 proved ceiling $q + j \le U_b$ (only for `s2_case2_bin1..3`; `s2_case1_global` uses zero Stage-1 input).

All mathematical claims depend **solely** on the pure-stdlib zero-float verifiers in [`../verify/`](../verify/) and the Lean 4 formalization in [`../Erdos128OneFortieth/`](../Erdos128OneFortieth/).
