# Low-Degree Sensitivity Ceilings from Integral Walsh Energy

For a nonconstant Boolean function $f : \{0,1\}^n \to \{0,1\}$ of real multilinear degree at most $d$, write $w_S = 2^d \hat f(S)$ in the uniform Walsh basis with characters $(-1)^{|x \cap S|}$. Each $w_S$ is an integer because multilinear monomials of degree $i \le d$ carry integer coefficients and expand in the Walsh basis with denominators dividing $2^i$. Parseval's identity and $f^2 = f$ give

$$\sum_{S \ne \emptyset} w_S^2 = w_\emptyset (2^d - w_\emptyset) \le 2^{2d-2}.$$

Let $W_j = \sum_{|S|=j} w_S$. Because $|w| \le w^2$ for every integer $w$,

$$\sum_{j=1}^d |W_j| \le \sum_{S \ne \emptyset} |w_S| \le \sum_{S \ne \emptyset} w_S^2 \le 2^{2d-2}.$$

If $s(f) \ge n$, restrict to $n$ sensitive coordinates at a maximizing input and complement inputs and output as needed so $f(0^n) = 0$ and $f(e_i) = 1$. Let $p_k$ be the average of $f$ on Hamming layer $k$. Then $p_0 = 0$, $p_1 = 1$, $0 \le p_k \le 1$, and

$$2^d p_k = \sum_{j=0}^d K(n,k,j) W_j, \qquad K(n,k,j) = \frac{1}{\binom{n}{k}} \sum_{i=0}^{\min(j,k)} (-1)^i \binom{j}{i} \binom{n-j}{k-i}.$$

For integer layer weights $c_k$ on $k \ge 1$ and $M = \max_{1 \le j \le d} \left|\sum_{k \ge 1} c_k (K(n,k,j) - 1)\right|$, the integer Walsh budget implies

$$2^d \left(c_1 + \sum_{k \ge 2} \min(0, c_k)\right) \le 2^{2d-2} M.$$

Any strict violation rules out $s(f) \ge n$, and therefore rules out $\operatorname{bs}(f) \ge n$ as well (identify each block of a disjoint sensitive packing with a single variable without raising degree).

`certificates/capacity_verify.py` verifies the inequality in exact rational arithmetic, and pure-kernel Lean 4.37.1 (`lean/TrackQProofs/WalshCore.lean`, `WalshEndToEnd.lean`, and `Capacity.lean`, zero Mathlib, zero `sorry`, zero `native_decide`) formalizes the theorem end-to-end from Boolean functions, multilinear degree over any characteristic-$0$ commutative ring (including $\mathbb{R}$ and $\mathbb{Q}$), Walsh coefficients, Parseval, Krawtchouk polynomials, and block-sensitivity reduction, covering all seven bounds (plus the $\mathrm{NAE}_3 \circ \mathrm{NAE}_3$ witness for $B_4 = 9$):

| Degree $d$ | Excluded $n$ | Upper bound on $s(f), \operatorname{bs}(f)$ | Ratio $(\text{LHS}/\text{RHS})$ |
|---:|---:|---:|---:|
| 4 | 10 | 9 | $65/64$ |
| 5 | 15 | 14 | $63069825/54603104$ |
| 6 | 21 | 20 | $435091013/361771264$ |
| 7 | 27 | 26 | $9175275/8640256$ |
| 8 | 35 | 34 | $419164716663/376591154944$ |
| 9 | 43 | 42 | $9556621/9173888$ |
| 10 | 53 | 52 | $208494667927/183671071552$ |

Relative to the Lean 4 bounds of Wei (2026, `PALOMAR-2026-11-26-000003 v1`) recorded on entry 37a of `teorth/optimizationproblems` ($B_5 \le 14$, $B_6 \le 20$, $B_7 \le 28$, $B_8 \le 36$, $B_9 \le 46$), these certificates give a one-line proof of $B_4 = 9$, strictly improve $B_7$ ($26 < 28$), $B_8$ ($34 < 36$), and $B_9$ ($42 < 46$), and establish $B_{10} \le 52$. Note that separate December 2026 claims on entry 37a report $B_5 = 13$ (unrefereed) and $B_6 \le 19$ (including Lean proofs by Keene).
