# Weighted Equivalence and Minimax Monomial-Coverage Dual

Let $f : \{0,1\}^n \to \{0,1\}$ be a total Boolean function with $f(0^n) = 0$ and $f(e_i) = 1$ for every $i \in [n]$. Write $c_S$ for its multilinear coefficients and define

$$P_f = \left\{x \in \mathbb{R}_{\ge 0}^n : \sum_{i \in S} x_i \le 1 \text{ whenever } c_S \ne 0\right\}, \qquad L_f(w) = \max_{x \in P_f} \sum_{i=1}^n w_i \sqrt{x_i}.$$

For $w \in \mathbb{R}_{>0}^n$, let $\operatorname{Adv}^\pm_w(f)$ denote the weighted general adversary bound whose $i$-th filtered matrix has operator norm at most $w_i$ (similarly $\operatorname{Adv}^+_w(f)$ for entrywise nonnegative witnesses).

## Equivalence Theorem

The following universal statements are equivalent:
1. For every full-sensitivity Boolean function $F$, $\operatorname{Adv}^\pm(F) \ge |F|/\sqrt{\deg(F)}$ (where $|F|$ is the arity).
2. For every full-sensitivity Boolean function $f$ and every $w \in \mathbb{R}_{>0}^n$, $\operatorname{Adv}^\pm_w(f) \ge L_f(w)$.

The direction (2) $\Rightarrow$ (1) sets $w = \mathbf{1}$ and $x_i = 1/\deg(F)$. For (1) $\Rightarrow$ (2), fix $x \in P_f$ (by continuity and convex mixing with an interior point, assume $x_i > 0$). Choose $R > 0$ with $R w_i / \sqrt{x_i} \ge 1$ for all $i$. For odd $N \ge 3$, choose integers $t_i \ge 0$ with

$$\left(\frac{N}{N-1}\right)^{t_i} \le \frac{R w_i}{\sqrt{x_i}} < \left(\frac{N}{N-1}\right)^{t_i+1}.$$

For large integer $L$, compose coordinate $i$ of $f$ with the disjoint gadget $G_i = (\mathrm{NAE}_N)^{\circ t_i} \circ \mathrm{OR}_{m_i}$ where $m_i = \lfloor L x_i / (N-1)^{t_i} \rfloor$. Each gadget has degree $D_i = (N-1)^{t_i} m_i \le L x_i$, full sensitivity $S_i = N^{t_i} m_i$, and adversary $a_i = S_i/\sqrt{D_i} = (N/(N-1))^{t_i}\sqrt{D_i}$. The composed function $F$ is fully sensitive at $0^n$ with arity $\sum_i S_i$ and exact degree $\max_{c_S \ne 0} \sum_{i \in S} D_i \le L$ (disjoint blocks prevent cancellation of top-degree terms). Tensoring a filtered dual for $f$ with the exact inner duals yields $\operatorname{Adv}^\pm(F) \le \operatorname{Adv}^\pm_a(f)$. Applying (1), dividing by $R\sqrt{L}$, sending $L \to \infty$, and then sending odd $N \to \infty$ yields $\operatorname{Adv}^\pm_w(f) \ge \sum_i w_i \sqrt{x_i}$ by continuity and positive homogeneity.

## Odd $\mathrm{NAE}_N$ Gates Under Arbitrary Weights

For any odd $N \ge 3$, the monomial constraints of $\mathrm{NAE}_N$ are precisely the sums over all $(N-1)$-subsets. Let $Q = \sum_i w_i^2$, $c = \min_i w_i$, and set

$$B = \min\!\left(c, \sqrt{\frac{Q}{N(N-1)}}\right), \quad t = \frac{B}{\sqrt{Q - N B^2}}, \quad u_i = \sqrt{(1+t^2)(w_i^2 - B^2)}, \quad v_i = t \sqrt{w_i^2 - B^2}.$$

The two-row nonnegative matrix with rows indexed by $0^N$ and $1^N$ (assigning $u_i$ to nearest singletons and $v_i$ to their complements, swapped between rows) satisfies $\sum_i v_i^2 = B^2$, so every query mask has norm exactly $w_i$. Its operator norm is at least $\|u + v\|_2 = \sqrt{Q - (N-1)B^2} + B$. If $B < c$, this equals $\sqrt{NQ/(N-1)} \ge L_{\mathrm{NAE}_N}(w)$ by Cauchy–Schwarz. If $B = c$, $L_{\mathrm{NAE}_N}(w) \le \sqrt{Q - c^2} + c/\sqrt{N-1}$, and $Q \ge N(N-1)c^2$ yields $\sqrt{Q - c^2} - \sqrt{Q - (N-1)c^2} \le \frac{(N-2)c}{2(N-1)} \le c(1 - 1/\sqrt{N-1})$. Even $N$ has full degree $N$ and is closed by the star witness at $0^N$. Thus every heterogeneous read-once tree over $\mathrm{NAE}$, $\mathrm{OR}$, and $\mathrm{PAR}$ gates satisfies $\operatorname{Adv}^+_w(f) \ge L_f(w)$.

## Minimax Monomial-Coverage Dual and Anchor Refutation

For every full-sensitivity $f$ and $w \in \mathbb{R}_{>0}^n$,

$$L_f(w)^2 = \min_{\mu \in \Delta(\mathcal{M}(f))} \sum_{i=1}^n \frac{w_i^2}{\Pr_{S \sim \mu}[i \in S]},$$

where $\mathcal{M}(f)$ is the set of nonzero monomial supports of $f$. Cauchy–Schwarz proves $(\le)$ directly; KKT optimality at the strictly positive, unique maximizer $x^* \in P_f$ yields $\mu_S = 2\lambda_S / L_f(w)$ achieving equality.

`certificates/anchor_verify.py` (and `lean/TrackQProofs/Anchor.lean`) refutes the shortcut $p_i = w_i / (t c_i(0))$ on arbitrary feasible duals: on $A_5$ with costs $(2.405, 3.286, 1.317, 2.305, 0.749)$, the candidate sum $\sum_i p_i/3$ exceeds $1.02$, violating feasibility at the uniform point $x_i = 1/3$, whereas $L_{A_5}(w) < 6.03$ and $\operatorname{Adv}^{\pm}_w(A_5) \in (6.12, 6.13)$.
