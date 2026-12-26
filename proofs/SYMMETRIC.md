# Weighted Target for All Symmetric Full-Sensitivity Boolean Functions

For every total symmetric Boolean function $f : \{0,1\}^n \to \{0,1\}$ with $f(0^n)=0$ and $f(e_i)=1$ for all $i \in [n]$, every positive cost vector $w \in \mathbb{R}_{>0}^n$ satisfies

$$\operatorname{Adv}^+_w(f) \ge L_f(w) := \max_{x \in P_f} \sum_{i=1}^n w_i \sqrt{x_i}.$$

In particular, the same lower bound holds for the signed general adversary $\operatorname{Adv}^\pm_w(f)$. No numerical optimization enters this proof.

## Degree and Packing

Write $p(k)$ for the common value of $f$ on Hamming layer $k$. It is a univariate polynomial of degree $d = \deg(f)$, and every $d$-subset is a nonzero monomial support. Hence $P_f$ requires the sum of any $d$ coordinates of $x$ to be at most $1$. Write $W = \sum_i w_i$ and $Q = \sum_i w_i^2$. If $d = n$, the star witness at $0^n$ suffices by Cauchy–Schwarz.

For $d \ge 3$, I claim $2d \ge n + 2$. Indeed $R(t) = (2p(t)-1)^2 - 1$ has degree $2d$ and the $n+1$ distinct roots $0, 1, \dots, n$. Equality $2d = n+1$ would force $R(t) = c \prod_{i=0}^n (t - i)$ with $c > 0$. By Rolle's theorem, $R'$ then has $2d-1$ distinct real roots, one in each open gap $(i, i+1)$. Because $R' = 4(2p-1)p'$ and $p'$ has degree at most $d-1$, the factor $2p-1$ must carry $d$ distinct real roots, all located where $R = -1$. Every local minimum of $R$ in the $d$ negative intervals must therefore equal $-1$. However, for $0 < t < 1$ and $n \ge 5$,

$$\frac{R(t+2)}{R(t)} = \frac{(t+1)(t+2)}{(n-t-1)(n-t)} < 1,$$

so the first and second negative intervals ($t \in (0, 1)$ and $t + 2 \in (2, 3)$) cannot share the same minimum value. Full-sensitivity degree-two functions satisfy $n \le 3$ and are already closed by the star and $\mathrm{NAE}_3$.

Sort $w$ in decreasing order. For $d < n$, choose $\tau > 0$ uniquely so that $\sum_i \min(w_i, \tau) = d\tau$ (the left-hand side divided by $\tau$ decreases continuously from $n$ to $0$). Let $H = \{i : w_i > \tau\}$ be the heavy block of size $h < d$, and let $T = [n] \setminus H$ be the tail of size $m = n - h$. Set $p_0 = d - h \ge 1$ and $q = n - d$, so $m = p_0 + q$, $\sum_{i \in T} w_i = p_0 \tau$, and $q \le p_0 + h - 2$ for $d \ge 3$.

For any $x \in P_f$, reorder $x$ to match the decreasing order of $w$. Then $\sum_{i \in T} w_i x_i$ is bounded by $\tau$ times the sum of the $p_0$ largest tail entries, hence by $\tau(1 - \sum_{i \in H} x_i)$. Two applications of Cauchy–Schwarz give

$$L_f(w)^2 \le Q_H + p_0 \tau^2, \qquad Q_H := \sum_{i \in H} w_i^2. \tag{1}$$

## Incidence Estimates

On $m'$ coordinates with positive weights $a_i$, let $U_j$ be the incidence matrix from $(j-1)$-sets to $j$-sets with entry $a_i$ for adding coordinate $i$. Every query mask is a partial permutation scaled by $a_i$, so $U_j$ is feasible whenever Hamming layers $j-1$ and $j$ carry opposite values of $f$. Complementing inputs gives $\|U_j\| = \|U_{m'-j+1}\|$. Testing uniform unit vectors yields

$$\|U_j\|^2 \ge \frac{j(m'-j+1)(\sum_i a_i)^2}{m'^2}. \tag{2}$$

For $j \ge 2$, let $e_\ell$ be the $\ell$-th elementary symmetric polynomial of $\{a_i^{-2}\}$. The vector $v(B) = \prod_{i \in B} a_i^{-1}$ on $(j-1)$-sets has squared norm $e_{j-1}$. Expanding $\|U_j v\|^2$ gives diagonal terms $(\sum_i a_i^2) e_{j-1} - (m'-j+2)e_{j-2}$ and cross terms $(m'-j+2)(m'-j+1)e_{j-2}$ (each removed pair leaves the same $(j-2)$-set). Thus

$$\|U_j\|^2 \ge \sum_i a_i^2 + (m'-j)(m'-j+2)\frac{e_{j-2}}{e_{j-1}} \ge \sum_i a_i^2 + (m'-j)(j-1)(\min_i a_i)^2. \tag{3}$$

For a partition into blocks $H, T$ and integers $s, r \ge 0$ with $s + r = j - 1$, testing a tensor product of right singular vectors on subsets taking $s$ elements from $H$ and $r$ from $T$ yields orthogonal outputs according to the block of the added bit, so

$$\|U_j\|^2 \ge \|U^H_{s+1}\|^2 + \|U^T_{r+1}\|^2, \tag{4}$$

with a full block contributing $0$ and an empty block contributing the star norm.

## First Nonempty Zero Layer $k$

If no nonempty zero layer exists, $f = \mathrm{OR}_n$ and $d = n$. If $k = n$, $f = \mathrm{NAE}_n$, handled for all weights separately (see `WEIGHTED.md`).

- **$k = 2$:** Take rows $\{0^n\} \cup \binom{[n]}{2}$ and columns $\binom{[n]}{1}$. The column Gram matrix is $QI + 2ww^\top - 2\operatorname{diag}(w_i^2)$. With $r = \sum_i x_i \le n/d \le 2$, testing $v_i = \sqrt{x_i/r}$ gives Rayleigh quotient minus $(w \cdot \sqrt{x})^2$ equal to $\sum_i w_i^2(1-x_i) + 2(2/r - 1)\sum_{i<j} w_i w_j \sqrt{x_i x_j} \ge 0$.
- **$k = n - 1$:** Here $d \ge n - 1$ (otherwise $p$ matches the degree-$(k-1)$ interpolant of $\mathrm{OR}$ on layers $0,\dots,k-1$, forcing $p(k) = 1 - (-1)^{k-1}$, hence $k$ odd and $p(k+1) = 1 - k$, impossible). Only $d = n - 1 \ge 3$ remains. The matrix $U_{n-1}$ shares the norm of $U_2$, with column Gram matrix $QI + ww^\top - 2\operatorname{diag}(w_i^2)$. Setting $D = p_0\tau^2 - Q_T \ge 0$, it suffices to show $\sum_i w_i^2/(D + 2w_i^2) \ge 1$. Since $m = p_0 + 1$ and $Q_T \ge p_0^2\tau^2/m$, I have $D \le \tau^2$. Each heavy term is at least $1/3$, and Cauchy–Schwarz bounds the tail contribution below by $p_0^2\tau^2/(mD + 2Q_T) \ge p_0/3$. The total is at least $d/3 \ge 1$.
- **$3 \le k \le n - 2$:** Take $U_j$ with $j = \min(k, n-k+1)$, so $3 \le j \le (n+1)/2$. Checking finite differences eliminates low degrees for $n \in \{5,6,7\}$: $n=5$ forces $d=5$ (fifth difference $p(5)-5p(4)-5 \ne 0$); $n=6$ forces $d \ge 5$ (fifth differences $p(5)-5p(4)-5$ for $k=3$, $p(5)+5$ for $k=4$); $n=7$ forces $d \ge 6$ (sixth differences $p(6)-6p(5)+15p(4)+9$, $p(6)-6p(5)-11$, $p(6)+4$ for $k=3,4,5$).
  - **Subcase $h \le 2$:** Set $s = 0, r = j - 1$ in (4). The heavy block yields $Q_H$, and (2) gives tail contribution at least $j(m-j+1)p_0^2\tau^2/m^2$. For $n \ge 8$, $3 \le j \le m - 2$, $m \ge 6$, and $p_0 \ge m/2$, so $j(m-j+1)p_0 \ge 3(m-2)p_0 \ge m^2$. For $n \in \{6,7\}$, $d \ge n-1$ gives $2 \le j \le m-1$, $m \ge 4$, and $p_0 \ge m-1$, so $j(m-j+1)p_0 \ge 2(m-1)p_0 \ge m^2$. This establishes (1).
  - **Subcase $h \ge 3$ and $h - 2 \ge p_0$:** Pick $1 \le s \le h - 2$ and $0 \le r \le m$ with $s + r = j - 1$ (possible since $1 \le j - 1 \le n - 2$). By (3), the heavy block alone gives $Q_H + (h-2)\tau^2 \ge Q_H + p_0\tau^2$.
  - **Subcase $h \ge 3$ and $h - 2 < p_0$:** Then $p_0 \ge 2$ and $m \ge 3$, and $2 \le j - 1 \le n - 4$, so choose $1 \le s \le h - 2$ and $1 \le r \le m - 2$ with $s + r = j - 1$. Inequalities (2)–(4) yield $\|U_j\|^2 \ge Q_H + [h - 2 + 2(m-1)p_0^2/m^2]\tau^2$. The bracket minus $p_0$ equals
    $$h - 2 + \frac{(p_0 - q)p_0}{m} - \frac{2p_0^2}{m^2}.$$
    If $q < p_0$, then $h - 2 \ge 1$ and $p_0 - q \ge 1$ give at least $1 + p_0/m - 2p_0^2/m^2 = (1 - p_0/m)(1 + 2p_0/m) \ge 0$.
    If $q \ge p_0$, write $h - 2 = (h - 2)(p_0 + q)/m$ and apply $h - 2 \ge q - p_0$ to obtain at least $(h - 2)q/m - 2p_0^2/m^2 = [(h-2)q(p_0+q) - 2p_0^2]/m^2 \ge 0$ (since $h-2 \ge 1$ and $q \ge p_0$ imply $(h-2)q(p_0+q) \ge 2p_0^2$).

Every matrix used above is entrywise nonnegative. Disjoint-block composition extends the inequality to arbitrary heterogeneous read-once trees built from symmetric full-sensitivity gates (with sensitivity at $0^n$, or equivalently at $1^n$ after complementing inputs).
