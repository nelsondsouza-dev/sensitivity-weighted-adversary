# Explicit Signed Witnesses for the Cyclic Arc Family $A_{2d-1}$

For $d \ge 2$ and $n = 2d - 1$, define $A_{2d-1} : \{0,1\}^n \to \{0,1\}$ to equal $1$ on nonempty sets contained in a cyclic interval of $d$ consecutive positions, and $0$ otherwise. Letting $C_0, \dots, C_{n-1}$ be the $n$ cyclic $d$-arcs, inclusion–exclusion gives the exact multilinear identity

$$A_{2d-1}(x) = \sum_{r=0}^{n-1} \prod_{i \notin C_r} (1 - x_i) - \sum_{r=0}^{n-1} \prod_{i \notin C_r \cap C_{r+1}} (1 - x_i),$$

establishing $\deg(A_{2d-1}) = d$ with exactly $2d - 1$ top-degree terms for every $d \ge 2$.

For $d = 3, \dots, 8$, `certificates/verify.py` verifies exact integer matrices $B$ supported on rows $\{0^n\} \cup \{\text{invalid } 3\text{-sets}\}$ and columns $\{\text{valid } 1\text{-}, 2\text{-}, 3\text{-sets}\}$, grouped by dihedral orbits with scale $Q = 10^9$. Setting $H = Q + 5000$ and $\text{limit} = Q + 10000$, integer triangular factorization of $H^2 I - F F^\top$ on the two bit-$0$ blocks $F$ gives symmetric residuals $E = H^2 I - F F^\top - L L^\top$ whose maximum absolute row sum certifies $\|F\|_2^2 \le H^2 + \max_i \sum_j |E_{ij}| \le \text{limit}^2$. An integer trial vector $v$ certifies $d \|Bv\|_2^2 > n^2 \cdot \text{limit}^2 \|v\|_2^2$, proving $\operatorname{Adv}^\pm(A_{2d-1}) > (2d-1)/\sqrt{d}$ strictly:

| $d$ | $n$ | Rows | Cols | Certified lower endpoint | Threshold $n/\sqrt{d}$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 6 | 20 | 2.91276654 | 2.88675135 |
| 4 | 7 | 15 | 49 | 3.51704288 | 3.50000000 |
| 5 | 9 | 31 | 99 | 4.03483446 | 4.02492236 |
| 6 | 11 | 56 | 176 | 4.49204583 | 4.49073120 |
| 7 | 13 | 92 | 286 | 4.92542771 | 4.91353815 |
| 8 | 15 | 141 | 435 | 5.31155871 | 5.30330086 |
