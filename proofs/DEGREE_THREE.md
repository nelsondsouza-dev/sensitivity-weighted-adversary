# Exhaustive Classification of Full-Sensitivity Degree at Most Three

Every total Boolean function $f : \{0,1\}^n \to \{0,1\}$ with $f(0^n) = 0$, $s(f, 0^n) = n$, and $\deg(f) = d \le 3$ satisfies $\operatorname{Adv}^\pm(f) \ge n/\sqrt{d}$.

- $d = 1$: $n = 1$, attained by $x_1$.
- $d = 2$: Every pair has multilinear coefficient $-1$ or $-2$. Nonnegativity on every triple forces all pair coefficients to equal $-1$, forcing every triple to evaluate to $0$ and ruling out $n \ge 4$ (a quadruple would evaluate to $-2$). The unique $n=3$ case is $\mathrm{NAE}_3$, with $\operatorname{Adv}^\pm(\mathrm{NAE}_3) = 3/\sqrt{2}$.
- $d = 3$: Averaging on Hamming layer $k$ yields $p(k) = k - a\binom{k}{2} + b\binom{k}{3}$ with $a \ge 1$. For $n \ge 4$, $p(4) \ge 0$ gives $b \ge 3a/2 - 1$. For $n \ge 7$, $p(7) \ge \frac{63}{2}a - 28 \ge 7/2$, impossible. At $n = 6$, $p(6) \le 1$ forces $15a - 14 \le 1$, so $a = 1, b = 1/2$ (all pairs positive, exactly $10$ triples positive).

For $n \in \{4, 5, 6\}$, `certificates/degree_verify.py` reconstructs every Boolean truth table from layers $1$–$3$ independently and checks exact integer signed adversary witnesses on all $27$ permutation orbits (`certificates/degree_witnesses.json`) via the integer triangular-factor Gershgorin method:

| $n$ | Labeled functions | Permutation orbits | Lowest certified lower endpoint | Threshold $n/\sqrt{3}$ |
|---:|---:|---:|---:|---:|
| 4 | 165 | 16 | 2.31700561 | 2.30940108 |
| 5 | 427 | 10 | 2.89560638 | 2.88675135 |
| 6 | 12 | 1 | 3.48756285 | 3.46410162 |
