# Isolated Minimal Zeros

Let $f : \{0,1\}^n \to \{0,1\}$ satisfy $f(0^n) = 0$ and $f(e_i) = 1$ for all $i \in [n]$. Suppose $T \subseteq [n]$ is an inclusion-minimal nonempty zero ($|T| \ge 2$) such that:
1. $f(T \cup \{j\}) = 1$ for every $j \notin T$.
2. For every $i \in T$, $[n] \setminus \{i\}$ is contained in some nonzero monomial support of $f$.

Then $\operatorname{Adv}^+_w(f) \ge L_f(w)$ for every positive cost vector $w \in \mathbb{R}_{>0}^n$, with no compositional hypothesis.

Construct a nonnegative two-row adversary matrix indexed by $\{0^n, T\}$. On columns inside $T$, place the two-row weighted $\mathrm{NAE}_T$ matrix from `WEIGHTED.md` (for $|T|=2$, place the two-row $\mathrm{XOR}$ matrix with rows $(w_1, w_2)$ and $(w_2, w_1)$). For every outside coordinate $j \notin T$, append positive columns $\{j\}$ and $T \cup \{j\}$, each carrying a single entry $w_j$ in its adjacent row. Queries inside $T$ see only the original block; each outside query $j$ sees two entries $w_j$ in disjoint rows and columns. The row Gram adds $(\sum_{j \notin T} w_j^2) I$, so

$$\operatorname{Adv}^+_w(f) \ge \sqrt{L_{\mathrm{relax}}(w_T)^2 + \|w_{\mathrm{out}}\|_2^2},$$

where $L_{\mathrm{relax}}$ optimizes over $\{x_T \ge 0 : \sum_{i \in T \setminus \{k\}} x_i \le 1\ \forall k \in T\}$. Notice the algebraic estimate of `WEIGHTED.md` applies to these relaxed constraints for every $|T| \ge 3$ regardless of parity, and $|T| = 2$ gives $w_1 + w_2$. For any $x \in P_f$, set $z = \sum_{j \notin T} x_j \in [0, 1]$. The support hypothesis gives $\sum_{i \in T \setminus \{k\}} x_i \le 1 - z$ for every $k \in T$, so Cauchy–Schwarz gives

$$w \cdot \sqrt{x} \le \sqrt{1 - z}\, L_{\mathrm{relax}}(w_T) + \sqrt{z}\, \|w_{\mathrm{out}}\|_2 \le \sqrt{L_{\mathrm{relax}}(w_T)^2 + \|w_{\mathrm{out}}\|_2^2} \le \operatorname{Adv}^+_w(f).$$
