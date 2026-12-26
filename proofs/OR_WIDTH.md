# The OR Restriction Width Cannot Replace Degree

For $n \ge 2$, let $f : \{0,1\}^n \to \{0,1\}$ satisfy $f(x) = 1$ iff $|x| \notin \{0, 2\}$. Then $f$ is full-sensitive at $0^n$, its largest $\mathrm{OR}$-restriction (holding all outside coordinates at $0$) has width $1$ because every pair evaluates to $0$, and its degree is $n$ (top multilinear coefficient $(-1)^{n+1}(1 + \binom{n}{2})$). Yet $\operatorname{Adv}^\pm(f) \le 5\sqrt{n}$.

Define a two-component filtered Gram dual indexed by $r \in \{0, 2\}$:
- At a zero input of Hamming weight $r$, populate only component $r$, placing $n^{-1/4}$ on $0$-bits and $n^{1/4}$ on $1$-bits (cost at most $(r+1)\sqrt{n} \le 3\sqrt{n}$).
- At a positive input of Hamming weight $s$, populate each component $r \in \{0, 2\}$ with $n^{1/4}/(s-r)$ on $1$-bits and $-n^{-1/4}/(s-r)$ on $0$-bits.

Between a zero input of weight $r$ and a positive input of weight $s$, every $0 \to 1$ flip contributes $1/(s-r)$ and every $1 \to 0$ flip contributes $-1/(s-r)$, summing to $1$. The cost at weight $s$ is at most

$$(s+1)\sqrt{n}\left(\frac{1}{s^2} + \frac{1}{(s-2)^2}\right) \le 5\sqrt{n},$$

taking value $4\sqrt{n}$ at $s = 1$, $(40/9)\sqrt{n}$ at $s = 3$, and decreasing for $s \ge 3$. This rules out support arguments that replace $\deg(f)$ by the largest $\mathrm{OR}$-restriction width.
