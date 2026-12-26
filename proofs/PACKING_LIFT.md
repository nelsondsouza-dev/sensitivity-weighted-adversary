# Reduction to Full Sensitivity by a Single OR Lift

Let $f : \{0,1\}^n \to \{0,1\}$ be nonconstant, normalized so $f(0^n) = 0$ and $b = \operatorname{fbs}(f, 0^n) = \operatorname{fbs}(f)$. The fractional block-sensitivity packing LP has a rational optimum; write its weights as $m_B / q$ with positive integers $m_B$ and common denominator $q$. Introduce $m = qb$ new input bits, one per copy of each sensitive block $B$. Each original coordinate $i$ receives at most $q$ new bits (one per incident copy); let $g_i(z)$ be their OR (with unused slots fixed to $0$), and define $F(z) = f(g_1(z), \dots, g_n(z))$.

Then $F(0^m) = 0$, every new bit flips its sensitive block alone so $s(F, 0^m) = m$, and $\deg(F) \le q \deg(f)$. For $\mathrm{OR}_q$, define the nonnegative scalar amplitudes $\alpha_j(y) = q^{-1/4}$ at $y = 0^q$, and for $y \ne 0^q$ set $\alpha_j(y) = q^{1/4}$ at the single coordinate $j = \min\{\ell : y_\ell = 1\}$ and $0$ elsewhere. The squared-norm cost at every input is $\sqrt{q}$. The sum over differing slots $\sum_{j : y_j \ne y'_j} \alpha_j(y)\alpha_j(y')$ equals $1$ when $\mathrm{OR}_q(y) \ne \mathrm{OR}_q(y')$ and vanishes identically when $\mathrm{OR}_q(y) = \mathrm{OR}_q(y')$ (for distinct nonzero inputs, matching first $1$-bits agree and distinct first $1$-bits produce zero cross-terms). For each new bit $h$ belonging to block $B_h$, define

$$v_h(z) = \bigoplus_{i \in B_h} u_i(g(z)) \cdot \alpha_{\mathrm{slot}(i,h)}\!\left(z|_{\text{slots of } i}\right).$$

This family forms a feasible filtered Gram dual for $F$ with cost at most $\sqrt{q}\,\operatorname{Adv}^\pm(f)$, and preserves $\operatorname{Adv}^+$ feasibility because the inner $\mathrm{OR}_q$ dual equals $1$ on unequal outputs and $0$ on equal outputs identically. Hence any universal full-sensitivity bound $\operatorname{Adv}(F) \ge c\, s(F)^{1/2+t} / \deg(F)^t$ yields

$$\sqrt{q}\,\operatorname{Adv}(f) \ge \operatorname{Adv}(F) \ge c\, \frac{(qb)^{1/2+t}}{(q\deg(f))^t},$$

and cancelling $\sqrt{q}$ yields $\operatorname{Adv}(f) \ge c\, \operatorname{fbs}(f)^{1/2+t} / \deg(f)^t$ with the identical constant $c$ (for both $\operatorname{Adv}^\pm$ and $\operatorname{Adv}^+$, and in particular at $t = 1/2$).
