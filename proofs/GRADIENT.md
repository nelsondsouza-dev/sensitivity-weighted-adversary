# Gap-Free Stationary, Gradient-Norm, and Convex-Hull Equivalence

For a full-sensitivity Boolean function $f : \{0,1\}^n \to \{0,1\}$ with $f(0^n) = 0$, write $F(w) = \operatorname{Adv}^\pm_w(f)$, $L(w) = \max_{x \in P_f} w \cdot \sqrt{x}$, and $H(b) = \max_{S \in \mathcal{M}(f)} \sum_{i \in S} b_i^2$. Define the feasible body $B(f) = \{u \in \mathbb{R}_{\ge 0}^n : H(u) \le 1\}$.

## Boundary Closure

Let $U = \operatorname{supp}(w)$ for $w \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$. Zero query costs outside $U$ force any feasible adversary matrix to vanish between inputs differing outside $U$, so $F(w) = \max_a \operatorname{Adv}^\pm_{w_U}(f_a) \ge \operatorname{Adv}^\pm_{w_U}(f_0)$, where $f_0$ restricts coordinates outside $U$ to $0$. Because $f_0$ remains full-sensitive and every nonzero monomial of $f_0$ is an original monomial of $f$, $L(w) \le L_{f_0}(w_U)$. Hence any boundary violation descends to a strictly smaller full-sensitivity function. Normalizing to $\sum_i w_i = 1$, a minimal-arity counterexample attains its maximum of $L/F$ strictly in the interior $\mathbb{R}_{>0}^n$.

## Non-Smooth Interior Criterion

Because $F$ is locally Lipschitz, positively homogeneous, and coordinatewise nondecreasing, if $L/F$ attains a local maximum at an interior point $w^* \in \mathbb{R}_{>0}^n$, then $F - (F(w^*)/L(w^*)) L$ attains a local minimum at $w^*$. At $w^*$, strict concavity ensures a unique strictly positive maximizer $x^*$ of $L$, with $H(\sqrt{x^*}) = 1$ and $\nabla L(w^*) = \sqrt{x^*}$. Thus the vector $g = (F(w^*)/L(w^*)) \sqrt{x^*}$ lies in the Clarke subdifferential of $F$ at $w^*$ (equivalently, $F(w^* + h) \ge F(w^*) + g \cdot h + o(\|h\|)$) and satisfies $H(g) = (F(w^*)/L(w^*))^2$.

## Convex-Hull Equivalence (All Costs, No Stationarity Required)

For any feasible dual $M$ of cost $t$ at weight $w \in \mathbb{R}_{>0}^n$, let $d(z) \in \mathbb{R}_{\ge 0}^n$ be its diagonal cost vector at input $z$ (so $w \cdot d(z) \le t$). For any nonnegative vector $g$ with $w \cdot g = t > 0$, the rescaled vector $g / \sqrt{H(g)}$ lies in $B(f)$, so $t = w \cdot g \le \sqrt{H(g)}\, L(w)$, hence

$$H(g) \ge \left(\frac{t}{L(w)}\right)^2.$$

Define $C(M) = \operatorname{conv}\{d(z) : z \in \{0,1\}^n\} - \mathbb{R}_{\ge 0}^n$. Since $C(M)$ is closed, convex, and downward closed, comparing support functions in all positive directions yields the exact equivalence: $F(w) \ge L(w)$ holds for all $w \in \mathbb{R}_{>0}^n$ if and only if for every $w \in \mathbb{R}_{>0}^n$ there exists an optimal dual $M$ at $w$ (cost $t = F(w)$) with $B(f) \subseteq C(M)$ (equivalently, every feasible dual $M$ satisfies $B(f) \subseteq C(M)$).
