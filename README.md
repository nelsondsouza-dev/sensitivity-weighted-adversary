# Low-Degree Sensitivity Ceilings, Weighted Adversary Equivalence, and Structural Barriers Toward $s(F) = O(Q_E(F)^{3/2})$

Companion public artifact repository for Nelson Dsouza's preprint (December 26, 2026).

- **Author:** Nelson Dsouza (`Independent Researcher`, `nelson@adaptiveweights.com`, ORCID `0009-0008-5328-2722`)
- **Preprint PDF:** [`paper.pdf`](paper.pdf)
- **License:** MIT (`certificates/`, `lean/`) and CC BY 4.0 (`paper.pdf`, `proofs/`, `README.md`)

## Scope (What Is and Is Not Claimed)

I do **not** prove or refute the universal conjecture $s(F) = O(Q_E(F)^{3/2})$ or $s(F) = O(Q_E(F)^{2-\varepsilon})$ posed in `arXiv:2611.16412` (Chiruvella–Kayal–Mittal–Paraashar–Saurabh, Problem 12.3 and Corollary 7.4). This repository provides:

1. **Exact low-degree sensitivity and block-sensitivity upper bounds ($B_4$–$B_{10}$):** $s(f), \operatorname{bs}(f) \le 9, 14, 20, 26, 34, 42, 52$ for $d = 4,\dots,10$ via integral Walsh energy and Parseval's identity—giving a one-line proof of $B_4 = 9$, strictly improving Wei (2026, `teorth/optimizationproblems` entry 37a) on $B_7$ ($26 < 28$), $B_8$ ($34 < 36$), and $B_9$ ($42 < 46$), and establishing $B_{10} \le 52$. Verified in exact Python and pure-kernel Lean 4.37.1 (`lean/TrackQProofs/Capacity.lean`).
2. **Exact reductions & stationary duals:** Finite $\mathrm{OR}_q$ packing lift (with exact first-$1$-bit amplitudes), balancing equivalence, weighted equivalence $\operatorname{Adv}^\pm_w(f) \ge L_f(w)$, minimax monomial-coverage dual, and boundary-closed non-smooth convex-hull equivalence (`proofs/PACKING_LIFT.md`, `proofs/WEIGHTED.md`, `proofs/GRADIENT.md`).
3. **Unconditional positive-weight theorems:** $\operatorname{Adv}^+_w(f) \ge L_f(w)$ for all $\mathrm{NAE}_N$, all symmetric full-sensitivity functions (`proofs/SYMMETRIC.md`; `4,418,606` split cases replayed in `certificates/symmetric_check.py`), all isolated-minimal-zero functions (`proofs/ISOLATED.md`), all weight-$2$-zero functions with $\sum x_i \le 2$, and heterogeneous read-once compositions over them.
4. **Extremal cyclic arcs & degree-$\le 3$ classification:** Downward-closed ceiling $n \le 2d - 1$ attained by $A_{2d-1}$ with exact degree $d$; exact integer-minor signed witnesses certifying $\operatorname{Adv}^\pm(A_{2d-1}) > (2d-1)/\sqrt{d}$ for $d = 3,\dots,8$ (`proofs/CERTIFICATE.md`, `certificates/verify.py`); and complete degree-$\le 3$ classification across all $27$ permutation orbits (`proofs/DEGREE_THREE.md`, `certificates/degree_verify.py`).
5. **Exact refutations & barrier taxonomy:** Exact Bareiss refutations of the single-vertex anchor shortcut on $A_5$ (`certificates/anchor_verify.py`, `lean/TrackQProofs/Anchor.lean`) and the naive per-bit gap $A^2 - A_0^2 \ge 1$ on $\mathrm{PAR}_m + 0^m$ for $m = 2, 3, 4$ (`certificates/parity_verify.py`, `lean/TrackQProofs/Parity.lean`), plus $\mathrm{OR}$-width obstruction (`proofs/OR_WIDTH.md`) and floating-point SDP diagnostics separated in `data/diagnostics_summary.json`.

## Reproducing All Exact Certificates

### 1. Python (zero third-party dependencies, standard library only)

```bash
python3 -B certificates/verify_all.py
```

### 2. Pure-Kernel Lean 4.37.1 (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`)

All 12 modules (`Common`, `Soundness`, `Capacity`, `WalshCore`, `WalshEndToEnd`, `Parity`, `Anchor`, `AnchorPrimal`, `Arc3`, `Arc4`, `Arc5`, `Arc6`) pass `lake build` with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

```bash
cd lean && lake build
```

Scope distinction:
- **End-to-end Boolean-function formalization:** `WalshCore.lean`, `WalshEndToEnd.lean`, and `Capacity.lean` prove Theorem 3.1 and Corollary 3.2 ($B_4 = 9$ with $\mathrm{NAE}_3 \circ \mathrm{NAE}_3$ witness, $B_5 \le 14$, $B_6 \le 20$, $B_7 \le 26$, $B_8 \le 34$, $B_9 \le 42$, $B_{10} \le 52$) directly from Boolean functions `f : (Fin m -> Bool) -> Bool`, multilinear degree over any characteristic-$0$ commutative ring (including $\mathbb{R}$ and $\mathbb{Q}$), Walsh coefficients, Parseval's identity, Krawtchouk polynomials, and block-sensitivity reduction.
- **Finite integer/rational matrix certificates:** `Parity.lean`, `Anchor.lean`, `AnchorPrimal.lean`, and `Arc3`–`Arc6` kernel-verify exact Bareiss positive-definiteness and Gershgorin/Rayleigh matrix inequalities; the surrounding Boolean-function adversary reductions live on paper. `Arc7`–`Arc8` ($d = 7, 8$) and all $27$ degree-$\le 3$ permutation orbits are verified in exact integer Python via `certificates/verify_all.py`.

## Directory Layout

- `paper.pdf`—compiled solo-author preprint
- `certificates/`—standalone exact Python verifiers, JSON certificates, and reference logs
- `lean/`—standalone pure-kernel Lean 4.37.1 proof library (`TrackQProofs`)
- `proofs/`—self-contained Markdown derivations matching the preprint
- `data/diagnostics_summary.json`—floating-point SDP (`CLARABEL`) diagnostics, kept strictly separate from exact proofs
- `CITATION.cff`, `LICENSE`—citation metadata and dual MIT / CC BY 4.0 license
