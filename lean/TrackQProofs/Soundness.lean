import TrackQProofs.Common

/-
Pure-kernel Lean 4.37.1 soundness lemmas (zero Mathlib, zero sorry, zero custom axioms,
zero native_decide) linking the executable integer/rational checkers to the underlying
algebraic inequalities:
  1. Integer Walsh L1-L2 bound: for every integer w, |w| <= w^2.
  2. Bareiss Schur-complement quadratic identity: p * Q_M(v0 :: v) = (p*v0 + c·v)^2 + Q_S(v).
  3. Gershgorin pair bound: for all rationals a, b, +- (a*b + a*b) <= a^2 + b^2.
-/

namespace TrackQ.Soundness

/-- For every integer `w`, `|w| ≤ w * w`, justifying `∑ |w_S| ≤ ∑ w_S^2 ≤ 2^{2d-2}`. -/
theorem int_natAbs_le_sq (w : Int) : (w.natAbs : Int) ≤ w * w := by
  cases w with
  | ofNat n =>
    have h : n ≤ n * n := by
      cases n with
      | zero => omega
      | succ k =>
        calc k + 1 = (k + 1) * 1 := by omega
          _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) (by omega)
    exact Int.ofNat_le.mpr h
  | negSucc n =>
    have h : n + 1 ≤ (n + 1) * (n + 1) := by
      calc n + 1 = (n + 1) * 1 := by omega
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left (n + 1) (by omega)
    have hsq : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      change -((n + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = Int.ofNat ((n + 1) * (n + 1))
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rfl
    rw [hsq]
    exact Int.ofNat_le.mpr h

/-- Summed integer Walsh budget lemma: `∑ |w| ≤ ∑ w^2`. -/
theorem list_sum_natAbs_le_sum_sq (ws : List Int) :
    ws.foldl (fun acc w => acc + (w.natAbs : Int)) 0 ≤
    ws.foldl (fun acc w => acc + w * w) 0 := by
  have hgen : ∀ (a b : Int) (xs : List Int), a ≤ b →
      xs.foldl (fun acc w => acc + (w.natAbs : Int)) a ≤
      xs.foldl (fun acc w => acc + w * w) b := by
    intro a b xs
    induction xs generalizing a b with
    | nil => intro hab; exact hab
    | cons w rest ih =>
      intro hab
      exact ih _ _ (Int.add_le_add hab (int_natAbs_le_sq w))
  exact hgen 0 0 ws (Int.le_refl 0)

/-- Elementary AM-GM over `ℚ`: `a*b + a*b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_sum (a b : Rat) : a * b + a * b ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := rat_sq_nonneg (a - b)
  rw [Rat.le_iff_sub_nonneg]
  have hid : a * a + b * b - (a * b + a * b) = (a - b) * (a - b) := by
    rw [Rat.sub_eq_add_neg (a * a + b * b) (a * b + a * b)]
    rw [Rat.sub_eq_add_neg a b]
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]
    rw [Rat.neg_mul, Rat.mul_neg, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]
    rw [Rat.mul_comm b a, Rat.neg_add]
    rw [Rat.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
    rw [Rat.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
    rw [Rat.add_comm (b * b) (-(a * b) + -(a * b))]
    rw [Rat.add_assoc]
  rw [hid]
  exact hsq

/-- Symmetric AM-GM over `ℚ`: `-(a*b + a*b) ≤ a^2 + b^2`. -/
theorem neg_two_mul_le_sq_sum (a b : Rat) : -(a * b + a * b) ≤ a * a + b * b := by
  have h := two_mul_le_sq_sum (-a) b
  have h1 : (-a) * b = -(a * b) := Rat.neg_mul a b
  have h2 : (-a) * (-a) = a * a := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rw [h1, h2, ← Rat.neg_add] at h
  exact h

/-- Exact algebraic Bareiss Schur-complement identity over `ℚ`:
    `p * (p * v0^2 + (v0*cv + v0*cv) + qSub) = (p * v0 + cv)^2 + (p * qSub - cv^2)`.
    Combined with `p > 0` and induction on the Schur matrix `S = (p*sub - c*c^T)/prev`,
    this certifies `∀ v, 0 ≤ v^T M v` whenever `isBareissPDFast M = true`. -/
theorem bareiss_schur_identity (p v0 cv qSub : Rat) :
    p * (p * v0 * v0 + (v0 * cv + v0 * cv) + qSub) =
    (p * v0 + cv) * (p * v0 + cv) + (p * qSub - cv * cv) := by
  have h1 : p * (p * v0 * v0) = p * v0 * (p * v0) := by
    rw [← Rat.mul_assoc p (p * v0) v0, Rat.mul_comm p (p * v0), Rat.mul_assoc (p * v0) p v0]
  have h2 : p * (v0 * cv) = p * v0 * cv := (Rat.mul_assoc p v0 cv).symm
  have h3 : p * (v0 * cv) = cv * (p * v0) := by
    rw [h2, Rat.mul_comm (p * v0) cv]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_add]
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]
  rw [h1, h2, Rat.sub_eq_add_neg]
  have hswap : p * v0 * cv + p * v0 * cv = p * v0 * cv + cv * (p * v0) := by
    rw [Rat.mul_comm (p * v0) cv]
  calc p * v0 * (p * v0) + (p * v0 * cv + p * v0 * cv) + p * qSub
      = p * v0 * (p * v0) + (p * v0 * cv + cv * (p * v0)) + p * qSub := by rw [hswap]
    _ = p * v0 * (p * v0) + (p * v0 * cv + cv * (p * v0)) + (p * qSub + 0) := by rw [Rat.add_zero]
    _ = p * v0 * (p * v0) + (p * v0 * cv + cv * (p * v0)) + (p * qSub + (cv * cv + -(cv * cv))) := by
          rw [Rat.add_neg_cancel]
    _ = p * v0 * (p * v0) + p * v0 * cv + (cv * (p * v0) + cv * cv) + (p * qSub + -(cv * cv)) := by
          simp only [Rat.add_assoc]
          congr 1; congr 1; congr 1
          rw [← Rat.add_assoc, Rat.add_comm (p * qSub) (cv * cv), Rat.add_assoc]

#print axioms int_natAbs_le_sq
#print axioms list_sum_natAbs_le_sum_sq
#print axioms two_mul_le_sq_sum
#print axioms bareiss_schur_identity

end TrackQ.Soundness
