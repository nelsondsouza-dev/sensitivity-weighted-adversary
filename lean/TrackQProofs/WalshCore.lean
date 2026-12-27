/-
Pure-kernel Lean 4.37.1 core library (zero Mathlib, zero sorry, zero custom axioms,
zero native_decide) for Boolean-cube Walsh-Fourier analysis:
  - CharZeroCommRing abstraction (captures ℝ, ℚ, ℤ without Mathlib)
  - Cube sums, characters, orthogonality
  - Möbius inversion over ℤ and uniqueness over any CharZeroCommRing
  - Integral Walsh coefficients w_S = 2^d f̂(S) ∈ ℤ, Parseval, and L1 budget 2^{2d-2}
-/
import TrackQProofs.Soundness

namespace TrackQ.WalshCore

open TrackQ.Soundness

structure CharZeroCommRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  intCast : Int → α
  intCast_zero : intCast 0 = zero
  intCast_one : intCast 1 = one
  intCast_add : ∀ a b, intCast (a + b) = add (intCast a) (intCast b)
  intCast_neg : ∀ a, intCast (-a) = neg (intCast a)
  intCast_mul : ∀ a b, intCast (a * b) = mul (intCast a) (intCast b)
  intCast_inj : ∀ a b, intCast a = intCast b → a = b

def intRing : CharZeroCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  intCast := id
  intCast_zero := rfl
  intCast_one := rfl
  intCast_add := fun _ _ => rfl
  intCast_neg := fun _ => rfl
  intCast_mul := fun _ _ => rfl
  intCast_inj := fun _ _ h => h

def ratRing : CharZeroCommRing Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  intCast := Int.cast
  intCast_zero := rfl
  intCast_one := rfl
  intCast_add := fun a b => Rat.intCast_add a b
  intCast_neg := fun a => Rat.intCast_neg a
  intCast_mul := fun a b => Rat.intCast_mul a b
  intCast_inj := fun _ _ h => congrArg Rat.num h

abbrev BoolFun (n : Nat) := (Fin n → Bool) → Bool

def boolInt (b : Bool) : Int := if b then 1 else 0

def flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !x j else x j

def singleBit (n : Nat) (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

def zeroVec (n : Nat) : Fin n → Bool := fun _ => false

def vcons {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b x

def vtail {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x i.succ

@[simp] theorem vcons_zero {n : Nat} (b : Bool) (x : Fin n → Bool) :
    vcons b x 0 = b := rfl

@[simp] theorem vcons_succ {n : Nat} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    vcons b x i.succ = x i := rfl

@[simp] theorem vtail_vcons {n : Nat} (b : Bool) (x : Fin n → Bool) :
    vtail (vcons b x) = x := by
  funext i; rfl

theorem eq_vcons_vtail {n : Nat} (x : Fin (n + 1) → Bool) :
    x = vcons (x 0) (vtail x) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

def sumCube : (n : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => i.elim0)
  | n + 1, f => sumCube n (fun x => f (vcons false x)) + sumCube n (fun x => f (vcons true x))

def sumCubeRing {α : Type} (R : CharZeroCommRing α) : (n : Nat) → ((Fin n → Bool) → α) → α
  | 0, f => f (fun i => i.elim0)
  | n + 1, f => R.add (sumCubeRing R n (fun x => f (vcons false x)))
                      (sumCubeRing R n (fun x => f (vcons true x)))

def weight : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => (if x 0 then 1 else 0) + weight n (vtail x)

def isSub : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, x, y => ((!x 0) || y 0) && isSub n (vtail x) (vtail y)

def monomial : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | n + 1, T, x => (if T 0 then boolInt (x 0) else 1) * monomial n (vtail T) (vtail x)

def monomialRing {α : Type} (R : CharZeroCommRing α) : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → α
  | 0, _, _ => R.one
  | n + 1, T, x => R.mul (if T 0 then R.intCast (boolInt (x 0)) else R.one)
                         (monomialRing R n (vtail T) (vtail x))

def chi : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | n + 1, S, x => (if S 0 && x 0 then -1 else 1) * chi n (vtail S) (vtail x)

def negOnePow (k : Nat) : Int := if k % 2 == 0 then 1 else -1

@[simp] theorem negOnePow_zero : negOnePow 0 = 1 := rfl

theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = -negOnePow k := by
  unfold negOnePow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1]

theorem negOnePow_one_add (k : Nat) : negOnePow (1 + k) = -negOnePow k := by
  rw [Nat.add_comm]; exact negOnePow_succ k

theorem int_two_pow_pos (n : Nat) : (0 : Int) < (2 ^ n : Int) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-! ### Cube sums -/

theorem sumCube_congr (n : Nat) (f g : (Fin n → Bool) → Int) (h : ∀ x, f x = g x) :
    sumCube n f = sumCube n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumCube]
    rw [ih _ _ (fun x => h _), ih _ _ (fun x => h _)]

theorem sumCube_zero (n : Nat) : sumCube n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumCube, ih]

theorem sumCube_const (n : Nat) (c : Int) : sumCube n (fun _ => c) = (2 ^ n : Int) * c := by
  induction n with
  | zero => simp [sumCube]
  | succ n ih =>
    simp only [sumCube, ih, Int.pow_succ]
    rw [Int.mul_assoc, Int.mul_comm 2 c, ← Int.mul_assoc]
    omega

theorem sumCube_add (n : Nat) (f g : (Fin n → Bool) → Int) :
    sumCube n (fun x => f x + g x) = sumCube n f + sumCube n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCube, ih]; omega

theorem sumCube_neg (n : Nat) (f : (Fin n → Bool) → Int) :
    sumCube n (fun x => -f x) = -sumCube n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCube, ih]; omega

theorem sumCube_mul_left (n : Nat) (c : Int) (f : (Fin n → Bool) → Int) :
    sumCube n (fun x => c * f x) = c * sumCube n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCube, ih, Int.mul_add]

theorem sumCube_mul_right (n : Nat) (f : (Fin n → Bool) → Int) (c : Int) :
    sumCube n (fun x => f x * c) = sumCube n f * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCube, ih, Int.add_mul]

theorem sumCube_le (n : Nat) (f g : (Fin n → Bool) → Int) (h : ∀ x, f x ≤ g x) :
    sumCube n f ≤ sumCube n g := by
  induction n with
  | zero => exact h _
  | succ n ih => exact Int.add_le_add (ih _ _ (fun x => h _)) (ih _ _ (fun x => h _))

theorem sumCube_comm (n : Nat) (f : (Fin n → Bool) → (Fin n → Bool) → Int) :
    sumCube n (fun x => sumCube n (fun y => f x y)) =
    sumCube n (fun y => sumCube n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCube]
    rw [sumCube_add, sumCube_add, sumCube_add, sumCube_add,
        ih (fun x y => f (vcons false x) (vcons false y)),
        ih (fun x y => f (vcons false x) (vcons true y)),
        ih (fun x y => f (vcons true x) (vcons false y)),
        ih (fun x y => f (vcons true x) (vcons true y))]
    omega

theorem forall_vcons_eq {n : Nat} (b : Bool) (x : Fin n → Bool) (a : Fin (n + 1) → Bool) :
    (∀ i : Fin (n + 1), vcons b x i = a i) ↔ (b = a 0 ∧ ∀ j : Fin n, x j = vtail a j) := by
  constructor
  · intro h; exact ⟨h 0, fun j => h j.succ⟩
  · rintro ⟨h0, ht⟩ i; exact Fin.cases h0 ht i

theorem sumCube_point (n : Nat) (a : Fin n → Bool) (f : (Fin n → Bool) → Int) :
    sumCube n (fun x => if (∀ i, x i = a i) then f x else 0) = f a := by
  induction n with
  | zero =>
    have ha : a = (fun i => i.elim0) := funext (fun i => i.elim0)
    simp [sumCube, ha]
  | succ n ih =>
    simp only [sumCube, forall_vcons_eq]
    cases ha0 : a 0
    · simp only [true_and, Bool.true_eq_false, false_and, ite_false, sumCube_zero, Int.add_zero]
      rw [ih (vtail a) (fun x => f (vcons false x))]
      have h : vcons false (vtail a) = a := by rw [← ha0]; exact (eq_vcons_vtail a).symm
      rw [h]
    · simp only [true_and, Bool.false_eq_true, false_and, ite_false, sumCube_zero, Int.zero_add]
      rw [ih (vtail a) (fun x => f (vcons true x))]
      have h : vcons true (vtail a) = a := by rw [← ha0]; exact (eq_vcons_vtail a).symm
      rw [h]

theorem sumCube_flip (n : Nat) (i : Fin n) (f : (Fin n → Bool) → Int) :
    sumCube n (fun x => f (flipBit x i)) = sumCube n f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [sumCube]
      have h0 : ∀ x : Fin n → Bool, flipBit (vcons false x) 0 = vcons true x := by
        intro x; funext j; refine Fin.cases (by simp [flipBit]) (fun k => by simp [flipBit, Fin.succ_ne_zero]) j
      have h1 : ∀ x : Fin n → Bool, flipBit (vcons true x) 0 = vcons false x := by
        intro x; funext j; refine Fin.cases (by simp [flipBit]) (fun k => by simp [flipBit, Fin.succ_ne_zero]) j
      simp only [h0, h1]
      exact Int.add_comm _ _
    · intro j
      simp only [sumCube]
      have hcons : ∀ (b : Bool) (x : Fin n → Bool),
          flipBit (vcons b x) j.succ = vcons b (flipBit x j) := by
        intro b x; funext k
        refine Fin.cases (by simp [flipBit, (Fin.succ_ne_zero j).symm]) (fun l => by
          simp only [vcons_succ, flipBit]
          by_cases h : l = j
          · subst h; simp
          · have hne : l.succ ≠ j.succ := fun heq => h (Fin.succ_inj.mp heq)
            simp [h, hne]) k
      simp only [hcons]
      rw [ih j (fun x => f (vcons false x)), ih j (fun x => f (vcons true x))]

/-! ### Character orthogonality -/

theorem chi_mul (n : Nat) (S T x : Fin n → Bool) :
    chi n S x * chi n T x = chi n (fun i => xor (S i) (T i)) x := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    simp only [chi]
    have htail := ih (vtail S) (vtail T) (vtail x)
    have h0 : (if S 0 && x 0 then (-1 : Int) else 1) * (if T 0 && x 0 then (-1 : Int) else 1) =
              (if xor (S 0) (T 0) && x 0 then (-1 : Int) else 1) := by
      cases S 0 <;> cases T 0 <;> cases x 0 <;> decide
    calc ((if S 0 && x 0 then (-1 : Int) else 1) * chi n (vtail S) (vtail x)) *
         ((if T 0 && x 0 then (-1 : Int) else 1) * chi n (vtail T) (vtail x))
        = ((if S 0 && x 0 then (-1 : Int) else 1) * (if T 0 && x 0 then (-1 : Int) else 1)) *
          (chi n (vtail S) (vtail x) * chi n (vtail T) (vtail x)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (chi n (vtail S) (vtail x)), ← Int.mul_assoc]
      _ = (if xor (S 0) (T 0) && x 0 then (-1 : Int) else 1) *
          chi n (fun i => xor (vtail S i) (vtail T i)) (vtail x) := by
            rw [h0, htail]

theorem chi_flip (n : Nat) (S x : Fin n → Bool) (i : Fin n) (hi : S i = true) :
    chi n S (flipBit x i) = -chi n S x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i hi
    · intro h0
      simp only [chi]
      have hfx0 : flipBit x 0 0 = !x 0 := by simp [flipBit]
      have hft : vtail (flipBit x 0) = vtail x := by
        funext j; simp [vtail, flipBit, Fin.succ_ne_zero]
      rw [hfx0, hft, h0]
      cases x 0 <;> simp
    · intro j hj
      simp only [chi]
      have hfx0 : flipBit x j.succ 0 = x 0 := by simp [flipBit, (Fin.succ_ne_zero j).symm]
      have hft : vtail (flipBit x j.succ) = flipBit (vtail x) j := by
        funext k; simp [vtail, flipBit]
      rw [hfx0, hft, ih (vtail S) (vtail x) j hj, Int.mul_neg]

theorem sumCube_chi_eq_zero (n : Nat) (S : Fin n → Bool) (h : ∃ i, S i = true) :
    sumCube n (chi n S) = 0 := by
  rcases h with ⟨i, hi⟩
  have hf := sumCube_flip n i (chi n S)
  have hneg : sumCube n (fun x => chi n S (flipBit x i)) = -sumCube n (chi n S) := by
    rw [sumCube_congr n _ (fun x => -chi n S x) (fun x => chi_flip n S x i hi), sumCube_neg]
  rw [hneg] at hf
  omega

theorem chi_zero_vec (n : Nat) (x : Fin n → Bool) : chi n (zeroVec n) x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chi, zeroVec, Bool.false_and, Bool.false_eq_true, ite_false, Int.one_mul]; exact ih (vtail x)

theorem exists_ne_of_not_forall_bool {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (h : ¬∀ i, P i) : ∃ i, ¬P i := by
  induction n with
  | zero => exact False.elim (h (fun i => i.elim0))
  | succ n ih =>
    by_cases h0 : P 0
    · have htail : ¬∀ j : Fin n, P j.succ := fun ht => h (Fin.cases h0 ht)
      rcases ih htail with ⟨j, hj⟩
      exact ⟨j.succ, hj⟩
    · exact ⟨0, h0⟩

theorem sumCube_chi_orthog (n : Nat) (S T : Fin n → Bool) :
    sumCube n (fun x => chi n S x * chi n T x) =
    if (∀ i, S i = T i) then (2 ^ n : Int) else 0 := by
  rw [sumCube_congr n _ (chi n (fun i => xor (S i) (T i))) (fun x => chi_mul n S T x)]
  by_cases h : ∀ i, S i = T i
  · rw [ite_eq_left h]
    have hzero : (fun i => xor (S i) (T i)) = zeroVec n := by
      funext i; rw [h i]; cases T i <;> rfl
    have hchi1 : ∀ x, chi n (fun i => xor (S i) (T i)) x = 1 := fun x => by
      rw [hzero]; exact chi_zero_vec n x
    rw [sumCube_congr n _ (fun _ => 1) hchi1, sumCube_const, Int.mul_one]
  · rw [ite_eq_right h]
    rcases exists_ne_of_not_forall_bool h with ⟨i, hi⟩
    refine sumCube_chi_eq_zero n _ ⟨i, ?_⟩
    cases hsi : S i <;> cases hti : T i <;> simp_all

/-! ### Subset relation, monomials, Möbius inversion -/

theorem isSub_le_weight (n : Nat) (S T : Fin n → Bool) (h : isSub n S T = true) :
    weight n S ≤ weight n T := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [isSub, Bool.and_eq_true] at h
    simp only [weight]
    have hrest := ih (vtail S) (vtail T) h.2
    cases hS : S 0 <;> cases hT : T 0
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact hrest
    · simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]; exact Nat.le_trans hrest (Nat.le_add_left _ _)
    · rw [hS, hT] at h; simp at h
    · simp only [ite_true]; exact Nat.add_le_add_left hrest 1

theorem isSub_refl (n : Nat) (T : Fin n → Bool) : isSub n T T = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isSub, ih, Bool.and_true]; cases T 0 <;> rfl

theorem isSub_trans (n : Nat) (A B C : Fin n → Bool)
    (h1 : isSub n A B = true) (h2 : isSub n B C = true) : isSub n A C = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [isSub, Bool.and_eq_true] at h1 h2 ⊢
    refine ⟨?_, ih (vtail A) (vtail B) (vtail C) h1.2 h2.2⟩
    cases hA : A 0 <;> cases hB : B 0 <;> cases hC : C 0 <;> simp_all

theorem monomial_eq_isSub (n : Nat) (T x : Fin n → Bool) :
    monomial n T x = if isSub n T x then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monomial, isSub]
    rw [ih (vtail T) (vtail x)]
    by_cases hT : T 0 = true <;> by_cases hx : x 0 = true <;>
      by_cases hs : isSub n (vtail T) (vtail x) = true <;> simp [hT, hx, hs, boolInt]

theorem sumCube_sub_is_monomial (n : Nat) (T x : Fin n → Bool) :
    sumCube n (fun S => if isSub n S T then negOnePow (weight n S) * chi n S x else 0) =
    (2 ^ weight n T : Int) * monomial n T x := by
  induction n with
  | zero => simp [sumCube, isSub, weight, chi, monomial]
  | succ n ih =>
    simp only [sumCube, isSub, vcons_zero, vtail_vcons, weight, chi, monomial]
    cases hT : T 0
    · simp only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or,
        Bool.false_and, Bool.false_eq_true, ite_false, sumCube_zero, Int.add_zero,
        Nat.zero_add, Int.one_mul]
      exact ih (vtail T) (vtail x)
    · simp only [Bool.or_true, Bool.true_and, Bool.not_false, Bool.true_or, Bool.not_true,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        Int.one_mul, Nat.zero_add, negOnePow_one_add]
      have h0 := ih (vtail T) (vtail x)
      have h1 : sumCube n (fun S => if isSub n S (vtail T) then
          -negOnePow (weight n S) * ((if x 0 = true then (-1 : Int) else 1) * chi n S (vtail x)) else 0) =
          (if x 0 = true then (1 : Int) else -1) *
          ((2 ^ weight n (vtail T) : Int) * monomial n (vtail T) (vtail x)) := by
        rw [← h0, ← sumCube_mul_left]
        refine sumCube_congr n _ _ (fun S => ?_)
        by_cases hsub : isSub n S (vtail T) = true
        · simp only [hsub, ite_true]
          cases hx : x 0
          · simp only [Bool.false_eq_true, ite_false, Int.one_mul, Int.neg_mul]
          · simp only [ite_true, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul]
        · simp [hsub]
      rw [h0, h1, show 1 + weight n (vtail T) = weight n (vtail T) + 1 by omega, Int.pow_succ]
      cases hx : x 0
      · simp only [Bool.false_eq_true, ite_false, boolInt, Int.zero_mul, Int.mul_zero, Int.neg_one_mul]; omega
      · simp only [ite_true, boolInt, Int.one_mul]
        rw [Int.mul_assoc, Int.mul_comm 2 (monomial n (vtail T) (vtail x)), ← Int.mul_assoc]; omega

def mobiusCoeff (n : Nat) (f : BoolFun n) (T : Fin n → Bool) : Int :=
  sumCube n (fun x => if isSub n x T then negOnePow (weight n T - weight n x) * boolInt (f x) else 0)

theorem sumCube_mobius_cancel (n : Nat) (A T : Fin n → Bool) (hTA : isSub n T A = true) :
    sumCube n (fun x => if isSub n x A && isSub n T x then negOnePow (weight n A - weight n x) else 0) =
    if (∀ i, T i = A i) then 1 else 0 := by
  induction n with
  | zero => simp [sumCube, isSub, weight]
  | succ n ih =>
    simp only [isSub, Bool.and_eq_true] at hTA
    simp only [sumCube, isSub, vcons_zero, vtail_vcons, weight]
    have heq_iff : ∀ (h0 : T 0 = A 0),
        (∀ i : Fin (n + 1), T i = A i) ↔ (∀ j : Fin n, vtail T j = vtail A j) := by
      intro h0; constructor
      · intro h j; exact h j.succ
      · intro h i; exact Fin.cases h0 h i
    cases hT0 : T 0 <;> cases hA0 : A 0
    · simp only [heq_iff (by rw [hT0, hA0]), Bool.not_false, Bool.true_and, Bool.or_false,
        Bool.and_true, Bool.not_true, Bool.false_or, Bool.false_and, Bool.false_eq_true,
        ite_false, sumCube_zero, Int.add_zero, Nat.zero_add]
      exact ih (vtail A) (vtail T) hTA.2
    · have hne : ¬(∀ i : Fin (n + 1), T i = A i) := fun h => by
        have := h 0; rw [hT0, hA0] at this; contradiction
      rw [ite_eq_right hne]
      simp only [Bool.not_false, Bool.true_and, Bool.or_true, Bool.and_true,
        Bool.not_true, Bool.false_or, Nat.zero_add]
      have h0 : sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (1 + weight n (vtail A) - weight n x) else 0) =
          -sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (weight n (vtail A) - weight n x) else 0) := by
        rw [← sumCube_neg]
        refine sumCube_congr n _ _ (fun x => ?_)
        by_cases hsub : (isSub n x (vtail A) && isSub n (vtail T) x) = true
        · simp only [hsub, ite_true]
          simp only [Bool.and_eq_true] at hsub
          have hle := isSub_le_weight n x (vtail A) hsub.1
          rw [show 1 + weight n (vtail A) - weight n x = (weight n (vtail A) - weight n x) + 1 by omega,
              negOnePow_succ]
        · simp [hsub]
      have h1 : sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (1 + weight n (vtail A) - (1 + weight n x)) else 0) =
          sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (weight n (vtail A) - weight n x) else 0) := by
        refine sumCube_congr n _ _ (fun x => ?_)
        by_cases hsub : (isSub n x (vtail A) && isSub n (vtail T) x) = true
        · simp only [hsub, ite_true]
          rw [show 1 + weight n (vtail A) - (1 + weight n x) = weight n (vtail A) - weight n x by omega]
        · simp [hsub]
      have h0' : sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (1 + weight n (vtail A) - (0 + weight n x)) else 0) =
          -sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (weight n (vtail A) - weight n x) else 0) := by
        simpa only [Nat.zero_add] using h0
      simp only [Bool.true_or, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add] at h0' h1 ⊢
      rw [h0', h1]; omega
    · rw [hT0, hA0] at hTA; simp at hTA
    · simp only [heq_iff (by rw [hT0, hA0]), Bool.not_false, Bool.true_and, Bool.or_true,
        Bool.not_true, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ite_false, sumCube_zero, Int.zero_add]
      have h1 : sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (1 + weight n (vtail A) - (1 + weight n x)) else 0) =
          sumCube n (fun x => if isSub n x (vtail A) && isSub n (vtail T) x then
          negOnePow (weight n (vtail A) - weight n x) else 0) := by
        refine sumCube_congr n _ _ (fun x => ?_)
        by_cases hsub : (isSub n x (vtail A) && isSub n (vtail T) x) = true
        · simp only [hsub, ite_true]
          rw [show 1 + weight n (vtail A) - (1 + weight n x) = weight n (vtail A) - weight n x by omega]
        · simp [hsub]
      exact h1.trans (ih (vtail A) (vtail T) hTA.2)

theorem sumCube_mobius_cancel_dual (n : Nat) (x y : Fin n → Bool) :
    sumCube n (fun T => if isSub n T x && isSub n y T then negOnePow (weight n T - weight n y) else 0) =
    if (∀ i, y i = x i) then 1 else 0 := by
  by_cases hyx : isSub n y x = true
  · induction n with
    | zero => simp [sumCube, isSub, weight]
    | succ n ih =>
      simp only [isSub, Bool.and_eq_true] at hyx
      simp only [sumCube, isSub, vcons_zero, vtail_vcons, weight]
      have heq_iff : ∀ (h0 : y 0 = x 0),
          (∀ i : Fin (n + 1), y i = x i) ↔ (∀ j : Fin n, vtail y j = vtail x j) := by
        intro h0; constructor
        · intro h j; exact h j.succ
        · intro h i; exact Fin.cases h0 h i
      cases hy0 : y 0 <;> cases hx0 : x 0
      · simp only [heq_iff (by rw [hy0, hx0]), Bool.not_false, Bool.true_and, Bool.or_false,
          Bool.and_true, Bool.not_true, Bool.false_or, Bool.false_and, Bool.false_eq_true,
          ite_false, sumCube_zero, Int.add_zero, Nat.zero_add]
        exact ih (vtail x) (vtail y) hyx.2
      · have hne : ¬(∀ i : Fin (n + 1), y i = x i) := fun h => by
          have := h 0; rw [hy0, hx0] at this; contradiction
        rw [ite_eq_right hne]
        simp only [Bool.not_false, Bool.true_and, Bool.or_true, Bool.and_true,
          Bool.not_true, Bool.false_or, Nat.zero_add]
        have h1 : sumCube n (fun T => if isSub n T (vtail x) && isSub n (vtail y) T then
            negOnePow (1 + weight n T - weight n (vtail y)) else 0) =
            -sumCube n (fun T => if isSub n T (vtail x) && isSub n (vtail y) T then
            negOnePow (weight n T - weight n (vtail y)) else 0) := by
          rw [← sumCube_neg]
          refine sumCube_congr n _ _ (fun T => ?_)
          by_cases hsub : (isSub n T (vtail x) && isSub n (vtail y) T) = true
          · simp only [hsub, ite_true]
            simp only [Bool.and_eq_true] at hsub
            have hle := isSub_le_weight n (vtail y) T hsub.2
            rw [show 1 + weight n T - weight n (vtail y) = (weight n T - weight n (vtail y)) + 1 by omega,
                negOnePow_succ]
          · simp [hsub]
        have h1' : sumCube n (fun T => if isSub n T (vtail x) && isSub n (vtail y) T then
            negOnePow (1 + weight n T - weight n (vtail y)) else 0) =
            -sumCube n (fun T => if isSub n T (vtail x) && isSub n (vtail y) T then
            negOnePow (weight n T - weight n (vtail y)) else 0) := h1
        simp only [Bool.true_or, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add] at h1' ⊢
        rw [h1']; omega
      · rw [hy0, hx0] at hyx; simp at hyx
      · simp only [heq_iff (by rw [hy0, hx0]), Bool.not_false, Bool.true_and, Bool.or_true,
          Bool.not_true, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          ite_false, sumCube_zero, Int.zero_add]
        have h1 : sumCube n (fun T => if isSub n T (vtail x) && isSub n (vtail y) T then
            negOnePow (1 + weight n T - (1 + weight n (vtail y))) else 0) =
            sumCube n (fun T => if isSub n T (vtail x) && isSub n (vtail y) T then
            negOnePow (weight n T - weight n (vtail y)) else 0) := by
          refine sumCube_congr n _ _ (fun T => ?_)
          by_cases hsub : (isSub n T (vtail x) && isSub n (vtail y) T) = true
          · simp only [hsub, ite_true]
            rw [show 1 + weight n T - (1 + weight n (vtail y)) = weight n T - weight n (vtail y) by omega]
          · simp [hsub]
        exact h1.trans (ih (vtail x) (vtail y) hyx.2)
  · have hne : ¬(∀ i, y i = x i) := fun h => hyx (by
      have : y = x := funext h; rw [this]; exact isSub_refl n x)
    rw [ite_eq_right hne]
    rw [sumCube_congr n _ (fun _ => 0) (fun T => by
      by_cases h1 : isSub n T x = true
      · by_cases h2 : isSub n y T = true
        · exact False.elim (hyx (isSub_trans n y T x h2 h1))
        · simp [h2]
      · simp [h1]), sumCube_zero]

theorem mobius_inversion (n : Nat) (f : BoolFun n) (x : Fin n → Bool) :
    boolInt (f x) = sumCube n (fun T => mobiusCoeff n f T * monomial n T x) := by
  calc boolInt (f x)
      = sumCube n (fun y => if (∀ i, y i = x i) then boolInt (f y) else 0) :=
          (sumCube_point n x (fun y => boolInt (f y))).symm
    _ = sumCube n (fun y => boolInt (f y) *
          sumCube n (fun T => if isSub n T x && isSub n y T then negOnePow (weight n T - weight n y) else 0)) := by
          refine sumCube_congr n _ _ (fun y => ?_)
          rw [sumCube_mobius_cancel_dual n x y]
          by_cases h : ∀ i, y i = x i <;> simp [h]
    _ = sumCube n (fun y => sumCube n (fun T =>
          (if isSub n y T then negOnePow (weight n T - weight n y) * boolInt (f y) else 0) * monomial n T x)) := by
          refine sumCube_congr n _ _ (fun y => ?_)
          rw [← sumCube_mul_left]
          refine sumCube_congr n _ _ (fun T => ?_)
          rw [monomial_eq_isSub]
          by_cases h1 : isSub n y T = true <;> by_cases h2 : isSub n T x = true <;>
            simp [h1, h2, Int.mul_comm]
    _ = sumCube n (fun T => sumCube n (fun y =>
          (if isSub n y T then negOnePow (weight n T - weight n y) * boolInt (f y) else 0) * monomial n T x)) :=
          sumCube_comm n _
    _ = sumCube n (fun T => mobiusCoeff n f T * monomial n T x) := by
          refine sumCube_congr n _ _ (fun T => by rw [mobiusCoeff, sumCube_mul_right])

def HasDegLeOver {α : Type} (R : CharZeroCommRing α) {n : Nat} (f : BoolFun n) (d : Nat) : Prop :=
  ∃ c : (Fin n → Bool) → α,
    (∀ T, weight n T > d → c T = R.zero) ∧
    (∀ x, R.intCast (boolInt (f x)) = sumCubeRing R n (fun T => R.mul (c T) (monomialRing R n T x)))

def HasMobiusDegLe {n : Nat} (f : BoolFun n) (d : Nat) : Prop :=
  ∀ T, weight n T > d → mobiusCoeff n f T = 0

theorem sumCubeRing_zero {α : Type} (R : CharZeroCommRing α) (n : Nat) :
    sumCubeRing R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumCubeRing, ih, R.zero_add]

theorem sumCubeRing_congr {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (f g : (Fin n → Bool) → α) (h : ∀ x, f x = g x) :
    sumCubeRing R n f = sumCubeRing R n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumCubeRing]
    rw [ih _ _ (fun x => h _), ih _ _ (fun x => h _)]

theorem ring_mul_zero {α : Type} (R : CharZeroCommRing α) (a : α) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

theorem sumCubeRing_add {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (f g : (Fin n → Bool) → α) :
    sumCubeRing R n (fun x => R.add (f x) (g x)) =
    R.add (sumCubeRing R n f) (sumCubeRing R n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCubeRing, ih]
    let a := sumCubeRing R n (fun x => f (vcons false x))
    let b := sumCubeRing R n (fun x => g (vcons false x))
    let c := sumCubeRing R n (fun x => f (vcons true x))
    let d := sumCubeRing R n (fun x => g (vcons true x))
    rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
        R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

theorem sumCubeRing_mul_left {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (c : α) (f : (Fin n → Bool) → α) :
    sumCubeRing R n (fun x => R.mul c (f x)) = R.mul c (sumCubeRing R n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCubeRing, ih, R.left_distrib]

theorem sumCubeRing_comm {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (f : (Fin n → Bool) → (Fin n → Bool) → α) :
    sumCubeRing R n (fun x => sumCubeRing R n (fun y => f x y)) =
    sumCubeRing R n (fun y => sumCubeRing R n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCubeRing]
    rw [sumCubeRing_add, sumCubeRing_add, sumCubeRing_add, sumCubeRing_add,
        ih (fun x y => f (vcons false x) (vcons false y)),
        ih (fun x y => f (vcons false x) (vcons true y)),
        ih (fun x y => f (vcons true x) (vcons false y)),
        ih (fun x y => f (vcons true x) (vcons true y))]
    let a := sumCubeRing R n (fun y => sumCubeRing R n (fun x => f (vcons false x) (vcons false y)))
    let b := sumCubeRing R n (fun y => sumCubeRing R n (fun x => f (vcons true x) (vcons false y)))
    let c := sumCubeRing R n (fun y => sumCubeRing R n (fun x => f (vcons false x) (vcons true y)))
    let d := sumCubeRing R n (fun y => sumCubeRing R n (fun x => f (vcons true x) (vcons true y)))
    rw [R.add_assoc a c (R.add b d), ← R.add_assoc c b d, R.add_comm c b,
        R.add_assoc b c d, ← R.add_assoc a b (R.add c d)]

theorem sumCubeRing_intCast {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (f : (Fin n → Bool) → Int) :
    sumCubeRing R n (fun x => R.intCast (f x)) = R.intCast (sumCube n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCubeRing, sumCube, ih, R.intCast_add]

theorem monomialRing_eq_intCast {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (T x : Fin n → Bool) :
    monomialRing R n T x = R.intCast (monomial n T x) := by
  induction n with
  | zero => simp [monomialRing, monomial, R.intCast_one]
  | succ n ih =>
    simp only [monomialRing, monomial, ih, R.intCast_mul]
    cases T 0 <;> simp [R.intCast_one]

theorem sumCubeRing_point {α : Type} (R : CharZeroCommRing α) (n : Nat)
    (a : Fin n → Bool) (f : (Fin n → Bool) → α) :
    sumCubeRing R n (fun x => if (∀ i, x i = a i) then f x else R.zero) = f a := by
  induction n with
  | zero =>
    have ha : a = (fun i => i.elim0) := funext (fun i => i.elim0)
    simp [sumCubeRing, ha]
  | succ n ih =>
    simp only [sumCubeRing, forall_vcons_eq]
    cases ha0 : a 0
    · simp only [true_and, Bool.true_eq_false, false_and, ite_false, sumCubeRing_zero]
      rw [R.add_comm _ R.zero, R.zero_add, ih (vtail a) (fun x => f (vcons false x))]
      exact congrArg f (by rw [← ha0]; exact (eq_vcons_vtail a).symm)
    · simp only [true_and, Bool.false_eq_true, false_and, ite_false, sumCubeRing_zero, R.zero_add]
      rw [ih (vtail a) (fun x => f (vcons true x))]
      have h : vcons true (vtail a) = a := by rw [← ha0]; exact (eq_vcons_vtail a).symm
      rw [h]

theorem hasMobiusDegLe_of_degLeOver {α : Type} (R : CharZeroCommRing α) {n d : Nat}
    {f : BoolFun n} (hf : HasDegLeOver R f d) : HasMobiusDegLe f d := by
  rcases hf with ⟨c, hc_deg, hc_eq⟩
  intro A hA
  have hcast : R.intCast (mobiusCoeff n f A) = c A := by
    unfold mobiusCoeff
    rw [← sumCubeRing_intCast]
    calc sumCubeRing R n (fun x =>
          R.intCast (if isSub n x A then negOnePow (weight n A - weight n x) * boolInt (f x) else 0))
        = sumCubeRing R n (fun x => sumCubeRing R n (fun T =>
            R.mul (c T) (R.intCast (if isSub n x A && isSub n T x then negOnePow (weight n A - weight n x) else 0)))) := by
            refine sumCubeRing_congr R n _ _ (fun x => ?_)
            by_cases hx : isSub n x A = true
            · simp only [hx, ite_true, Bool.true_and, R.intCast_mul, hc_eq x]
              rw [← sumCubeRing_mul_left]
              refine sumCubeRing_congr R n _ _ (fun T => ?_)
              rw [monomialRing_eq_intCast, monomial_eq_isSub]
              by_cases ht : isSub n T x = true
              · simp only [ht, ite_true, R.intCast_one]
                rw [R.mul_comm (c T) R.one, R.one_mul, R.mul_comm (c T)]
              · simp [ht, R.intCast_zero, ring_mul_zero]
            · have hxf : isSub n x A = false := by cases h : isSub n x A <;> simp_all
              simp only [hxf, Bool.false_and, Bool.false_eq_true, ite_false, R.intCast_zero]
              rw [sumCubeRing_congr R n _ (fun _ => R.zero) (fun T => by
                    simp only [R.intCast_zero, ring_mul_zero]),
                  sumCubeRing_zero]
      _ = sumCubeRing R n (fun T => sumCubeRing R n (fun x =>
            R.mul (c T) (R.intCast (if isSub n x A && isSub n T x then negOnePow (weight n A - weight n x) else 0)))) :=
            sumCubeRing_comm R n _
      _ = sumCubeRing R n (fun T => R.mul (c T)
            (R.intCast (sumCube n (fun x =>
              if isSub n x A && isSub n T x then negOnePow (weight n A - weight n x) else 0)))) := by
            refine sumCubeRing_congr R n _ _ (fun T => by rw [sumCubeRing_mul_left, sumCubeRing_intCast])
      _ = sumCubeRing R n (fun T => if (∀ i, T i = A i) then c T else R.zero) := by
            refine sumCubeRing_congr R n _ _ (fun T => ?_)
            by_cases hTA : isSub n T A = true
            · rw [sumCube_mobius_cancel n A T hTA]
              by_cases heq : ∀ i, T i = A i
              · simp [heq, R.intCast_one, R.mul_comm (c T), R.one_mul]
              · simp [heq, R.intCast_zero, ring_mul_zero]
            · have hne : ¬(∀ i, T i = A i) := fun h => hTA (by
                have : T = A := funext h; rw [this]; exact isSub_refl n A)
              have hzero : sumCube n (fun x =>
                  if isSub n x A && isSub n T x then negOnePow (weight n A - weight n x) else 0) = 0 := by
                rw [sumCube_congr n _ (fun _ => 0) (fun x => by
                  by_cases h1 : isSub n x A = true
                  · by_cases h2 : isSub n T x = true
                    · exact False.elim (hTA (isSub_trans n T x A h2 h1))
                    · simp [h2]
                  · simp [h1]), sumCube_zero]
              rw [hzero, R.intCast_zero, ring_mul_zero, ite_eq_right hne]
      _ = c A := sumCubeRing_point R n A c
  rw [hc_deg A hA, ← R.intCast_zero] at hcast
  exact R.intCast_inj _ _ hcast

/-! ### Scaled integer Walsh coefficients, Parseval, and L1 budget -/

def walshInt (n d : Nat) (f : BoolFun n) (S : Fin n → Bool) : Int :=
  sumCube n (fun T =>
    if isSub n S T && weight n T ≤ d then
      mobiusCoeff n f T * (2 ^ (d - weight n T) : Int) * negOnePow (weight n S)
    else 0)

theorem walshInt_eq_zero_of_gt {n d : Nat} {f : BoolFun n} {S : Fin n → Bool}
    (hS : weight n S > d) : walshInt n d f S = 0 := by
  unfold walshInt
  rw [sumCube_congr n _ (fun _ => 0) (fun T => by
    by_cases h1 : isSub n S T = true
    · have hle := isSub_le_weight n S T h1
      have hgt : ¬(weight n T ≤ d) := by omega
      simp [h1, hgt]
    · simp [h1]), sumCube_zero]

theorem walsh_expansion {n d : Nat} {f : BoolFun n} (hdeg : HasMobiusDegLe f d) (x : Fin n → Bool) :
    (2 ^ d : Int) * boolInt (f x) = sumCube n (fun S => walshInt n d f S * chi n S x) := by
  have hrhs : sumCube n (fun S => walshInt n d f S * chi n S x) =
      sumCube n (fun T =>
        if weight n T ≤ d then
          mobiusCoeff n f T * (2 ^ (d - weight n T) : Int) *
            sumCube n (fun S => if isSub n S T then negOnePow (weight n S) * chi n S x else 0)
        else 0) := by
    calc sumCube n (fun S => walshInt n d f S * chi n S x)
        = sumCube n (fun S => sumCube n (fun T =>
            (if isSub n S T && weight n T ≤ d then
              mobiusCoeff n f T * (2 ^ (d - weight n T) : Int) * negOnePow (weight n S) else 0) * chi n S x)) := by
            refine sumCube_congr n _ _ (fun S => by rw [walshInt, sumCube_mul_right])
      _ = sumCube n (fun T => sumCube n (fun S =>
            (if isSub n S T && weight n T ≤ d then
              mobiusCoeff n f T * (2 ^ (d - weight n T) : Int) * negOnePow (weight n S) else 0) * chi n S x)) :=
            sumCube_comm n _
      _ = sumCube n (fun T =>
            if weight n T ≤ d then
              mobiusCoeff n f T * (2 ^ (d - weight n T) : Int) *
                sumCube n (fun S => if isSub n S T then negOnePow (weight n S) * chi n S x else 0)
            else 0) := by
            refine sumCube_congr n _ _ (fun T => ?_)
            by_cases ht : weight n T ≤ d
            · simp only [ht, ite_true, ← sumCube_mul_left]
              refine sumCube_congr n _ _ (fun S => ?_)
              by_cases hs : isSub n S T = true <;> simp [hs, Int.mul_assoc]
            · simp only [ht, ite_false]
              rw [sumCube_congr n _ (fun _ => 0) (fun S => by simp), sumCube_zero]
  rw [hrhs, mobius_inversion n f x, ← sumCube_mul_left]
  refine sumCube_congr n _ _ (fun T => ?_)
  by_cases ht : weight n T ≤ d
  · simp only [ht, ite_true]
    rw [sumCube_sub_is_monomial n T x]
    have hpow : (2 ^ (d - weight n T) : Int) * (2 ^ weight n T : Int) = (2 ^ d : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    calc (2 ^ d : Int) * (mobiusCoeff n f T * monomial n T x)
        = mobiusCoeff n f T * ((2 ^ (d - weight n T) : Int) * (2 ^ weight n T : Int)) * monomial n T x := by
            rw [hpow, Int.mul_comm (2 ^ d : Int), Int.mul_assoc, Int.mul_comm (monomial n T x), ← Int.mul_assoc]
      _ = mobiusCoeff n f T * (2 ^ (d - weight n T) : Int) * ((2 ^ weight n T : Int) * monomial n T x) := by
            simp only [Int.mul_assoc]
  · simp only [ht, ite_false]
    rw [hdeg T (by omega)]; simp

theorem sumCube_walsh_mean {n d : Nat} {f : BoolFun n} (hdeg : HasMobiusDegLe f d) :
    sumCube n (fun x => (2 ^ d : Int) * boolInt (f x)) =
    (2 ^ n : Int) * walshInt n d f (zeroVec n) := by
  let w := walshInt n d f
  calc sumCube n (fun x => (2 ^ d : Int) * boolInt (f x))
      = sumCube n (fun x => sumCube n (fun S => w S * chi n S x)) :=
          sumCube_congr n _ _ (fun x => walsh_expansion hdeg x)
    _ = sumCube n (fun S => sumCube n (fun x => w S * chi n S x)) := sumCube_comm n _
    _ = sumCube n (fun S => if (∀ i, S i = zeroVec n i) then (2 ^ n : Int) * w S else 0) := by
          refine sumCube_congr n _ _ (fun S => ?_)
          rw [sumCube_mul_left]
          by_cases h : ∀ i, S i = zeroVec n i
          · have hSeq : S = zeroVec n := funext h
            rw [ite_eq_left h, hSeq]
            rw [sumCube_congr n _ (fun _ => 1) (chi_zero_vec n), sumCube_const, Int.mul_one, Int.mul_comm]
          · simp only [h, ite_false]
            rcases exists_ne_of_not_forall_bool h with ⟨i, hi⟩
            have htrue : S i = true := by cases hs : S i <;> simp_all [zeroVec]
            rw [sumCube_chi_eq_zero n S ⟨i, htrue⟩, Int.mul_zero]
    _ = (2 ^ n : Int) * w (zeroVec n) := sumCube_point n (zeroVec n) (fun S => (2 ^ n : Int) * w S)

theorem sumCube_walsh_sq_eq {n d : Nat} {f : BoolFun n} (hdeg : HasMobiusDegLe f d) :
    sumCube n (fun S => walshInt n d f S * walshInt n d f S) =
    (2 ^ d : Int) * walshInt n d f (zeroVec n) := by
  let w := walshInt n d f
  have hrhs : sumCube n (fun x => ((2 ^ d : Int) * boolInt (f x)) * ((2 ^ d : Int) * boolInt (f x))) =
      (2 ^ n : Int) * sumCube n (fun S => w S * w S) := by
    calc sumCube n (fun x => ((2 ^ d : Int) * boolInt (f x)) * ((2 ^ d : Int) * boolInt (f x)))
        = sumCube n (fun x => sumCube n (fun S => w S * chi n S x) * sumCube n (fun T => w T * chi n T x)) :=
            sumCube_congr n _ _ (fun x => by rw [walsh_expansion hdeg x])
      _ = sumCube n (fun x => sumCube n (fun S => sumCube n (fun T => (w S * w T) * (chi n S x * chi n T x)))) := by
            refine sumCube_congr n _ _ (fun x => ?_)
            rw [← sumCube_mul_right]
            refine sumCube_congr n _ _ (fun S => ?_)
            rw [← sumCube_mul_left]
            refine sumCube_congr n _ _ (fun T => ?_)
            simp only [Int.mul_assoc]
            congr 1; rw [Int.mul_left_comm (chi n S x)]
      _ = sumCube n (fun S => sumCube n (fun x => sumCube n (fun T => (w S * w T) * (chi n S x * chi n T x)))) :=
            sumCube_comm n _
      _ = sumCube n (fun S => sumCube n (fun T => (w S * w T) * sumCube n (fun x => chi n S x * chi n T x))) := by
            refine sumCube_congr n _ _ (fun S => ?_)
            rw [sumCube_comm n _]
            refine sumCube_congr n _ _ (fun T => by rw [sumCube_mul_left])
      _ = sumCube n (fun S => (2 ^ n : Int) * (w S * w S)) := by
            refine sumCube_congr n _ _ (fun S => ?_)
            rw [sumCube_congr n _ (fun T => if (∀ i, T i = S i) then (2 ^ n : Int) * (w S * w T) else 0) (fun T => by
              rw [sumCube_chi_orthog n S T]
              by_cases h : ∀ i, T i = S i
              · have h' : ∀ i, S i = T i := fun i => (h i).symm
                rw [ite_eq_left h, ite_eq_left h']; exact Int.mul_comm _ _
              · have h' : ¬(∀ i, S i = T i) := fun hc => h (fun i => (hc i).symm)
                rw [ite_eq_right h, ite_eq_right h', Int.mul_zero])]
            exact sumCube_point n S (fun T => (2 ^ n : Int) * (w S * w T))
      _ = (2 ^ n : Int) * sumCube n (fun S => w S * w S) := sumCube_mul_left n _ _
  have hlhs : sumCube n (fun x => ((2 ^ d : Int) * boolInt (f x)) * ((2 ^ d : Int) * boolInt (f x))) =
      (2 ^ n : Int) * ((2 ^ d : Int) * w (zeroVec n)) := by
    have hbool : ∀ x, ((2 ^ d : Int) * boolInt (f x)) * ((2 ^ d : Int) * boolInt (f x)) =
        (2 ^ d : Int) * ((2 ^ d : Int) * boolInt (f x)) := by
      intro x; cases f x <;> simp [boolInt]
    rw [sumCube_congr n _ _ hbool, sumCube_mul_left, sumCube_walsh_mean hdeg, Int.mul_left_comm]
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (int_two_pow_pos n)) (hrhs.symm.trans hlhs)

theorem weight_eq_zero_iff (n : Nat) (S : Fin n → Bool) :
    weight n S = 0 ↔ ∀ i, S i = zeroVec n i := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    simp only [weight, zeroVec]
    constructor
    · intro h i
      have h0 : S 0 = false := by cases hs : S 0 <;> simp_all
      have h1 : weight n (vtail S) = 0 := by cases hs : S 0 <;> simp_all
      exact Fin.cases h0 (fun j => (ih (vtail S)).mp h1 j) i
    · intro h
      have h0 : S 0 = false := h 0
      have h1 : weight n (vtail S) = 0 := (ih (vtail S)).mpr (fun j => h j.succ)
      simp [h0, h1]

theorem walsh_l1_budget {n d : Nat} {f : BoolFun n} (hd : 1 ≤ d) (hdeg : HasMobiusDegLe f d) :
    sumCube n (fun S => if weight n S > 0 then ((walshInt n d f S).natAbs : Int) else 0) ≤
    (2 ^ (2 * d - 2) : Int) := by
  let w := walshInt n d f
  have hsplit_sq : sumCube n (fun S => w S * w S) =
      w (zeroVec n) * w (zeroVec n) + sumCube n (fun S => if weight n S > 0 then w S * w S else 0) := by
    have hpt : sumCube n (fun S => if weight n S = 0 then w S * w S else 0) =
        w (zeroVec n) * w (zeroVec n) := by
      rw [sumCube_congr n _ (fun S => if (∀ i, S i = zeroVec n i) then w S * w S else 0) (fun S => by
        by_cases h : ∀ i, S i = zeroVec n i
        · simp [h, (weight_eq_zero_iff n S).mpr h]
        · have hne : weight n S ≠ 0 := fun h0 => h ((weight_eq_zero_iff n S).mp h0)
          simp [h, hne])]
      exact sumCube_point n (zeroVec n) (fun S => w S * w S)
    rw [← hpt, ← sumCube_add]
    refine sumCube_congr n _ _ (fun S => ?_)
    by_cases h0 : weight n S = 0
    · simp [h0]
    · have hgt : weight n S > 0 := by omega
      simp [h0, hgt]
  have hsq_eq : sumCube n (fun S => if weight n S > 0 then w S * w S else 0) =
      w (zeroVec n) * ((2 ^ d : Int) - w (zeroVec n)) := by
    have hp : sumCube n (fun S => w S * w S) = (2 ^ d : Int) * w (zeroVec n) :=
      sumCube_walsh_sq_eq hdeg
    rw [hsplit_sq, Int.mul_comm (2 ^ d : Int)] at hp
    rw [Int.mul_sub]
    omega
  have ham : 4 * (w (zeroVec n) * ((2 ^ d : Int) - w (zeroVec n))) ≤ (2 ^ d : Int) * (2 ^ d : Int) := by
    have hnn : 0 ≤ (2 * w (zeroVec n) - (2 ^ d : Int)) * (2 * w (zeroVec n) - (2 ^ d : Int)) := by
      cases z : (2 * w (zeroVec n) - (2 ^ d : Int)) with
      | ofNat m => exact Int.natCast_nonneg (m * m)
      | negSucc m =>
        change 0 ≤ -((m + 1 : Nat) : Int) * -((m + 1 : Nat) : Int)
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        exact Int.natCast_nonneg ((m + 1) * (m + 1))
    let a := w (zeroVec n)
    let B := (2 ^ d : Int)
    have hid : (2 * a - B) * (2 * a - B) = B * B - 4 * (a * (B - a)) := by
      simp only [Int.sub_mul, Int.mul_sub]
      rw [show (2 * a) * (2 * a) = 4 * (a * a) by
            rw [Int.mul_assoc 2 a, Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2]; rfl]
      rw [show (2 * a) * B = 2 * (a * B) by rw [Int.mul_assoc]]
      rw [show B * (2 * a) = 2 * (a * B) by rw [Int.mul_comm B, Int.mul_assoc]]
      omega
    change 0 ≤ (2 * a - B) * (2 * a - B) at hnn
    rw [hid] at hnn
    change 4 * (a * (B - a)) ≤ B * B
    omega
  have hpow4 : (2 ^ d : Int) * (2 ^ d : Int) = 4 * (2 ^ (2 * d - 2) : Int) := by
    have heq : 2 * d = 2 + (2 * d - 2) := by omega
    rw [← Int.pow_add, show d + d = 2 + (2 * d - 2) by omega, Int.pow_add]
    rfl
  have hnonempty_sq : sumCube n (fun S => if weight n S > 0 then w S * w S else 0) ≤ (2 ^ (2 * d - 2) : Int) := by
    rw [hsq_eq]; rw [hpow4] at ham; omega
  exact Int.le_trans
    (sumCube_le n _ _ (fun S => by
      by_cases h : weight n S > 0
      · simp only [h, ite_true]; exact int_natAbs_le_sq (w S)
      · simp only [h, ite_false]; omega))
    hnonempty_sq

end TrackQ.WalshCore