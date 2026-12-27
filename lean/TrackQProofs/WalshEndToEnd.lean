/-
Pure-kernel Lean 4.37.1 end-to-end formalization (zero Mathlib, zero sorry,
zero custom axioms, zero native_decide) of Theorem 3.1 and Corollary 3.2:
  For ANY characteristic-0 commutative ring R (including ℝ, ℚ, ℤ), ANY arity m,
  and ANY Boolean function f : (Fin m → Bool) → Bool of multilinear degree ≤ d
  over R (HasDegLeOver R f d):
    - no m-input function admits n pairwise-disjoint sensitive blocks (bs(f) ≤ n - 1),
    - hence sensitivityAt f x ≤ B_d for every x : Fin m → Bool,
  for:
    B_4 = 9 (exact, with NAE_3 ∘ NAE_3 witness of deg = 4 and s(0^9) = 9),
    B_5 ≤ 14, B_6 ≤ 20, B_7 ≤ 26, B_8 ≤ 34, B_9 ≤ 42, B_10 ≤ 52.
-/
import TrackQProofs.Common
import TrackQProofs.Soundness
import TrackQProofs.Capacity
import TrackQProofs.WalshCore

namespace TrackQ.WalshEndToEnd

open TrackQ
open TrackQ.Soundness
open TrackQ.WalshCore

/-! ### 1. Binomial coefficients, Hamming layers, and Krawtchouk identity -/

def choosePascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choosePascal n k + choosePascal n (k + 1)

theorem choosePascal_gt_zero (n k : Nat) (h : k > n) : choosePascal n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => simp only [choosePascal, ih k' (by omega), ih (k' + 1) (by omega)]

theorem choosePascal_self (n : Nat) : choosePascal n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choosePascal, ih, choosePascal_gt_zero n (n + 1) (by omega)]

theorem choosePascal_symm (n k : Nat) (h : k ≤ n) : choosePascal n (n - k) = choosePascal n k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega]
  | succ n ih =>
    cases k with
    | zero => simp [choosePascal_self, choosePascal]
    | succ k' =>
      by_cases hlast : k' = n
      · subst hlast
        simp only [Nat.sub_self, choosePascal, choosePascal_self, choosePascal_gt_zero _ _ (by omega : k' + 1 > k')]
      · have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [hsub, choosePascal, show n - (k' + 1) + 1 = n - k' by omega,
            ih (k' + 1) (by omega), ih k' (by omega), choosePascal, Nat.add_comm]

theorem choosePascal_mul_succ (n k : Nat) :
    (k + 1) * choosePascal n (k + 1) = (n - k) * choosePascal n k := by
  induction n generalizing k with
  | zero => simp [choosePascal]
  | succ n ih =>
    cases k with
    | zero =>
      have h0 := ih 0
      simp only [choosePascal, Nat.zero_add, Nat.one_mul, Nat.sub_zero] at h0 ⊢
      omega
    | succ k' =>
      simp only [choosePascal]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      -- Goal: (k' + 2) * (C(n, k'+1) + C(n, k'+2)) = (n - k') * (C(n, k') + C(n, k'+1))
      have hL : (k' + 1 + 1) * (choosePascal n (k' + 1) + choosePascal n (k' + 1 + 1)) =
          (k' + 1) * choosePascal n (k' + 1) + choosePascal n (k' + 1) +
          (k' + 2) * choosePascal n (k' + 2) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      rw [hL, h1, h2, show n + 1 - (k' + 1) = n - k' by omega, Nat.mul_add]
      by_cases hle : k' + 1 ≤ n
      · rw [show n - k' = (n - (k' + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        omega
      · rw [show n - k' = 0 by omega, show n - (k' + 1) = 0 by omega,
            choosePascal_gt_zero n (k' + 1) (by omega)]
        try simp [choosePascal_gt_zero n (k' + 2) (by omega)]

theorem choosePascal_eq_fallPow_div (n k : Nat) (h : k ≤ n) :
    choosePascal n k * fact k = fallPow n k := by
  induction k with
  | zero => simp [choosePascal, fact, fallPow]
  | succ k ih =>
    simp only [fact, fallPow]
    calc choosePascal n (k + 1) * ((k + 1) * fact k)
        = ((k + 1) * choosePascal n (k + 1)) * fact k := by
            rw [← Nat.mul_assoc, Nat.mul_comm (choosePascal n (k + 1)) (k + 1)]
      _ = ((n - k) * choosePascal n k) * fact k := by rw [choosePascal_mul_succ]
      _ = (n - k) * (choosePascal n k * fact k) := Nat.mul_assoc _ _ _
      _ = (n - k) * fallPow n k := by rw [ih (by omega)]

theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k ih =>
    show 0 < (k + 1) * fact k
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem chooseFast_eq_choosePascal (n k : Nat) : chooseFast n k = choosePascal n k := by
  unfold chooseFast
  by_cases hgt : k > n
  · simp [hgt, choosePascal_gt_zero n k hgt]
  · simp only [hgt, ite_false]
    by_cases hmin : k ≤ n - k
    · rw [show min k (n - k) = k by omega, ← choosePascal_eq_fallPow_div n k (by omega),
          Nat.mul_div_cancel _ (fact_pos k)]
    · rw [show min k (n - k) = n - k by omega, ← choosePascal_eq_fallPow_div n (n - k) (by omega),
          Nat.mul_div_cancel _ (fact_pos (n - k)), choosePascal_symm n k (by omega)]

theorem choosePascal_one (n : Nat) : choosePascal n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choosePascal, ih]; omega

theorem choosePascal_pos (n k : Nat) (h : k ≤ n) : 0 < choosePascal n k := by
  have heq := choosePascal_eq_fallPow_div n k h
  have hfp : ∀ m, m ≤ n → 0 < fallPow n m := by
    intro m; induction m with
    | zero => intro _; exact Nat.succ_pos 0
    | succ m ihm => intro hm; simp [fallPow]; exact Nat.mul_pos (by omega) (ihm (by omega))
  have hpos := hfp k h
  rw [← heq] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-! ### 2. `sumLayer` and fold helpers -/

def sumLayer : (n k : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, 0, g => g (fun i => i.elim0)
  | 0, _ + 1, _ => 0
  | n + 1, 0, g => sumLayer n 0 (fun x => g (vcons false x))
  | n + 1, k + 1, g =>
      sumLayer n (k + 1) (fun x => g (vcons false x)) +
      sumLayer n k (fun x => g (vcons true x))

theorem sumLayer_congr (n k : Nat) (f g : (Fin n → Bool) → Int) (h : ∀ x, f x = g x) :
    sumLayer n k f = sumLayer n k g := by
  induction n generalizing k with
  | zero => cases k with | zero => exact h _ | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => exact ih 0 _ _ (fun x => h _)
    | succ k' => simp only [sumLayer, ih (k' + 1) _ _ (fun x => h _), ih k' _ _ (fun x => h _)]

theorem sumLayer_zero (n k : Nat) : sumLayer n k (fun _ => 0) = 0 := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [sumLayer, ih]

theorem sumLayer_add (n k : Nat) (f g : (Fin n → Bool) → Int) :
    sumLayer n k (fun x => f x + g x) = sumLayer n k f + sumLayer n k g := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLayer]
  | succ n ih => cases k <;> simp only [sumLayer, ih] <;> omega

theorem sumLayer_mul_left (n k : Nat) (c : Int) (f : (Fin n → Bool) → Int) :
    sumLayer n k (fun x => c * f x) = c * sumLayer n k f := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLayer]
  | succ n ih => cases k <;> simp only [sumLayer, ih, Int.mul_add]

theorem sumLayer_le (n k : Nat) (f g : (Fin n → Bool) → Int) (h : ∀ x, f x ≤ g x) :
    sumLayer n k f ≤ sumLayer n k g := by
  induction n generalizing k with
  | zero => cases k with | zero => exact h _ | succ _ => exact Int.le_refl 0
  | succ n ih =>
    cases k with
    | zero => exact ih 0 _ _ (fun x => h _)
    | succ k' => exact Int.add_le_add (ih (k' + 1) _ _ (fun x => h _)) (ih k' _ _ (fun x => h _))

theorem sumLayer_const (n k : Nat) (c : Int) :
    sumLayer n k (fun _ => c) = (choosePascal n k : Int) * c := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLayer, choosePascal]
  | succ n ih =>
    cases k with
    | zero => simp [sumLayer, choosePascal, ih]
    | succ k' =>
      simp only [sumLayer, choosePascal, Int.natCast_add, Int.add_mul, ih (k' + 1), ih k', Int.add_comm]

theorem sumLayer_zero_eq (n : Nat) (u : (Fin n → Bool) → Int) :
    sumLayer n 0 u = u (zeroVec n) := by
  induction n with
  | zero => simp [sumLayer]; exact congrArg u (funext (fun i => i.elim0))
  | succ n ih =>
    simp only [sumLayer]; rw [ih]
    exact congrArg u (funext (Fin.cases rfl (fun _ => rfl)))

theorem sumLayer_abs_le (n k : Nat) (f : (Fin n → Bool) → Int) :
    ((sumLayer n k f).natAbs : Int) ≤ sumLayer n k (fun x => ((f x).natAbs : Int)) := by
  have h1 : sumLayer n k f ≤ sumLayer n k (fun x => ((f x).natAbs : Int)) :=
    sumLayer_le n k _ _ (fun x => Int.le_natAbs)
  have h2 : -sumLayer n k f ≤ sumLayer n k (fun x => ((f x).natAbs : Int)) := by
    have hneg : -sumLayer n k f = sumLayer n k (fun x => -f x) := by
      have hm := sumLayer_mul_left n k (-1) f
      rw [← Int.neg_one_mul (sumLayer n k f), ← hm]
      exact sumLayer_congr n k _ _ (fun x => by rw [Int.neg_one_mul])
    rw [hneg]
    exact sumLayer_le n k _ _ (fun x => by omega)
  omega

theorem sumLayer_comm_cube (n k : Nat) (f : (Fin n → Bool) → (Fin n → Bool) → Int) :
    sumLayer n k (fun x => sumCube n (fun S => f x S)) =
    sumCube n (fun S => sumLayer n k (fun x => f x S)) := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLayer, sumCube]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [sumLayer, sumCube]
      rw [sumLayer_add,
          ih 0 (fun x S => f (vcons false x) (vcons false S)),
          ih 0 (fun x S => f (vcons false x) (vcons true S))]
    | succ k' =>
      simp only [sumLayer, sumCube]
      rw [sumLayer_add, sumLayer_add,
          ih (k' + 1) (fun x S => f (vcons false x) (vcons false S)),
          ih (k' + 1) (fun x S => f (vcons false x) (vcons true S)),
          ih k' (fun x S => f (vcons true x) (vcons false S)),
          ih k' (fun x S => f (vcons true x) (vcons true S)),
          sumCube_add, sumCube_add]
      omega

theorem fold_range_add (r : Nat) (u v : Nat → Int) :
    (List.range r).foldl (fun acc i => acc + u i) 0 +
    (List.range r).foldl (fun acc i => acc + v i) 0 =
    (List.range r).foldl (fun acc i => acc + (u i + v i)) 0 := by
  induction r with
  | zero => simp
  | succ r ihr =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihr]
    omega

theorem fold_range_sub (r : Nat) (u v : Nat → Int) :
    (List.range r).foldl (fun acc i => acc + u i) 0 -
    (List.range r).foldl (fun acc i => acc + v i) 0 =
    (List.range r).foldl (fun acc i => acc + (u i - v i)) 0 := by
  induction r with
  | zero => simp
  | succ r ihr =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihr]
    omega

theorem fold_range_mul_left (r : Nat) (a : Int) (u : Nat → Int) :
    a * (List.range r).foldl (fun acc i => acc + u i) 0 =
    (List.range r).foldl (fun acc i => acc + a * u i) 0 := by
  induction r with
  | zero => simp
  | succ r ihr =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Int.mul_add, ihr]

theorem fold_range_congr (r : Nat) (u v : Nat → Int) (h : ∀ i, i < r → u i = v i) :
    (List.range r).foldl (fun acc i => acc + u i) 0 =
    (List.range r).foldl (fun acc i => acc + v i) 0 := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ihr (fun i hi => h i (by omega)), h r (by omega)]

theorem fold_range_split_zero (r : Nat) (u : Nat → Int) :
    (List.range (r + 1)).foldl (fun acc i => acc + u i) 0 =
    u 0 + (List.range r).foldl (fun acc i => acc + u (i + 1)) 0 := by
  have hshift : ∀ (l : List Nat) (a : Int) (v : Nat → Int),
      l.foldl (fun acc i => acc + v i) a = a + l.foldl (fun acc i => acc + v i) 0 := by
    intro l; induction l with
    | nil => intro a _; simp
    | cons x xs ihs =>
      intro a v; simp only [List.foldl_cons]
      rw [ihs (a + v x) v, ihs (0 + v x) v]; omega
  induction r with
  | zero => simp
  | succ r ihr =>
    have h1 := List.range_succ (n := r + 1)
    have h2 := List.range_succ (n := r)
    rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr,
        h2, List.foldl_append, List.foldl_cons, List.foldl_nil]
    omega

theorem fold_range_le_sum (r : Nat) (u v : Nat → Int) (h : ∀ i, i < r → u i ≤ v i) :
    (List.range r).foldl (fun acc i => acc + u i) 0 ≤
    (List.range r).foldl (fun acc i => acc + v i) 0 := by
  induction r with
  | zero => simp
  | succ r ihr =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact Int.add_le_add (ihr (fun i hi => h i (by omega))) (h r (by omega))

theorem sumCube_eq_sum_layer_single (n k : Nat) (u : (Fin n → Bool) → Int) :
    sumCube n (fun S => if weight n S = k then u S else 0) = sumLayer n k u := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumCube, sumLayer, weight]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [sumCube, sumLayer, weight, vcons_zero, vtail_vcons, Bool.false_eq_true,
        ite_false, ite_true, Nat.zero_add]
      have h0 := ih 0 (fun S => u (vcons false S))
      have h1 : sumCube n (fun S => if 1 + weight n S = 0 then u (vcons true S) else 0) = 0 := by
        rw [sumCube_congr n _ (fun _ => 0) (fun S => by rw [ite_eq_right (by omega)]), sumCube_zero]
      rw [h0, h1, Int.add_zero]
    | succ k' =>
      simp only [sumCube, sumLayer, weight, vcons_zero, vtail_vcons, Bool.false_eq_true,
        ite_false, ite_true, Nat.zero_add]
      have h0 := ih (k' + 1) (fun S => u (vcons false S))
      have h1 : sumCube n (fun S => if 1 + weight n S = k' + 1 then u (vcons true S) else 0) =
          sumLayer n k' (fun S => u (vcons true S)) := by
        rw [← ih k' (fun S => u (vcons true S))]
        refine sumCube_congr n _ _ (fun S => ?_)
        have heq : (1 + weight n S = k' + 1) ↔ (weight n S = k') := by omega
        simp only [heq]
      rw [h0, h1]

theorem weight_le (n : Nat) (S : Fin n → Bool) : weight n S ≤ n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [weight]
    have := ih (vtail S)
    cases S 0 <;> simp <;> omega

theorem sumLayer_gt_zero (n k : Nat) (u : (Fin n → Bool) → Int) (hk : k > n) :
    sumLayer n k u = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => simp [sumLayer, ih (k' + 1) _ (by omega), ih k' _ (by omega)]

theorem sumCube_eq_sum_layers_of_deg (n d : Nat) (f : (Fin n → Bool) → Int)
    (hdeg : ∀ S, weight n S > d → f S = 0) :
    sumCube n f = (List.range (d + 1)).foldl (fun acc k => acc + sumLayer n k f) 0 := by
  have hle_sum : ∀ r,
      sumCube n (fun S => if weight n S ≤ r then f S else 0) =
      (List.range (r + 1)).foldl (fun acc k => acc + sumLayer n k f) 0 := by
    intro r
    induction r with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
        Int.zero_add, ← sumCube_eq_sum_layer_single n 0 f]
      refine sumCube_congr n _ _ (fun S => ?_)
      have : (weight n S ≤ 0) ↔ (weight n S = 0) := by omega
      by_cases hw : weight n S = 0 <;> simp [this, hw]
    | succ r' ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ← ihr, ← sumCube_eq_sum_layer_single n (r' + 1) f, ← sumCube_add]
      refine sumCube_congr n _ _ (fun S => ?_)
      by_cases h1 : weight n S ≤ r'
      · simp [h1, show weight n S ≤ r' + 1 by omega, show weight n S ≠ r' + 1 by omega]
      · by_cases h2 : weight n S = r' + 1
        · simp [h2, show ¬(r' + 1 ≤ r') by omega]
        · simp [h1, h2, show ¬(weight n S ≤ r' + 1) by omega]
  rw [← hle_sum d]
  refine sumCube_congr n _ _ (fun S => ?_)
  by_cases hle : weight n S ≤ d
  · simp [hle]
  · simp [hle, hdeg S (by omega)]

theorem sumLayer_mul_weight (n j : Nat) (u : (Fin n → Bool) → Int) (c : Nat → Int) :
    sumLayer n j (fun S => u S * c (weight n S)) = sumLayer n j u * c j := by
  induction n generalizing j c with
  | zero => cases j <;> simp [sumLayer, weight]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [sumLayer, weight, vcons_zero, vtail_vcons, Bool.false_eq_true, ite_false, Nat.zero_add]
      exact ih 0 _ c
    | succ j' =>
      simp only [sumLayer, weight, vcons_zero, vtail_vcons, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
      rw [ih (j' + 1) _ c, ih j' _ (fun t => c (1 + t)),
          show c (1 + j') = c (j' + 1) by congr 1; omega, Int.add_mul]

/-! ### 3. Krawtchouk identity -/

def krawRec : Nat → Nat → Nat → Int
  | n, k, 0 => (choosePascal n k : Int)
  | 0, 0, _ + 1 => 1
  | 0, _ + 1, _ + 1 => 0
  | _ + 1, 0, _ + 1 => 1
  | n + 1, k + 1, j + 1 => krawRec n (k + 1) j - krawRec n k j

theorem krawRec_zero_k (n j : Nat) : krawRec n 0 j = 1 := by
  cases n <;> cases j <;> simp [krawRec, choosePascal]

theorem krawRec_pascal (n k j : Nat) (hj : j ≤ n) :
    krawRec n (k + 1) j + krawRec n k j = krawRec (n + 1) (k + 1) j := by
  induction n generalizing k j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    cases k <;> simp [krawRec, choosePascal]
  | succ n ih =>
    cases j with
    | zero => simp [krawRec, choosePascal]; omega
    | succ j' =>
      cases k with
      | zero =>
        simp only [krawRec, krawRec_zero_k]
        have h := ih 0 j' (by omega)
        simp only [krawRec_zero_k] at h
        omega
      | succ k' =>
        simp only [krawRec]
        have h1 := ih (k' + 1) j' (by omega)
        have h2 := ih k' j' (by omega)
        omega

theorem sumLayer_chi_eq_krawRec (n k : Nat) (S : Fin n → Bool) :
    sumLayer n k (chi n S) = krawRec n k (weight n S) := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLayer, chi, weight, krawRec, choosePascal]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [sumLayer, chi, vcons_zero, vtail_vcons, Bool.and_false, Bool.false_eq_true,
        ite_false, Int.one_mul, weight, ih 0 (vtail S), krawRec_zero_k]
    | succ k' =>
      simp only [sumLayer, chi, vcons_zero, vtail_vcons, Bool.and_false, Bool.and_true, weight]
      cases S 0
      · simp only [Bool.false_eq_true, ite_false, Int.one_mul, Nat.zero_add,
          ih (k' + 1) (vtail S), ih k' (vtail S)]
        exact krawRec_pascal n k' (weight n (vtail S)) (weight_le n (vtail S))
      · simp only [Bool.false_eq_true, ite_false, Int.one_mul, ite_true]
        have hneg : sumLayer n k' (fun x => (-1 : Int) * chi n (vtail S) x) =
            -sumLayer n k' (chi n (vtail S)) := by
          rw [sumLayer_mul_left, Int.neg_one_mul]
        rw [hneg, ih (k' + 1) (vtail S), ih k' (vtail S),
            show 1 + weight n (vtail S) = weight n (vtail S) + 1 by omega, krawRec]
        omega

def krawSum (a b c : Nat) : Int :=
  (List.range (c + 1)).foldl (fun acc i =>
    acc + if i ≤ b then negOnePow i * (choosePascal c i * choosePascal (a - c) (b - i) : Int) else 0) 0

theorem krawRec_eq_krawSum (n k j : Nat) (hj : j ≤ n) : krawRec n k j = krawSum n k j := by
  induction j generalizing n k with
  | zero => simp [krawRec, krawSum, choosePascal]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero =>
        rw [krawRec_zero_k]; unfold krawSum
        have hstep : ∀ r, (List.range (r + 1)).foldl (fun acc i =>
            acc + if i ≤ 0 then negOnePow i * (choosePascal (j + 1) i * choosePascal (n' + 1 - (j + 1)) (0 - i) : Int) else 0) 0 = 1 := by
          intro r; induction r with
          | zero => simp [choosePascal]
          | succ r ihr =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr]
            simp
        exact (hstep (j + 1)).symm
      | succ k' =>
        simp only [krawRec]
        rw [ih n' (k' + 1) (by omega), ih n' k' (by omega)]
        unfold krawSum
        have hsub : n' + 1 - (j + 1) = n' - j := by omega
        simp only [hsub]
        let t1 (i : Nat) : Int :=
          if i ≤ k' + 1 then negOnePow i * (choosePascal j i * choosePascal (n' - j) (k' + 1 - i) : Int) else 0
        let t2 (i : Nat) : Int :=
          if i == 0 then 0
          else if i ≤ k' + 1 then negOnePow i * (choosePascal j (i - 1) * choosePascal (n' - j) (k' + 1 - i) : Int)
          else 0
        have hpad : (List.range (j + 1)).foldl (fun acc i => acc + t1 i) 0 =
            (List.range (j + 2)).foldl (fun acc i => acc + t1 i) 0 := by
          rw [List.range_succ (n := j + 1), List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [t1, choosePascal_gt_zero j (j + 1) (by omega)]
        have hshift : (List.range (j + 2)).foldl (fun acc i => acc + t2 i) 0 =
            -(List.range (j + 1)).foldl (fun acc i =>
              acc + if i ≤ k' then negOnePow i * (choosePascal j i * choosePascal (n' - j) (k' - i) : Int) else 0) 0 := by
          rw [fold_range_split_zero (j + 1) t2]
          simp only [t2, beq_self_eq_true, ite_true, Int.zero_add]
          have hgen : ∀ r,
              (List.range r).foldl (fun acc i =>
                acc + (if i + 1 == 0 then 0
                  else if i + 1 ≤ k' + 1 then negOnePow (i + 1) * (choosePascal j i * choosePascal (n' - j) (k' + 1 - (i + 1)) : Int)
                  else 0)) 0 =
              -(List.range r).foldl (fun acc i =>
                acc + if i ≤ k' then negOnePow i * (choosePascal j i * choosePascal (n' - j) (k' - i) : Int) else 0) 0 := by
            intro r; induction r with
            | zero => simp
            | succ r ihr =>
              simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr]
              have hne0 : (r + 1 == 0) = false := by simp
              have hle : (r + 1 ≤ k' + 1) ↔ (r ≤ k') := by omega
              simp only [hne0, Bool.false_eq_true, ite_false, hle, show k' + 1 - (r + 1) = k' - r by omega, negOnePow_succ]
              by_cases hr : r ≤ k'
              · simp only [hr, ite_true, Int.neg_mul]; omega
              · simp only [hr, ite_false]; omega
          exact hgen (j + 1)
        have hsum : (List.range (j + 2)).foldl (fun acc i => acc + t1 i) 0 +
            (List.range (j + 2)).foldl (fun acc i => acc + t2 i) 0 =
            (List.range (j + 2)).foldl (fun acc i => acc + (t1 i + t2 i)) 0 :=
          fold_range_add (j + 2) t1 t2
        have hres : (List.range (j + 2)).foldl (fun acc i => acc + (t1 i + t2 i)) 0 =
            (List.range (j + 2)).foldl (fun acc i =>
              acc + if i ≤ k' + 1 then negOnePow i * (choosePascal (j + 1) i * choosePascal (n' - j) (k' + 1 - i) : Int) else 0) 0 := by
          refine fold_range_congr (j + 2) _ _ (fun i _ => ?_)
          cases i with
          | zero => simp [t1, t2, choosePascal]
          | succ i' =>
            simp only [t1, t2, show (i' + 1 == 0) = false by simp, Bool.false_eq_true, ite_false]
            by_cases hi : i' + 1 ≤ k' + 1
            · simp only [hi, ite_true, show i' + 1 - 1 = i' by omega, choosePascal,
                Int.natCast_add, Int.add_mul, Int.mul_add, Int.add_comm]
            · simp [hi]
        show (List.range (j + 1)).foldl (fun acc i => acc + t1 i) 0 -
             (List.range (j + 1)).foldl (fun acc i =>
               acc + if i ≤ k' then negOnePow i * (choosePascal j i * choosePascal (n' - j) (k' - i) : Int) else 0) 0 = _
        rw [hpad, ← hres, ← hsum, hshift]
        omega

theorem krawRec_eq_krawtchoukNum (n k j : Nat) (hj : j ≤ n) :
    krawRec n k j = krawtchoukNum n k j := by
  rw [krawRec_eq_krawSum n k j hj]
  unfold krawSum krawtchoukNum
  have h1 : ∀ r, r ≤ min j k + 1 →
      (List.range r).foldl (fun acc i =>
        acc + if i ≤ k then negOnePow i * (choosePascal j i * choosePascal (n - j) (k - i) : Int) else 0) 0 =
      (List.range r).foldl (fun acc i =>
        let term : Int := (chooseFast j i * chooseFast (n - j) (k - i) : Int)
        if i % 2 == 0 then acc + term else acc - term) 0 := by
    intro r hr; induction r with
    | zero => rfl
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ihr (by omega)]
      simp only [show r ≤ k by omega, ite_true, chooseFast_eq_choosePascal, negOnePow]
      by_cases he : r % 2 = 0
      · simp [he]
      · simp [show r % 2 ≠ 0 by omega]; omega
  rw [← h1 (min j k + 1) (Nat.le_refl _)]
  have htail : ∀ r, min j k + 1 ≤ r →
      (List.range r).foldl (fun acc i =>
        acc + if i ≤ k then negOnePow i * (choosePascal j i * choosePascal (n - j) (k - i) : Int) else 0) 0 =
      (List.range (min j k + 1)).foldl (fun acc i =>
        acc + if i ≤ k then negOnePow i * (choosePascal j i * choosePascal (n - j) (k - i) : Int) else 0) 0 := by
    intro r hr; induction r with
    | zero => omega
    | succ r ihr =>
      by_cases hle : min j k + 1 ≤ r
      · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr hle]
        by_cases hjk : j ≤ k
        · rw [choosePascal_gt_zero j r (by omega)]; simp
        · simp [show ¬(r ≤ k) by omega]
      · have : r = min j k := by omega
        subst this; rfl
  exact htail (j + 1) (by omega)

/-! ### 4. End-to-end full-sensitivity exclusion theorem -/

theorem sumLayer_one_eq (n : Nat) (u : (Fin n → Bool) → Int) :
    sumLayer n 1 u = (List.finRange n).foldl (fun acc i => acc + u (singleBit n i)) 0 := by
  induction n with
  | zero => simp [sumLayer, List.finRange]
  | succ n ih =>
    simp only [sumLayer, ih, sumLayer_zero_eq, List.finRange_succ, List.foldl_cons]
    have h0eq : vcons true (zeroVec n) = singleBit (n + 1) 0 :=
      funext (Fin.cases (by simp [singleBit]) (fun j => by simp [singleBit, zeroVec, Fin.succ_ne_zero]))
    rw [h0eq]
    have hshift : ∀ (xs : List (Fin n)) (acc : Int),
        xs.foldl (fun a i => a + u (vcons false (singleBit n i))) acc =
        (xs.map Fin.succ).foldl (fun a j => a + u (singleBit (n + 1) j)) acc := by
      intro xs; induction xs with
      | nil => intro acc; rfl
      | cons i rest ihr =>
        intro acc; simp only [List.map_cons, List.foldl_cons]
        have hseq : vcons false (singleBit n i) = singleBit (n + 1) i.succ := by
          funext k
          refine Fin.cases (by simp [singleBit, (Fin.succ_ne_zero i).symm]) (fun l => by
            simp only [vcons_succ, singleBit]
            by_cases h : l = i
            · subst h; simp
            · simp [h, show l.succ ≠ i.succ from fun e => h (Fin.succ_inj.mp e)]) k
        rw [hseq, ihr]
    have hinit : ∀ (xs : List (Fin (n + 1))) (a b : Int),
        xs.foldl (fun acc j => acc + u (singleBit (n + 1) j)) (a + b) =
        a + xs.foldl (fun acc j => acc + u (singleBit (n + 1) j)) b := by
      intro xs; induction xs with
      | nil => intro a b; rfl
      | cons j rest ihr =>
        intro a b; simp only [List.foldl_cons]
        rw [show a + b + u (singleBit (n + 1) j) = a + (b + u (singleBit (n + 1) j)) by omega, ihr]
    rw [hshift, show (0 : Int) + u (singleBit (n + 1) 0) = u (singleBit (n + 1) 0) + 0 by omega,
        hinit, Int.add_comm]

theorem no_full_sensitive_of_walsh_capacity
    (d n : Nat) (weights : List (Nat × Int))
    (hd : 1 ≤ d) (hdn : d ≤ n)
    (hw_bounds : weights.all (fun (k, _) => 1 ≤ k && k ≤ n) = true)
    (hcert : checkWalshCapacity d n weights = true)
    (g : BoolFun n) (hdeg : HasMobiusDegLe g d)
    (hg0 : g (zeroVec n) = false)
    (hg1 : ∀ i : Fin n, g (singleBit n i) = true) : False := by
  let w := walshInt n d g
  let W (j : Nat) : Int := sumLayer n j w
  have hlayer_id : ∀ k, (2 ^ d : Int) * sumLayer n k (fun x => boolInt (g x)) =
      (List.range (d + 1)).foldl (fun acc j => acc + W j * krawtchoukNum n k j) 0 := by
    intro k
    calc (2 ^ d : Int) * sumLayer n k (fun x => boolInt (g x))
        = sumLayer n k (fun x => (2 ^ d : Int) * boolInt (g x)) := (sumLayer_mul_left n k _ _).symm
      _ = sumLayer n k (fun x => sumCube n (fun S => w S * chi n S x)) :=
            sumLayer_congr n k _ _ (fun x => walsh_expansion hdeg x)
      _ = sumCube n (fun S => sumLayer n k (fun x => w S * chi n S x)) := sumLayer_comm_cube n k _
      _ = sumCube n (fun S => w S * krawRec n k (weight n S)) :=
            sumCube_congr n _ _ (fun S => by rw [sumLayer_mul_left, sumLayer_chi_eq_krawRec])
      _ = (List.range (d + 1)).foldl (fun acc j => acc + sumLayer n j (fun S => w S * krawRec n k (weight n S))) 0 :=
            sumCube_eq_sum_layers_of_deg n d _ (fun S hS => by dsimp only [w]; rw [walshInt_eq_zero_of_gt hS]; simp)
      _ = (List.range (d + 1)).foldl (fun acc j => acc + W j * krawtchoukNum n k j) 0 :=
            fold_range_congr (d + 1) _ _ (fun j hj => by
              rw [sumLayer_mul_weight, krawRec_eq_krawtchoukNum n k j (by omega)])
  have hlayer0 : sumLayer n 0 (fun x => boolInt (g x)) = 0 := by
    rw [sumLayer_zero_eq, hg0]; rfl
  have hlayer1 : sumLayer n 1 (fun x => boolInt (g x)) = (n : Int) := by
    rw [sumLayer_one_eq]
    have hall : ∀ (xs : List (Fin n)) (acc : Int),
        xs.foldl (fun a i => a + boolInt (g (singleBit n i))) acc = acc + (xs.length : Int) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons i rest ihr =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        rw [ihr, hg1 i]; simp [boolInt]; omega
    rw [hall, List.length_finRange]; omega
  unfold checkWalshCapacity at hcert
  rcases (Bool.and_eq_true _ _).mp hcert with ⟨h12, hstrict_b⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨hDpos_b, hmu0_b⟩
  let D : Int := (weights.map (fun (k, _) => (chooseFast n k : Int))).foldl (fun acc x => acc * x) 1
  let w1 : Int := weights.foldl (fun acc (k, c) => if k == 1 then acc + c else acc) 0
  let mu (j : Nat) : Int :=
    weights.foldl (fun acc (k, c) =>
      acc + c * (krawtchoukNum n k j - (chooseFast n k : Int)) * (D / (chooseFast n k : Int))) 0
  let M : Int := (List.range d).foldl (fun acc j' => max acc ((mu (j' + 1)).natAbs : Int)) 0
  let negSum : Int := weights.foldl (fun acc (k, c) => if k != 1 && c < 0 then acc + c else acc) 0
  have hDpos : 0 < D := of_decide_eq_true hDpos_b
  have hmu0 : mu 0 = 0 := beq_iff_eq.mp hmu0_b
  have hstrict : (2 ^ d : Int) * (w1 + negSum) * D > (2 ^ (2 * d - 2) : Int) * M :=
    of_decide_eq_true hstrict_b
  have hdvd : ∀ (k : Nat) (c : Int), (k, c) ∈ weights → (chooseFast n k : Int) ∣ D := by
    intro k c hmem
    have hpull : ∀ (zs : List Int) (u v : Int),
        zs.foldl (fun acc x => acc * x) (u * v) = u * zs.foldl (fun acc x => acc * x) v := by
      intro zs; induction zs with
      | nil => intro _ _; rfl
      | cons t ts iht =>
        intro u v; simp only [List.foldl_cons]
        rw [show u * v * t = u * (v * t) by rw [Int.mul_assoc], iht]
    have hmul_dvd : ∀ (ys : List Int) (a z : Int), z ∈ ys → z ∣ ys.foldl (fun acc x => acc * x) a := by
      intro ys; induction ys with
      | nil => intro _ _ h; cases h
      | cons y rest ihy =>
        intro a z hz; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hz with rfl | hrest
        · rw [hpull rest a z, show rest.foldl (fun acc x => acc * x) z = z * rest.foldl (fun acc x => acc * x) 1 by
                  simpa using hpull rest z 1]
          exact ⟨a * rest.foldl (fun acc x => acc * x) 1, by
            rw [← Int.mul_assoc, Int.mul_comm a z, Int.mul_assoc]⟩
        · exact ihy (a * y) z hrest
    exact hmul_dvd _ 1 _ (List.mem_map.mpr ⟨(k, c), hmem, rfl⟩)
  have hkraw0 : ∀ j, krawtchoukNum n 0 j = 1 := by
    intro j; unfold krawtchoukNum; simp [chooseFast, fallPow, fact]
  have hsumW_eq0 : (List.range (d + 1)).foldl (fun acc j => acc + W j) 0 = 0 := by
    have h0 := hlayer_id 0
    rw [hlayer0, Int.mul_zero] at h0
    have hsame := fold_range_congr (d + 1)
      (fun j => W j * krawtchoukNum n 0 j) W (fun j _ => by rw [hkraw0, Int.mul_one])
    exact hsame.symm.trans h0.symm
  have hshift_fold : ∀ (ys : List (Nat × Int)) (a : Int) (fn : Int → Nat × Int → Int)
      (hlin : ∀ u v q, fn (u + v) q = u + fn v q),
      ys.foldl fn a = a + ys.foldl fn 0 := by
    intro ys; induction ys with
    | nil => intro a _ _; simp
    | cons q qs ihs =>
      intro a fn hlin; simp only [List.foldl_cons]
      rw [ihs (fn a q) fn hlin, ihs (fn 0 q) fn hlin]
      have : fn a q = a + fn 0 q := by simpa using hlin a 0 q
      rw [this]; omega
  have hpair_id : ∀ (k : Nat) (c : Int), (k, c) ∈ weights →
      (2 ^ d : Int) * (c * (sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int)))) =
      (List.range (d + 1)).foldl (fun acc j =>
        acc + W j * (c * (krawtchoukNum n k j - (chooseFast n k : Int)) * (D / (chooseFast n k : Int)))) 0 := by
    intro k c hmem
    have hdiv_eq : (chooseFast n k : Int) * (D / (chooseFast n k : Int)) = D :=
      Int.mul_ediv_cancel' (hdvd k c hmem)
    have hterm : (2 ^ d : Int) * (c * (sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int)))) =
        (c * (D / (chooseFast n k : Int))) * ((2 ^ d : Int) * sumLayer n k (fun x => boolInt (g x))) := by
      rw [Int.mul_left_comm (2 ^ d : Int) c, Int.mul_comm (sumLayer n k _) (D / _),
          Int.mul_left_comm (2 ^ d : Int) (D / _), ← Int.mul_assoc]
    rw [hterm, hlayer_id k, fold_range_mul_left]
    have hzero_sub : (List.range (d + 1)).foldl (fun acc j =>
        acc + W j * (c * (chooseFast n k : Int) * (D / (chooseFast n k : Int)))) 0 = 0 := by
      have hfact : (List.range (d + 1)).foldl (fun acc j =>
          acc + W j * (c * (chooseFast n k : Int) * (D / (chooseFast n k : Int)))) 0 =
          (c * D) * (List.range (d + 1)).foldl (fun acc j => acc + W j) 0 := by
        rw [fold_range_mul_left]
        refine fold_range_congr (d + 1) _ _ (fun j _ => by
          rw [Int.mul_assoc c, hdiv_eq, Int.mul_comm])
      rw [hfact, hsumW_eq0, Int.mul_zero]
    have hsub_zero : (List.range (d + 1)).foldl (fun acc j =>
        acc + c * (D / (chooseFast n k : Int)) * (W j * krawtchoukNum n k j)) 0 =
        (List.range (d + 1)).foldl (fun acc j =>
          acc + c * (D / (chooseFast n k : Int)) * (W j * krawtchoukNum n k j)) 0 -
        (List.range (d + 1)).foldl (fun acc j =>
          acc + W j * (c * (chooseFast n k : Int) * (D / (chooseFast n k : Int)))) 0 := by
      rw [hzero_sub, Int.sub_zero]
    rw [hsub_zero, fold_range_sub]
    refine fold_range_congr (d + 1) _ _ (fun j _ => ?_)
    have hdist : c * (krawtchoukNum n k j - (chooseFast n k : Int)) * (D / (chooseFast n k : Int)) =
        c * krawtchoukNum n k j * (D / (chooseFast n k : Int)) -
        c * (chooseFast n k : Int) * (D / (chooseFast n k : Int)) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [hdist, Int.mul_sub]
    have hterm1 : c * (D / (chooseFast n k : Int)) * (W j * krawtchoukNum n k j) =
        W j * (c * krawtchoukNum n k j * (D / (chooseFast n k : Int))) := by
      rw [Int.mul_comm (c * (D / _)) (W j * _), Int.mul_assoc (W j),
          Int.mul_left_comm (krawtchoukNum n k j) c (D / _), Int.mul_assoc c]
    rw [hterm1]
  have hterm_lb : ∀ (k : Nat) (c : Int), (k, c) ∈ weights →
      (if k == 1 then c else if c < 0 then c else 0) * D ≤
      c * (sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int))) := by
    intro k c hmem
    have hkb := List.all_eq_true.mp hw_bounds (k, c) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hkb
    have hck_pos : (0 : Int) < (chooseFast n k : Int) := by
      rw [chooseFast_eq_choosePascal]
      exact Int.natCast_pos.mpr (choosePascal_pos n k hkb.2)
    have hdiv_eq : (chooseFast n k : Int) * (D / (chooseFast n k : Int)) = D :=
      Int.mul_ediv_cancel' (hdvd k c hmem)
    have hq_nonneg : 0 ≤ D / (chooseFast n k : Int) := by
      by_cases hq : 0 ≤ D / (chooseFast n k : Int)
      · exact hq
      · have hnp := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hck_pos) (show D / (chooseFast n k : Int) ≤ 0 by omega)
        rw [hdiv_eq] at hnp
        exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hDpos hnp))
    by_cases hk1 : k == 1
    · have hk_eq : k = 1 := beq_iff_eq.mp hk1
      subst hk_eq
      simp only [hk1, ite_true]
      rw [hlayer1]
      have hn1 : (chooseFast n 1 : Int) = (n : Int) := by rw [chooseFast_eq_choosePascal, choosePascal_one]
      rw [← hn1, hdiv_eq]
      exact Int.le_refl _
    · simp only [ite_eq_right hk1]
      have h0 : 0 ≤ sumLayer n k (fun x => boolInt (g x)) := by
        rw [← sumLayer_zero n k]
        exact sumLayer_le n k _ _ (fun x => by cases g x <;> decide)
      have h1 : sumLayer n k (fun x => boolInt (g x)) ≤ (chooseFast n k : Int) := by
        rw [chooseFast_eq_choosePascal]
        have := sumLayer_le n k (fun x => boolInt (g x)) (fun _ => 1) (fun x => by cases g x <;> decide)
        rw [sumLayer_const, Int.mul_one] at this; exact this
      by_cases hcneg : c < 0
      · simp only [ite_eq_left hcneg]
        have hleD : sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int)) ≤ D :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 hq_nonneg) (Int.le_of_eq hdiv_eq)
        exact Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hcneg) hleD
      · simp only [ite_eq_right hcneg, Int.zero_mul]
        exact Int.mul_nonneg (by omega) (Int.mul_nonneg h0 hq_nonneg)
  have hmain_lb : (2 ^ d : Int) * (w1 + negSum) * D ≤
      (List.range d).foldl (fun acc j' => acc + W (j' + 1) * mu (j' + 1)) 0 := by
    have hsum_lb : ∀ (xs : List (Nat × Int)), (∀ p ∈ xs, p ∈ weights) →
        (xs.foldl (fun acc (k, c) => if k == 1 then acc + c else acc) 0 +
         xs.foldl (fun acc (k, c) => if k != 1 && c < 0 then acc + c else acc) 0) * D ≤
        xs.foldl (fun acc (k, c) => acc + c * (sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int)))) 0 := by
      intro xs hsub; induction xs with
      | nil => simp
      | cons p rest ihr =>
        rcases p with ⟨k, c⟩
        have hhead := hterm_lb k c (hsub (k, c) (List.mem_cons_self ..))
        have htail := ihr (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        simp only [List.foldl_cons]
        rw [hshift_fold rest _ (fun acc (k', c') => if k' == 1 then acc + c' else acc)
              (fun u v (k', c') => by dsimp only; by_cases h : k' == 1 <;> simp [h] <;> omega),
            hshift_fold rest _ (fun acc (k', c') => if k' != 1 && c' < 0 then acc + c' else acc)
              (fun u v (k', c') => by dsimp only; by_cases h : (k' != 1 && c' < 0) = true <;> simp [h] <;> omega),
            hshift_fold rest _ (fun acc (k', c') => acc + c' * (sumLayer n k' (fun x => boolInt (g x)) * (D / (chooseFast n k' : Int))))
              (fun _ _ (k', c') => by dsimp only; omega)]
        dsimp only at htail ⊢
        rw [Int.add_mul] at htail
        by_cases hk1 : k == 1
        · have hk_eq : k = 1 := beq_iff_eq.mp hk1
          subst hk_eq
          rw [ite_eq_left hk1] at hhead
          simp only [hk1, ite_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, Int.zero_add]
          rw [Int.add_mul, Int.add_mul]; omega
        · have hkne : (k != 1) = true := bne_iff_ne.mpr (fun e => hk1 (beq_iff_eq.mpr e))
          by_cases hcneg : c < 0
          · rw [ite_eq_right hk1, ite_eq_left hcneg] at hhead
            rw [ite_eq_right hk1, hkne, Bool.true_and, ite_eq_left (decide_eq_true hcneg), Int.zero_add, Int.zero_add]
            rw [Int.add_mul, Int.add_mul]; omega
          · rw [ite_eq_right hk1, ite_eq_right hcneg, Int.zero_mul] at hhead
            rw [ite_eq_right hk1, decide_eq_false hcneg, Bool.and_false, ite_eq_right Bool.false_ne_true, Int.zero_add, Int.zero_add]
            rw [Int.add_mul]; omega
    have hlhs := Int.mul_le_mul_of_nonneg_left (hsum_lb weights (fun _ h => h)) (Int.le_of_lt (int_two_pow_pos d))
    rw [← Int.mul_assoc] at hlhs
    have hrhs_eq : (2 ^ d : Int) * weights.foldl (fun acc (k, c) =>
        acc + c * (sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int)))) 0 =
        (List.range (d + 1)).foldl (fun acc j => acc + W j * mu j) 0 := by
      have hgen : ∀ (xs : List (Nat × Int)), (∀ p ∈ xs, p ∈ weights) →
          (2 ^ d : Int) * xs.foldl (fun acc (k, c) =>
            acc + c * (sumLayer n k (fun x => boolInt (g x)) * (D / (chooseFast n k : Int)))) 0 =
          (List.range (d + 1)).foldl (fun acc j =>
            acc + W j * xs.foldl (fun a (k, c) =>
              a + c * (krawtchoukNum n k j - (chooseFast n k : Int)) * (D / (chooseFast n k : Int))) 0) 0 := by
        intro xs hsub; induction xs with
        | nil =>
          simp only [List.foldl_nil, Int.mul_zero]
          have : ∀ r, (List.range r).foldl (fun acc _ => acc + (0 : Int)) 0 = 0 := by
            intro r; induction r with | zero => rfl | succ r ihr =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr]; simp
          exact (this (d + 1)).symm
        | cons p rest ihr =>
          rcases p with ⟨k, c⟩
          have hhead := hpair_id k c (hsub (k, c) (List.mem_cons_self ..))
          have htail := ihr (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
          simp only [List.foldl_cons]
          rw [hshift_fold rest _ _ (fun _ _ (k', c') => by dsimp only; omega), Int.mul_add, htail, Int.zero_add, hhead,
              Int.add_comm _ ((List.range (d + 1)).foldl _ 0), fold_range_add]
          refine fold_range_congr (d + 1) _ _ (fun j _ => by
            have hs := hshift_fold rest (0 + c * (krawtchoukNum n k j - (chooseFast n k : Int)) * (D / (chooseFast n k : Int)))
              (fun a (k', c') => a + c' * (krawtchoukNum n k' j - (chooseFast n k' : Int)) * (D / (chooseFast n k' : Int)))
              (fun _ _ (k', c') => by dsimp only; omega)
            rw [hs, Int.zero_add, Int.mul_add, Int.add_comm])
      exact hgen weights (fun _ h => h)
    rw [hrhs_eq, fold_range_split_zero d (fun j => W j * mu j), hmu0, Int.mul_zero, Int.zero_add] at hlhs
    exact hlhs
  have hM_nonneg : 0 ≤ M := by
    have hgen : ∀ r a, 0 ≤ a → 0 ≤ (List.range r).foldl (fun acc t => max acc ((mu (t + 1)).natAbs : Int)) a := by
      intro r; induction r with
      | zero => intro a ha; exact ha
      | succ r ihr =>
        intro a ha; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Int.le_trans (ihr a ha) (Int.le_max_left _ _)
    exact hgen d 0 (Int.le_refl 0)
  have hM_ge : ∀ t, t < d → ((mu (t + 1)).natAbs : Int) ≤ M := by
    have hgen : ∀ r t a, t < r →
        ((mu (t + 1)).natAbs : Int) ≤ (List.range r).foldl (fun acc j' => max acc ((mu (j' + 1)).natAbs : Int)) a := by
      intro r; induction r with
      | zero => intro _ _ h; omega
      | succ r ihr =>
        intro t a ht; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases he : t = r
        · subst he; exact Int.le_max_right _ _
        · exact Int.le_trans (ihr t a (by omega)) (Int.le_max_left _ _)
    intro t ht; exact hgen d t 0 ht
  have hstep1 : (List.range d).foldl (fun acc j' => acc + W (j' + 1) * mu (j' + 1)) 0 ≤
      M * (List.range d).foldl (fun acc j' => acc + ((W (j' + 1)).natAbs : Int)) 0 := by
    rw [fold_range_mul_left]
    refine fold_range_le_sum d _ _ (fun j' hj' => ?_)
    have habs : W (j' + 1) * mu (j' + 1) ≤ ((W (j' + 1)).natAbs : Int) * ((mu (j' + 1)).natAbs : Int) := by
      have hle : W (j' + 1) * mu (j' + 1) ≤ ((W (j' + 1) * mu (j' + 1)).natAbs : Int) := Int.le_natAbs
      rw [Int.natAbs_mul, Int.natCast_mul] at hle; exact hle
    have hmul : ((W (j' + 1)).natAbs : Int) * ((mu (j' + 1)).natAbs : Int) ≤
        M * ((W (j' + 1)).natAbs : Int) := by
      rw [Int.mul_comm M]
      exact Int.mul_le_mul_of_nonneg_left (hM_ge j' hj') (Int.natCast_nonneg _)
    exact Int.le_trans habs hmul
  have hW_le : (List.range d).foldl (fun acc j' => acc + ((W (j' + 1)).natAbs : Int)) 0 ≤
      (2 ^ (2 * d - 2) : Int) := by
    have h1 := fold_range_le_sum d
      (fun j' => ((W (j' + 1)).natAbs : Int))
      (fun j' => sumLayer n (j' + 1) (fun S => ((w S).natAbs : Int)))
      (fun j' _ => sumLayer_abs_le n (j' + 1) w)
    have h2 : (List.range d).foldl (fun acc j' => acc + sumLayer n (j' + 1) (fun S => ((w S).natAbs : Int))) 0 =
        sumCube n (fun S => if weight n S > 0 then ((w S).natAbs : Int) else 0) := by
      rw [sumCube_eq_sum_layers_of_deg n d _ (fun S hS => by dsimp only [w]; rw [walshInt_eq_zero_of_gt hS]; simp),
          fold_range_split_zero d _]
      have h0 : sumLayer n 0 (fun S => if weight n S > 0 then ((w S).natAbs : Int) else 0) = 0 := by
        rw [sumLayer_zero_eq, (weight_eq_zero_iff n (zeroVec n)).mpr (fun _ => rfl)]; simp
      rw [h0, Int.zero_add]
      refine fold_range_congr d _ _ (fun j' _ => ?_)
      have hpos : ∀ m j (u : (Fin m → Bool) → Int), j > 0 →
          sumLayer m j (fun S => if weight m S > 0 then u S else 0) = sumLayer m j u := by
        intro m; induction m with
        | zero => intro j _ hj; cases j with | zero => omega | succ _ => rfl
        | succ m ihm =>
          intro j u hj; cases j with
          | zero => omega
          | succ j'' =>
            simp only [sumLayer, weight, vcons_zero, vtail_vcons, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
            rw [ihm (j'' + 1) _ (by omega),
                sumLayer_congr m j'' (fun S => if 1 + weight m S > 0 then u (vcons true S) else 0)
                  (fun S => u (vcons true S)) (fun S => by simp)]
      exact (hpos n (j' + 1) _ (by omega)).symm
    rw [h2] at h1
    exact Int.le_trans h1 (walsh_l1_budget hd hdeg)
  have hmain_ub : (List.range d).foldl (fun acc j' => acc + W (j' + 1) * mu (j' + 1)) 0 ≤
      (2 ^ (2 * d - 2) : Int) * M := by
    have hmul := Int.mul_le_mul_of_nonneg_left hW_le hM_nonneg
    rw [Int.mul_comm M (2 ^ (2 * d - 2) : Int)] at hmul
    exact Int.le_trans hstep1 hmul
  have := Int.le_trans hmain_lb hmain_ub
  omega

/-! ### 5. Exact degree-preserving block-sensitivity lift (arbitrary `m`) -/

def IsIntPolyDegLe (n d : Nat) (p : (Fin n → Bool) → Int) : Prop :=
  ∃ c : (Fin n → Bool) → Int,
    (∀ T, weight n T > d → c T = 0) ∧
    (∀ x, p x = sumCube n (fun T => c T * monomial n T x))

theorem isIntPolyDegLe_of_mobius {m d : Nat} {f : BoolFun m} (hf : HasMobiusDegLe f d) :
    IsIntPolyDegLe m d (fun x => boolInt (f x)) :=
  ⟨mobiusCoeff m f, hf, mobius_inversion m f⟩

theorem isIntPolyDegLe_const (n d : Nat) (k : Int) : IsIntPolyDegLe n d (fun _ => k) :=
  ⟨fun T => if weight n T = 0 then k else 0,
   fun T hT => by simp [show weight n T ≠ 0 by omega],
   fun x => by
     have hm0 : ∀ (m : Nat) (y : Fin m → Bool), monomial m (zeroVec m) y = 1 := by
       intro m; induction m with
       | zero => intro _; rfl
       | succ m ihm =>
         intro y
         change (if false = true then boolInt (y 0) else 1) * monomial m (zeroVec m) (vtail y) = 1
         rw [ihm (vtail y)]; rfl
     have hpt := sumCube_point n (zeroVec n) (fun T => k * monomial n T x)
     rw [hm0 n x, Int.mul_one] at hpt
     dsimp only
     refine Eq.trans hpt.symm (sumCube_congr n _ _ (fun T => ?_))
     by_cases hz : weight n T = 0
     · simp [hz, (weight_eq_zero_iff n T).mp hz]
     · simp [hz, show ¬(∀ i, T i = zeroVec n i) from fun h => hz ((weight_eq_zero_iff n T).mpr h)]⟩

theorem isIntPolyDegLe_var (n d : Nat) (hd : 1 ≤ d) (i : Fin n) :
    IsIntPolyDegLe n d (fun x => boolInt (x i)) :=
  ⟨fun T => if ∀ j, T j = singleBit n i j then 1 else 0,
   fun T hT => by
     have hws : ∀ (m : Nat) (a : Fin m), weight m (singleBit m a) = 1 := by
       intro m; induction m with
       | zero => intro a; exact a.elim0
       | succ m ihm =>
         intro a; refine Fin.cases ?_ ?_ a
         · simp only [weight, singleBit, decide_true, ite_true]
           rw [show vtail (singleBit (m + 1) 0) = zeroVec m from
             funext (fun j => by simp [vtail, singleBit, zeroVec, Fin.succ_ne_zero])]
           rw [(weight_eq_zero_iff m (zeroVec m)).mpr (fun _ => rfl)]
         · intro b
           simp only [weight, singleBit, (Fin.succ_ne_zero _).symm, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add]
           rw [show vtail (singleBit (m + 1) b.succ) = singleBit m b from
             funext (fun j => by
               by_cases h : j = b
               · subst h; simp [vtail, singleBit]
               · simp [vtail, singleBit, h, show j.succ ≠ b.succ from fun e => h (Fin.succ_inj.mp e)])]
           exact ihm b
     have hne : ¬(∀ j, T j = singleBit n i j) := fun h => by
       have : T = singleBit n i := funext h; rw [this, hws n i] at hT; omega
     simp [hne],
   fun x => by
     rw [sumCube_congr n _ (fun T => if (∀ j, T j = singleBit n i j) then monomial n T x else 0)
           (fun T => by by_cases h : ∀ j, T j = singleBit n i j <;> simp [h]),
         sumCube_point n (singleBit n i) (fun T => monomial n T x)]
     rw [monomial_eq_isSub]
     have hiff : ∀ (m : Nat) (a : Fin m) (y : Fin m → Bool),
         isSub m (singleBit m a) y = y a := by
       intro m; induction m with
       | zero => intro a; exact a.elim0
       | succ m ihm =>
         intro a y; refine Fin.cases ?_ ?_ a
         · simp only [isSub, singleBit, decide_true, Bool.not_true, Bool.false_or]
           have h0 : isSub m (vtail (singleBit (m + 1) 0)) (vtail y) = true := by
             have : ∀ (p : Nat) (z : Fin p → Bool), isSub p (zeroVec p) z = true := by
               intro p; induction p with
               | zero => intro _; rfl
               | succ p ihp =>
                 intro z
                 change ((!false) || z 0) && isSub p (zeroVec p) (vtail z) = true
                 rw [ihp (vtail z)]; rfl
             rw [show vtail (singleBit (m + 1) 0) = zeroVec m from
               funext (fun j => by simp [vtail, singleBit, zeroVec, Fin.succ_ne_zero])]
             exact this m (vtail y)
           rw [h0, Bool.and_true]
         · intro b
           simp only [isSub, singleBit, (Fin.succ_ne_zero _).symm, decide_false, Bool.not_false,
             Bool.true_or, Bool.true_and]
           rw [show vtail (singleBit (m + 1) b.succ) = singleBit m b from
             funext (fun j => by
               by_cases h : j = b
               · subst h; simp [vtail, singleBit]
               · simp [vtail, singleBit, h, show j.succ ≠ b.succ from fun e => h (Fin.succ_inj.mp e)])]
           exact ihm b (vtail y)
     dsimp only; rw [hiff n i x]; cases x i <;> rfl⟩

theorem isIntPolyDegLe_mono {n d1 d2 : Nat} {p : (Fin n → Bool) → Int}
    (hle : d1 ≤ d2) (hp : IsIntPolyDegLe n d1 p) : IsIntPolyDegLe n d2 p :=
  let ⟨c, hc, heq⟩ := hp; ⟨c, fun T hT => hc T (by omega), heq⟩

theorem isIntPolyDegLe_add {n d : Nat} {p q : (Fin n → Bool) → Int}
    (hp : IsIntPolyDegLe n d p) (hq : IsIntPolyDegLe n d q) :
    IsIntPolyDegLe n d (fun x => p x + q x) := by
  rcases hp with ⟨c1, h1, e1⟩
  rcases hq with ⟨c2, h2, e2⟩
  exact ⟨fun T => c1 T + c2 T,
         fun T hT => by dsimp only; rw [h1 T hT, h2 T hT]; omega,
         fun x => by
           dsimp only; rw [e1 x, e2 x, ← sumCube_add]
           exact sumCube_congr n _ _ (fun T => by rw [Int.add_mul])⟩

theorem isIntPolyDegLe_sub {n d : Nat} {p q : (Fin n → Bool) → Int}
    (hp : IsIntPolyDegLe n d p) (hq : IsIntPolyDegLe n d q) :
    IsIntPolyDegLe n d (fun x => p x - q x) := by
  rcases hq with ⟨c2, h2, e2⟩
  have hneg : IsIntPolyDegLe n d (fun x => -q x) :=
    ⟨fun T => -c2 T, fun T hT => by dsimp only; rw [h2 T hT]; omega,
     fun x => by dsimp only; rw [e2 x, ← sumCube_neg]; exact sumCube_congr n _ _ (fun T => by rw [Int.neg_mul])⟩
  have := isIntPolyDegLe_add hp hneg
  exact let ⟨c, hc, heq⟩ := this; ⟨c, hc, fun x => by dsimp only; rw [Int.sub_eq_add_neg]; exact heq x⟩

theorem isIntPolyDegLe_mul_const {n d : Nat} (k : Int) {p : (Fin n → Bool) → Int}
    (hp : IsIntPolyDegLe n d p) : IsIntPolyDegLe n d (fun x => k * p x) :=
  let ⟨c, hc, heq⟩ := hp
  ⟨fun T => k * c T, fun T hT => by dsimp only; rw [hc T hT, Int.mul_zero],
   fun x => by dsimp only; rw [heq x, ← sumCube_mul_left]; exact sumCube_congr n _ _ (fun T => by rw [Int.mul_assoc])⟩

theorem monomial_mul_monomial (n : Nat) (A B x : Fin n → Bool) :
    monomial n A x * monomial n B x = monomial n (fun i => A i || B i) x := by
  induction n with
  | zero => simp [monomial]
  | succ n ih =>
    simp only [monomial]
    have h0 : (if A 0 then boolInt (x 0) else 1) * (if B 0 then boolInt (x 0) else 1) =
              (if A 0 || B 0 then boolInt (x 0) else 1) := by
      cases A 0 <;> cases B 0 <;> cases x 0 <;> decide
    calc ((if A 0 then boolInt (x 0) else 1) * monomial n (vtail A) (vtail x)) *
         ((if B 0 then boolInt (x 0) else 1) * monomial n (vtail B) (vtail x))
        = ((if A 0 then boolInt (x 0) else 1) * (if B 0 then boolInt (x 0) else 1)) *
          (monomial n (vtail A) (vtail x) * monomial n (vtail B) (vtail x)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (monomial n (vtail A) (vtail x)), ← Int.mul_assoc]
      _ = (if A 0 || B 0 then boolInt (x 0) else 1) * monomial n (fun i => A i.succ || B i.succ) (vtail x) := by
            rw [h0, ih (vtail A) (vtail B) (vtail x)]; rfl

theorem weight_or_le (n : Nat) (A B : Fin n → Bool) :
    weight n (fun i => A i || B i) ≤ weight n A + weight n B := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [weight]
    have hrest := ih (vtail A) (vtail B)
    have h0 : (if A 0 || B 0 then 1 else 0) ≤ (if A 0 then 1 else 0) + (if B 0 then 1 else 0) := by
      cases A 0 <;> cases B 0 <;> decide
    have hvt : vtail (fun i => A i || B i) = (fun i => vtail A i || vtail B i) := rfl
    rw [hvt]
    omega

theorem isIntPolyDegLe_mul {n d1 d2 : Nat} {p q : (Fin n → Bool) → Int}
    (hp : IsIntPolyDegLe n d1 p) (hq : IsIntPolyDegLe n d2 q) :
    IsIntPolyDegLe n (d1 + d2) (fun x => p x * q x) := by
  rcases hp with ⟨c1, h1, e1⟩
  rcases hq with ⟨c2, h2, e2⟩
  let c (T : Fin n → Bool) : Int :=
    sumCube n (fun A => sumCube n (fun B =>
      if (∀ i, (A i || B i) = T i) then c1 A * c2 B else 0))
  refine ⟨c, ?_, ?_⟩
  · intro T hT
    unfold c
    rw [sumCube_congr n _ (fun _ => 0) (fun A => by
      rw [sumCube_congr n _ (fun _ => 0) (fun B => by
        by_cases hor : ∀ i, (A i || B i) = T i
        · have hTeq : T = (fun i => A i || B i) := funext (fun i => (hor i).symm)
          have hle : weight n T ≤ weight n A + weight n B := by rw [hTeq]; exact weight_or_le n A B
          by_cases ha : weight n A > d1
          · simp [hor, h1 A ha]
          · have hb : weight n B > d2 := by omega
            simp [hor, h2 B hb]
        · simp [hor]), sumCube_zero]), sumCube_zero]
  · intro x
    calc p x * q x
        = sumCube n (fun A => c1 A * monomial n A x) * sumCube n (fun B => c2 B * monomial n B x) := by
            rw [e1 x, e2 x]
      _ = sumCube n (fun A => sumCube n (fun B => (c1 A * c2 B) * monomial n (fun i => A i || B i) x)) := by
            rw [← sumCube_mul_right]
            refine sumCube_congr n _ _ (fun A => ?_)
            rw [← sumCube_mul_left]
            refine sumCube_congr n _ _ (fun B => ?_)
            rw [← monomial_mul_monomial]
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_left_comm (monomial n A x)]
      _ = sumCube n (fun A => sumCube n (fun B => sumCube n (fun T =>
            if (∀ i, (A i || B i) = T i) then (c1 A * c2 B) * monomial n T x else 0))) := by
            refine sumCube_congr n _ _ (fun A => sumCube_congr n _ _ (fun B => ?_))
            rw [sumCube_congr n _ (fun T => if (∀ i, T i = (A i || B i)) then (c1 A * c2 B) * monomial n T x else 0)
                  (fun T => by
                    by_cases h : ∀ i, T i = (A i || B i)
                    · rw [ite_eq_left h, ite_eq_left (fun i => (h i).symm)]
                    · rw [ite_eq_right h, ite_eq_right (fun hc => h (fun i => (hc i).symm))]),
                sumCube_point n (fun i => A i || B i) (fun T => (c1 A * c2 B) * monomial n T x)]
      _ = sumCube n (fun T => c T * monomial n T x) := by
            rw [sumCube_congr n _ (fun A => sumCube n (fun T => sumCube n (fun B =>
                  if (∀ i, (A i || B i) = T i) then (c1 A * c2 B) * monomial n T x else 0)))
                  (fun A => sumCube_comm n _),
                sumCube_comm n _]
            refine sumCube_congr n _ _ (fun T => ?_)
            rw [show c T * monomial n T x = sumCube n (fun A => sumCube n (fun B =>
                  (if (∀ i, (A i || B i) = T i) then c1 A * c2 B else 0) * monomial n T x)) by
                  dsimp only [c]; rw [← sumCube_mul_right]
                  exact sumCube_congr n _ _ (fun A => (sumCube_mul_right n _ _).symm)]
            refine sumCube_congr n _ _ (fun A => sumCube_congr n _ _ (fun B => ?_))
            by_cases h : ∀ i, (A i || B i) = T i <;> simp [h]

def flipBlock {m : Nat} (x : Fin m → Bool) (B : List (Fin m)) : Fin m → Bool :=
  fun u => if u ∈ B then !x u else x u

def embedBlocksB {m n : Nat} (x₀ : Fin m → Bool) (blocks : Fin n → List (Fin m))
    (y : Fin n → Bool) : Fin m → Bool :=
  fun u => if (List.finRange n).any (fun i => y i && decide (u ∈ blocks i)) then !x₀ u else x₀ u

def BlocksDisjoint {m n : Nat} (blocks : Fin n → List (Fin m)) : Prop :=
  ∀ i j : Fin n, ∀ u : Fin m, u ∈ blocks i → u ∈ blocks j → i = j

def IsSensitivePacking {m n : Nat} (f : BoolFun m) (x₀ : Fin m → Bool)
    (blocks : Fin n → List (Fin m)) : Prop :=
  BlocksDisjoint blocks ∧ ∀ i : Fin n, f (flipBlock x₀ (blocks i)) ≠ f x₀

def sensitivityAt {m : Nat} (f : BoolFun m) (x₀ : Fin m → Bool) : Nat :=
  ((List.finRange m).filter (fun i => f (flipBit x₀ i) != f x₀)).length

theorem embedBlocksB_zero {m n : Nat} (x₀ : Fin m → Bool) (blocks : Fin n → List (Fin m)) :
    embedBlocksB x₀ blocks (zeroVec n) = x₀ := by
  funext u; simp [embedBlocksB, zeroVec]

theorem embedBlocksB_single {m n : Nat} (x₀ : Fin m → Bool) (blocks : Fin n → List (Fin m))
    (i : Fin n) : embedBlocksB x₀ blocks (singleBit n i) = flipBlock x₀ (blocks i) := by
  funext u; unfold embedBlocksB flipBlock
  have hany : (List.finRange n).any (fun j => singleBit n i j && decide (u ∈ blocks j)) = decide (u ∈ blocks i) := by
    by_cases hu : u ∈ blocks i
    · simp only [hu, decide_true]
      exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [singleBit, hu]⟩
    · simp only [hu, decide_false]
      cases h : (List.finRange n).any (fun j => singleBit n i j && decide (u ∈ blocks j))
      · rfl
      · rcases List.any_eq_true.mp h with ⟨j, _, hj⟩
        simp only [Bool.and_eq_true, singleBit, decide_eq_true_eq] at hj
        exact False.elim (hu (hj.1 ▸ hj.2))
  rw [hany]; by_cases hu : u ∈ blocks i <;> simp [hu]

theorem embedBlocksB_coord_deg1 {m n : Nat} (x₀ : Fin m → Bool)
    (blocks : Fin n → List (Fin m)) (hdisj : BlocksDisjoint blocks) (u : Fin m) :
    IsIntPolyDegLe n 1 (fun y => boolInt (embedBlocksB x₀ blocks y u)) := by
  by_cases hex : ∃ i : Fin n, u ∈ blocks i
  · rcases hex with ⟨i, hi⟩
    have hval : ∀ y : Fin n → Bool,
        embedBlocksB x₀ blocks y u = if y i then !x₀ u else x₀ u := by
      intro y; unfold embedBlocksB
      have hany : (List.finRange n).any (fun j => y j && decide (u ∈ blocks j)) = y i := by
        cases hyi : y i
        · cases h : (List.finRange n).any (fun j => y j && decide (u ∈ blocks j))
          · rfl
          · rcases List.any_eq_true.mp h with ⟨j, _, hj⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
            have heq := hdisj j i u hj.2 hi
            subst heq; rw [hyi] at hj; exact False.elim (by cases hj.1)
        · exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hyi, hi]⟩
      rw [hany]
    cases hx : x₀ u
    · have hp := isIntPolyDegLe_var n 1 (by omega) i
      exact let ⟨c, hc, heq⟩ := hp; ⟨c, hc, fun y => by
        dsimp only; rw [hval y, hx]; have hy := heq y
        cases hyi : y i <;> simp [boolInt, hyi] at hy ⊢ <;> exact hy⟩
    · have hp := isIntPolyDegLe_sub (isIntPolyDegLe_const n 1 1) (isIntPolyDegLe_var n 1 (by omega) i)
      exact let ⟨c, hc, heq⟩ := hp; ⟨c, hc, fun y => by
        dsimp only; rw [hval y, hx]; have hy := heq y
        cases hyi : y i <;> simp [boolInt, hyi] at hy ⊢ <;> exact hy⟩
  · have hval : ∀ y : Fin n → Bool, embedBlocksB x₀ blocks y u = x₀ u := by
      intro y; unfold embedBlocksB
      have hfalse : (List.finRange n).any (fun j => y j && decide (u ∈ blocks j)) = false := by
        cases h : (List.finRange n).any (fun j => y j && decide (u ∈ blocks j))
        · rfl
        · rcases List.any_eq_true.mp h with ⟨j, _, hj⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
          exact False.elim (hex ⟨j, hj.2⟩)
      rw [hfalse]; simp
    have hp := isIntPolyDegLe_const n 1 (boolInt (x₀ u))
    exact let ⟨c, hc, heq⟩ := hp; ⟨c, hc, fun y => by dsimp only; rw [hval y]; exact heq y⟩

theorem isIntPolyDegLe_monomial_embed {m n : Nat} (x₀ : Fin m → Bool)
    (blocks : Fin n → List (Fin m)) (hdisj : BlocksDisjoint blocks) (T : Fin m → Bool) :
    IsIntPolyDegLe n (weight m T) (fun y => monomial m T (embedBlocksB x₀ blocks y)) := by
  induction m with
  | zero =>
    have := isIntPolyDegLe_const n 0 1
    exact let ⟨c, hc, heq⟩ := this; ⟨c, hc, fun y => by simpa [monomial] using heq y⟩
  | succ m ih =>
    have htail := ih (vtail x₀) (fun i => (blocks i).filterMap (fun u =>
      Fin.cases none (fun j => some j) u)) (fun i j u hi hj => by
      have hm1 : u.succ ∈ blocks i := by
        rcases List.mem_filterMap.mp hi with ⟨v, hv, hfv⟩
        rcases v with ⟨_ | k, hk⟩
        · change (none : Option (Fin m)) = some u at hfv; cases hfv
        · change some (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = some u at hfv
          have := Option.some.inj hfv; subst this; exact hv
      have hm2 : u.succ ∈ blocks j := by
        rcases List.mem_filterMap.mp hj with ⟨v, hv, hfv⟩
        rcases v with ⟨_ | k, hk⟩
        · change (none : Option (Fin m)) = some u at hfv; cases hfv
        · change some (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = some u at hfv
          have := Option.some.inj hfv; subst this; exact hv
      exact hdisj i j u.succ hm1 hm2) (vtail T)
    have htail_eq : ∀ y : Fin n → Bool,
        embedBlocksB (vtail x₀) (fun i => (blocks i).filterMap (fun u => Fin.cases none some u)) y =
        vtail (embedBlocksB x₀ blocks y) := by
      intro y; funext u
      unfold embedBlocksB vtail
      have hmem : ∀ i, (u ∈ (blocks i).filterMap (fun v => Fin.cases none some v)) ↔ (u.succ ∈ blocks i) := by
        intro i; constructor
        · intro h; rcases List.mem_filterMap.mp h with ⟨v, hv, hfv⟩
          rcases v with ⟨_ | k, hk⟩
          · change (none : Option (Fin m)) = some u at hfv; cases hfv
          · change some (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin m) = some u at hfv
            have := Option.some.inj hfv; subst this; exact hv
        · intro h; exact List.mem_filterMap.mpr ⟨u.succ, h, rfl⟩
      have hany : (List.finRange n).any (fun i => y i && decide (u ∈ (blocks i).filterMap (fun v => Fin.cases none some v))) =
          (List.finRange n).any (fun i => y i && decide (u.succ ∈ blocks i)) := by
        cases h : (List.finRange n).any (fun i => y i && decide (u.succ ∈ blocks i))
        · cases h2 : (List.finRange n).any (fun i => y i && decide (u ∈ (blocks i).filterMap (fun v => Fin.cases none some v)))
          · rfl
          · rcases List.any_eq_true.mp h2 with ⟨i, hi, hbi⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
            have ht : (List.finRange n).any (fun i => y i && decide (u.succ ∈ blocks i)) = true :=
              List.any_eq_true.mpr ⟨i, hi, by rw [hbi.1, decide_eq_true ((hmem i).mp hbi.2)]; rfl⟩
            rw [h] at ht; contradiction
        · rcases List.any_eq_true.mp h with ⟨i, hi, hbi⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
          exact List.any_eq_true.mpr ⟨i, hi, by rw [hbi.1, decide_eq_true ((hmem i).mpr hbi.2)]; rfl⟩
      rw [hany]
    have htail' : IsIntPolyDegLe n (weight m (vtail T))
        (fun y => monomial m (vtail T) (vtail (embedBlocksB x₀ blocks y))) :=
      let ⟨c, hc, heq⟩ := htail; ⟨c, hc, fun y => by dsimp only; rw [← htail_eq y]; exact heq y⟩
    simp only [weight, monomial]
    cases hT0 : T 0
    · simpa [Nat.zero_add] using htail'
    · simpa [Nat.add_comm] using isIntPolyDegLe_mul (embedBlocksB_coord_deg1 x₀ blocks hdisj 0) htail'

theorem hasMobiusDegLe_restrict_blocks {m n d : Nat} {f : BoolFun m}
    (x₀ : Fin m → Bool) (blocks : Fin n → List (Fin m))
    (hdisj : BlocksDisjoint blocks) (hdeg : HasMobiusDegLe f d) :
    HasMobiusDegLe (fun y => xor (f (embedBlocksB x₀ blocks y)) (f x₀)) d := by
  have hsum_deg : ∀ (k : Nat) (g : (Fin k → Bool) → (Fin n → Bool) → Int),
      (∀ z, IsIntPolyDegLe n d (g z)) →
      IsIntPolyDegLe n d (fun y => sumCube k (fun z => g z y)) := by
    intro k; induction k with
    | zero => intro g hg; exact hg _
    | succ k ihk =>
      intro g hg
      exact isIntPolyDegLe_add
        (ihk (fun z => g (vcons false z)) (fun z => hg _))
        (ihk (fun z => g (vcons true z)) (fun z => hg _))
  have hf_emb : IsIntPolyDegLe n d (fun y => boolInt (f (embedBlocksB x₀ blocks y))) := by
    have hbase := hsum_deg m (fun T y => mobiusCoeff m f T * monomial m T (embedBlocksB x₀ blocks y)) (fun T => by
      by_cases hT : weight m T ≤ d
      · exact isIntPolyDegLe_mul_const _ (isIntPolyDegLe_mono hT (isIntPolyDegLe_monomial_embed x₀ blocks hdisj T))
      · have hz := hdeg T (by omega)
        exact let ⟨c, hc, heq⟩ := isIntPolyDegLe_const n d 0; ⟨c, hc, fun y => by dsimp only; rw [hz, Int.zero_mul]; exact heq y⟩)
    exact let ⟨c, hc, heq⟩ := hbase; ⟨c, hc, fun y => by dsimp only; rw [mobius_inversion m f (embedBlocksB x₀ blocks y)]; exact heq y⟩
  have hxor : IsIntPolyDegLe n d (fun y => boolInt (xor (f (embedBlocksB x₀ blocks y)) (f x₀))) := by
    cases hfx : f x₀
    · exact let ⟨c, hc, heq⟩ := hf_emb; ⟨c, hc, fun y => by
        have hy := heq y; cases hfy : f (embedBlocksB x₀ blocks y) <;> simp_all [boolInt]⟩
    · have hsub := isIntPolyDegLe_sub (isIntPolyDegLe_const n d 1) hf_emb
      exact let ⟨c, hc, heq⟩ := hsub; ⟨c, hc, fun y => by
        have hy := heq y; cases hfy : f (embedBlocksB x₀ blocks y) <;> simp_all [boolInt]⟩
  rcases hxor with ⟨c, hc, heq⟩
  exact hasMobiusDegLe_of_degLeOver intRing ⟨c, hc, fun y => by
    change boolInt (xor (f (embedBlocksB x₀ blocks y)) (f x₀)) =
      sumCubeRing intRing n (fun T => c T * monomialRing intRing n T y)
    have hy := heq y
    dsimp only at hy
    rw [hy]
    change intRing.intCast (sumCube n fun T => c T * monomial n T y) =
      sumCubeRing intRing n (fun T => c T * monomialRing intRing n T y)
    rw [← sumCubeRing_intCast intRing n]
    refine sumCubeRing_congr intRing n _ _ (fun T => ?_)
    rw [monomialRing_eq_intCast intRing n T y]
    rfl⟩

/-- Master block-sensitivity theorem: over ANY char-0 commutative ring R (including ℝ, ℚ, ℤ),
    no m-bit Boolean function of degree ≤ d admits n pairwise-disjoint sensitive blocks. -/
theorem blockSensitivity_lt_of_walsh_capacity {α : Type} (R : CharZeroCommRing α)
    (d n : Nat) (weights : List (Nat × Int))
    (hd : 1 ≤ d) (hdn : d ≤ n)
    (hw_bounds : weights.all (fun (k, _) => 1 ≤ k && k ≤ n) = true)
    (hcert : checkWalshCapacity d n weights = true)
    {m : Nat} (f : BoolFun m) (hdeg : HasDegLeOver R f d)
    (x₀ : Fin m → Bool) (blocks : Fin n → List (Fin m))
    (hpack : IsSensitivePacking f x₀ blocks) : False := by
  let g : BoolFun n := fun y => xor (f (embedBlocksB x₀ blocks y)) (f x₀)
  have hdegM : HasMobiusDegLe f d := hasMobiusDegLe_of_degLeOver R hdeg
  have hg_deg : HasMobiusDegLe g d := hasMobiusDegLe_restrict_blocks x₀ blocks hpack.1 hdegM
  have hg0 : g (zeroVec n) = false := by
    show xor (f (embedBlocksB x₀ blocks (zeroVec n))) (f x₀) = false
    rw [embedBlocksB_zero]; cases f x₀ <;> rfl
  have hg1 : ∀ i : Fin n, g (singleBit n i) = true := by
    intro i
    show xor (f (embedBlocksB x₀ blocks (singleBit n i))) (f x₀) = true
    rw [embedBlocksB_single]
    have hne := hpack.2 i
    cases h1 : f (flipBlock x₀ (blocks i)) <;> cases h2 : f x₀ <;> simp_all
  exact no_full_sensitive_of_walsh_capacity d n weights hd hdn hw_bounds hcert g hg_deg hg0 hg1

theorem nodup_get_inj {α : Type} {l : List α} (hn : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact i.elim0
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
    · rfl
    · simp only [List.get] at h; exact False.elim (hx (h ▸ List.get_mem xs ⟨j', Nat.lt_of_succ_lt_succ hj⟩))
    · simp only [List.get] at h; exact False.elim (hx (h.symm ▸ List.get_mem xs ⟨i', Nat.lt_of_succ_lt_succ hi⟩))
    · simp only [List.get] at h
      have hij := ih hxs (i := ⟨i', Nat.lt_of_succ_lt_succ hi⟩) (j := ⟨j', Nat.lt_of_succ_lt_succ hj⟩) h
      exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hij))

/-- Master pointwise sensitivity bound: `sensitivityAt f x₀ ≤ n - 1`. -/
theorem sensitivityAt_le_of_walsh_capacity {α : Type} (R : CharZeroCommRing α)
    (d n : Nat) (weights : List (Nat × Int))
    (hd : 1 ≤ d) (hdn : d ≤ n)
    (hw_bounds : weights.all (fun (k, _) => 1 ≤ k && k ≤ n) = true)
    (hcert : checkWalshCapacity d n weights = true)
    {m : Nat} (f : BoolFun m) (hdeg : HasDegLeOver R f d)
    (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ n - 1 := by
  by_cases hle : sensitivityAt f x₀ ≤ n - 1
  · exact hle
  · exfalso
    let sens := (List.finRange m).filter (fun i => f (flipBit x₀ i) != f x₀)
    have hlen : n ≤ sens.length := by dsimp only [sens]; unfold sensitivityAt at hle; omega
    let blocks : Fin n → List (Fin m) := fun i => [sens.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩]
    have hnodup : sens.Nodup := (List.nodup_finRange m).filter _
    have hdisj : BlocksDisjoint blocks := by
      intro i j u hi hj
      simp only [blocks, List.mem_singleton] at hi hj
      have heq : sens.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩ =
                 sens.get ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩ := hi.symm.trans hj
      exact Fin.ext (congrArg (Fin.val : Fin sens.length → Nat) (nodup_get_inj hnodup heq))
    have hsens : ∀ i : Fin n, f (flipBlock x₀ (blocks i)) ≠ f x₀ := by
      intro i
      have hmem : sens.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩ ∈ sens := List.get_mem _ _
      have hf := (List.mem_filter.mp hmem).2
      have hflip : flipBlock x₀ (blocks i) = flipBit x₀ (sens.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩) := by
        funext u; simp [flipBlock, flipBit, blocks]
      rw [hflip]
      cases h1 : f (flipBit x₀ (sens.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩)) <;>
        cases h2 : f x₀ <;> simp_all
    exact blockSensitivity_lt_of_walsh_capacity R d n weights hd hdn hw_bounds hcert f hdeg x₀ blocks ⟨hdisj, hsens⟩

/-! ### 6. End-to-end theorems: B_4 = 9, B_5 ≤ 14, B_6 ≤ 20, B_7 ≤ 26, B_8 ≤ 34, B_9 ≤ 42, B_10 ≤ 52 -/

theorem sensitivity_le_9_of_deg_le_4 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 4) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 9 :=
  sensitivityAt_le_of_walsh_capacity R 4 10 Capacity.weights_d4 (by omega) (by omega) (by decide) Capacity.bound_d4_le_9 f hdeg x₀

theorem sensitivity_le_14_of_deg_le_5 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 5) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 14 :=
  sensitivityAt_le_of_walsh_capacity R 5 15 Capacity.weights_d5 (by omega) (by omega) (by decide) Capacity.bound_d5_le_14 f hdeg x₀

theorem sensitivity_le_20_of_deg_le_6 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 6) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 20 :=
  sensitivityAt_le_of_walsh_capacity R 6 21 Capacity.weights_d6 (by omega) (by omega) (by decide) Capacity.bound_d6_le_20 f hdeg x₀

theorem sensitivity_le_26_of_deg_le_7 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 7) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 26 :=
  sensitivityAt_le_of_walsh_capacity R 7 27 Capacity.weights_d7 (by omega) (by omega) (by decide) Capacity.bound_d7_le_26 f hdeg x₀

theorem sensitivity_le_34_of_deg_le_8 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 8) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 34 :=
  sensitivityAt_le_of_walsh_capacity R 8 35 Capacity.weights_d8 (by omega) (by omega) (by decide) Capacity.bound_d8_le_34 f hdeg x₀

theorem sensitivity_le_42_of_deg_le_9 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 9) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 42 :=
  sensitivityAt_le_of_walsh_capacity R 9 43 Capacity.weights_d9 (by omega) (by omega) (by decide) Capacity.bound_d9_le_42 f hdeg x₀

theorem sensitivity_le_52_of_deg_le_10 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 10) (x₀ : Fin m → Bool) : sensitivityAt f x₀ ≤ 52 :=
  sensitivityAt_le_of_walsh_capacity R 10 53 Capacity.weights_d10 (by omega) (by omega) (by decide) Capacity.bound_d10_le_52 f hdeg x₀

theorem no_bs_10_of_deg_le_4 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 4) (x₀ : Fin m → Bool) (blocks : Fin 10 → List (Fin m))
    (hp : IsSensitivePacking f x₀ blocks) : False :=
  blockSensitivity_lt_of_walsh_capacity R 4 10 Capacity.weights_d4 (by omega) (by omega) (by decide) Capacity.bound_d4_le_9 f hdeg x₀ blocks hp

theorem no_bs_27_of_deg_le_7 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 7) (x₀ : Fin m → Bool) (blocks : Fin 27 → List (Fin m))
    (hp : IsSensitivePacking f x₀ blocks) : False :=
  blockSensitivity_lt_of_walsh_capacity R 7 27 Capacity.weights_d7 (by omega) (by omega) (by decide) Capacity.bound_d7_le_26 f hdeg x₀ blocks hp

theorem no_bs_35_of_deg_le_8 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 8) (x₀ : Fin m → Bool) (blocks : Fin 35 → List (Fin m))
    (hp : IsSensitivePacking f x₀ blocks) : False :=
  blockSensitivity_lt_of_walsh_capacity R 8 35 Capacity.weights_d8 (by omega) (by omega) (by decide) Capacity.bound_d8_le_34 f hdeg x₀ blocks hp

theorem no_bs_43_of_deg_le_9 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 9) (x₀ : Fin m → Bool) (blocks : Fin 43 → List (Fin m))
    (hp : IsSensitivePacking f x₀ blocks) : False :=
  blockSensitivity_lt_of_walsh_capacity R 9 43 Capacity.weights_d9 (by omega) (by omega) (by decide) Capacity.bound_d9_le_42 f hdeg x₀ blocks hp

theorem no_bs_53_of_deg_le_10 {α : Type} (R : CharZeroCommRing α) {m : Nat}
    (f : BoolFun m) (hdeg : HasDegLeOver R f 10) (x₀ : Fin m → Bool) (blocks : Fin 53 → List (Fin m))
    (hp : IsSensitivePacking f x₀ blocks) : False :=
  blockSensitivity_lt_of_walsh_capacity R 10 53 Capacity.weights_d10 (by omega) (by omega) (by decide) Capacity.bound_d10_le_52 f hdeg x₀ blocks hp

/-- Exact `B_4 = 9` lower-bound witness: `NAE_3 ∘ NAE_3` has sensitivity `9` at `0^9` and
    multilinear degree `≤ 4` over EVERY `CharZeroCommRing` (including `ℝ`, `ℚ`, `ℤ`). -/
def nae3 (a b c : Bool) : Bool := !(a == b && b == c)

def nae3CompNae3 : BoolFun 9 := fun x =>
  nae3 (nae3 (x 0) (x 1) (x 2)) (nae3 (x 3) (x 4) (x 5)) (nae3 (x 6) (x 7) (x 8))

theorem nae3CompNae3_sens_9 : sensitivityAt nae3CompNae3 (zeroVec 9) = 9 := by decide

theorem nae3_poly_deg2 (i j k : Fin 9) :
    IsIntPolyDegLe 9 2 (fun x => boolInt (nae3 (x i) (x j) (x k))) := by
  have hi := isIntPolyDegLe_var 9 1 (by omega) i
  have hj := isIntPolyDegLe_var 9 1 (by omega) j
  have hk := isIntPolyDegLe_var 9 1 (by omega) k
  have h1 := isIntPolyDegLe_mono (by omega : 1 ≤ 2) (isIntPolyDegLe_add (isIntPolyDegLe_add hi hj) hk)
  have h2 := isIntPolyDegLe_add (isIntPolyDegLe_add (isIntPolyDegLe_mul hi hj) (isIntPolyDegLe_mul hi hk))
                (isIntPolyDegLe_mul hj hk)
  have h := isIntPolyDegLe_sub h1 h2
  exact let ⟨c, hc, heq⟩ := h; ⟨c, hc, fun x => by
    have hx := heq x
    dsimp only
    cases h1 : x i <;> cases h2 : x j <;> cases h3 : x k <;>
      simp [nae3, boolInt, h1, h2, h3] at hx ⊢ <;> exact hx⟩

theorem nae3CompNae3_deg_le_4 : HasMobiusDegLe nae3CompNae3 4 := by
  have g0 := nae3_poly_deg2 0 1 2
  have g1 := nae3_poly_deg2 3 4 5
  have g2 := nae3_poly_deg2 6 7 8
  have h1 := isIntPolyDegLe_mono (by omega : 2 ≤ 4) (isIntPolyDegLe_add (isIntPolyDegLe_add g0 g1) g2)
  have h2 := isIntPolyDegLe_add (isIntPolyDegLe_add (isIntPolyDegLe_mul g0 g1) (isIntPolyDegLe_mul g0 g2))
                (isIntPolyDegLe_mul g1 g2)
  have h := isIntPolyDegLe_sub h1 h2
  rcases h with ⟨c, hc, heq⟩
  exact hasMobiusDegLe_of_degLeOver intRing ⟨c, hc, fun x => by
    change boolInt (nae3CompNae3 x) = sumCubeRing intRing 9 (fun T => c T * monomialRing intRing 9 T x)
    have hsum : boolInt (nae3CompNae3 x) = sumCube 9 (fun T => c T * monomial 9 T x) := by
      have hx := heq x
      dsimp only [nae3CompNae3] at hx ⊢
      cases h1 : nae3 (x 0) (x 1) (x 2) <;>
        cases h2 : nae3 (x 3) (x 4) (x 5) <;>
        cases h3 : nae3 (x 6) (x 7) (x 8)
      all_goals
        rw [h1, h2, h3] at hx
        simp [nae3, boolInt] at hx ⊢
        exact hx
    change intRing.intCast (boolInt (nae3CompNae3 x)) = sumCubeRing intRing 9 (fun T => c T * monomialRing intRing 9 T x)
    rw [hsum, ← sumCubeRing_intCast intRing 9]
    refine sumCubeRing_congr intRing 9 _ _ (fun T => ?_)
    rw [monomialRing_eq_intCast intRing 9 T x]
    rfl⟩

#print axioms sensitivity_le_9_of_deg_le_4
#print axioms sensitivity_le_26_of_deg_le_7
#print axioms sensitivity_le_34_of_deg_le_8
#print axioms sensitivity_le_42_of_deg_le_9
#print axioms sensitivity_le_52_of_deg_le_10
#print axioms no_bs_53_of_deg_le_10
#print axioms nae3CompNae3_deg_le_4

end TrackQ.WalshEndToEnd