/-
Pure-kernel Lean 4.37.1 utilities (zero Mathlib, zero sorry, zero custom axioms,
zero native_decide) for exact integer/rational verification of sensitivity ceilings,
Bareiss positive-definite Gram certificates, and Gershgorin operator-norm bounds.
-/

namespace TrackQ

/-- Tail-recursive exact integer dot product (avoids stack/recursion depth limits). -/
def dotIntAcc (acc : Int) : List Int → List Int → Int
  | x :: xs, y :: ys => dotIntAcc (acc + x * y) xs ys
  | _, _ => acc

def dotInt (xs ys : List Int) : Int := dotIntAcc 0 xs ys

/-- Exact rational dot product. -/
def dotRat : List Rat → List Rat → Rat
  | x :: xs, y :: ys => x * y + dotRat xs ys
  | _, _ => 0

/-- Exact integer squared Euclidean norm. -/
def normSqInt (v : List Int) : Int := dotInt v v

/-- Exact rational squared Euclidean norm. -/
def normSqRat (v : List Rat) : Rat := dotRat v v

/-- Tail-recursive matrix-vector product for integer matrices. -/
def matVecIntAcc (v : List Int) (acc : List Int) : List (List Int) → List Int
  | [] => acc.reverse
  | row :: rs => matVecIntAcc v (dotInt row v :: acc) rs

def matVecInt (M : List (List Int)) (v : List Int) : List Int :=
  matVecIntAcc v [] M

/-- Check exact symmetry of a square integer matrix. -/
def isSymmInt (M : List (List Int)) : Bool :=
  let n := M.length
  M.all (fun row => row.length == n) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      ((M.getD i []).getD j 0) == ((M.getD j []).getD i 0)))

/-- One step of integer-scaled quadratic form on integer matrices with rational vectors. -/
def quadForm (M : List (List Int)) (v : List Rat) : Rat :=
  dotRat v (M.map (fun row => dotRat (row.map (Int.cast : Int → Rat)) v))

theorem dotRat_nil_l (ys : List Rat) : dotRat [] ys = 0 := rfl
theorem dotRat_nil_r (xs : List Rat) : dotRat xs [] = 0 := by
  cases xs <;> rfl

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total (a := 0) (b := x)) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by
      rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg] at hx ⊢
      simpa [Rat.zero_add, Rat.add_zero, Rat.neg_zero] using hx
    have hsq : (-x) * (-x) = x * x := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← hsq]
    exact Rat.mul_nonneg hneg hneg

theorem normSqRat_nonneg (v : List Rat) : 0 ≤ normSqRat v := by
  induction v with
  | nil => decide
  | cons x xs ih =>
    change 0 ≤ x * x + normSqRat xs
    exact Rat.add_nonneg (rat_sq_nonneg x) ih

/-- Extract row 0 tail `c` and trailing submatrix `sub` of a matrix. -/
def splitFirst (M : List (List Int)) : Option (Int × List Int × List (List Int)) :=
  match M with
  | [] => none
  | r0 :: rs =>
    match r0 with
    | [] => none
    | p :: c =>
      some (p, c, rs.map (fun r => r.tail))

/-- Check that `M` is symmetric of size `n` and its first column matches `p :: c`. -/
def headColOf (M : List (List Int)) : List Int :=
  match M with
  | [] => []
  | _ :: rs => rs.map (fun r => r.headD 0)

/-- Fast structural row-column check for one Bareiss step (avoids O(n) `getD` indexing). -/
def checkSchurRow (prev p ci : Int) (c : List Int) (subRow : List Int) : Option (List Int) :=
  match c, subRow with
  | [], [] => some []
  | cj :: cs, aij :: as =>
    let num := p * aij - ci * cj
    if num % prev == 0 then
      match checkSchurRow prev p ci cs as with
      | some rest => some (num / prev :: rest)
      | none => none
    else none
  | _, _ => none

def checkSchurRows (prev p : Int) (cFull : List Int) : List Int → List (List Int) → Option (List (List Int))
  | [], [] => some []
  | ci :: cs, (col0 :: subRow) :: rs =>
    if col0 != ci then none
    else
      match checkSchurRow prev p ci cFull subRow, checkSchurRows prev p cFull cs rs with
      | some r, some rest => some (r :: rest)
      | _, _ => none
  | _, _ => none

/-- One exact integer Bareiss Schur-complement step check (linear structural scan). -/
def bareissStep (prev : Int) (M : List (List Int)) : Option (Int × List (List Int)) :=
  match M with
  | (p :: c) :: rs =>
    if p ≤ 0 || prev ≤ 0 then none
    else
      match checkSchurRows prev p c c rs with
      | some S => some (p, S)
      | none => none
  | _ => none

/-- Full Bareiss positive-definiteness checker (pure Bool, kernel-reducible). -/
def isBareissPD (M : List (List Int)) : Bool :=
  isSymmInt M && go 1 M.length M
where
  go (prev : Int) : Nat → List (List Int) → Bool
    | 0, [] => true
    | n + 1, A =>
      match bareissStep prev A with
      | none => false
      | some (p, S) => go p n S
    | _, _ => false

/-- Linear-time exact symmetry check via transpose comparison. -/
def transposeAux : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | k + 1, rows =>
    (rows.map (fun r => r.headD 0)) :: transposeAux k (rows.map List.tail)

def isSymmFast (M : List (List Int)) : Bool :=
  let n := M.length
  M.all (fun r => r.length == n) && (transposeAux n M == M)

/-- Fast Bareiss PD checker using transpose symmetry check and structural Schur scans. -/
def isBareissPDFast (M : List (List Int)) : Bool :=
  isSymmFast M && isBareissPD.go 1 M.length M

/-- Tail-recursive row-by-row Gershgorin check (avoids recursion-depth limits). -/
def gershgorinRowSumAcc (H2 : Int) (i : Nat) (fi li : List Int) (acc : Int) : Nat → List (List Int) → List (List Int) → Int
  | j, fj :: frest, lj :: lrest =>
    let eij := (if i == j then H2 else 0) - dotInt fi fj - dotInt li lj
    gershgorinRowSumAcc H2 i fi li (acc + (eij.natAbs : Int)) (j + 1) frest lrest
  | _, _, _ => acc

def checkBlockGershgorinFast (F L : List (List Int)) (H limit : Int) : Bool :=
  if F.length != L.length || H < 0 || limit < 0 then false
  else
    let H2 := H * H
    let lim2 := limit * limit
    go H2 lim2 F L 0 F L
where
  go (H2 lim2 : Int) (Fall Lall : List (List Int)) : Nat → List (List Int) → List (List Int) → Bool
    | _, [], [] => true
    | i, fi :: frest, li :: lrest =>
      H2 + gershgorinRowSumAcc H2 i fi li 0 0 Fall Lall ≤ lim2 &&
      go H2 lim2 Fall Lall (i + 1) frest lrest
    | _, _, _ => false

/-- Check a slice of rows `[start, start+count)` of Gershgorin condition (supports splitting large arcs). -/
def checkBlockGershgorinRange (F L : List (List Int)) (H limit : Int) (start count : Nat) : Bool :=
  if F.length != L.length || H < 0 || limit < 0 then false
  else
    let H2 := H * H
    let lim2 := limit * limit
    go H2 lim2 F L start (F.drop start) (L.drop start) count
where
  go (H2 lim2 : Int) (Fall Lall : List (List Int)) : Nat → List (List Int) → List (List Int) → Nat → Bool
    | _, _, _, 0 => true
    | i, fi :: frest, li :: lrest, c + 1 =>
      H2 + gershgorinRowSumAcc H2 i fi li 0 0 Fall Lall ≤ lim2 &&
      go H2 lim2 Fall Lall (i + 1) frest lrest c
    | _, _, _, _ => true

/-- Check equality `p * q_i * q_j` Schur-complement certificate for a single step:
    returns `(p, S)` directly from the witness matrix without relying on division proofs
    at the theorem boundary, checking `prev * S[i,j] = p * sub[i,j] - c[i] * c[j]`. -/
def bareissStepOk (prev : Int) (M : List (List Int)) (p : Int) (S : List (List Int)) : Bool :=
  match M with
  | (p0 :: c) :: rs =>
    let k := rs.length
    p0 == p && 0 < p && 0 < prev &&
    c.length == k && S.length == k &&
    S.all (fun row => row.length == k) &&
    rs.all (fun r => r.length == k + 1) &&
    (List.range k).all (fun i =>
      (rs.getD i []).getD 0 0 == c.getD i 0) &&
    (List.range k).all (fun i =>
      (List.range k).all (fun j =>
        prev * (S.getD i []).getD j 0 ==
          p * (rs.getD i []).getD (j + 1) 0 - c.getD i 0 * c.getD j 0))
  | _ => false

/-- Check exact integer binomial coefficient via Pascal's recurrence? No:
    use fast iterative multiplicative formula `(n * (n-1) * ... * (n-k+1)) / k!`. -/
def fallPow (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n - k) * fallPow n k

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def chooseFast (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    fallPow n k' / fact k'

/-- Scaled Krawtchouk numerator: `binom(n, k) * K(n, k, j)`. -/
def krawtchoukNum (n k j : Nat) : Int :=
  (List.range (min j k + 1)).foldl
    (fun acc i =>
      let term : Int := (chooseFast j i * chooseFast (n - j) (k - i) : Int)
      if i % 2 == 0 then acc + term else acc - term)
    0

/-- Check exact Walsh-capacity inequality for `(d, n, weights)` cleared of denominators. -/
def checkWalshCapacity (d n : Nat) (weights : List (Nat × Int)) : Bool :=
  let denoms := weights.map (fun (k, _) => (chooseFast n k : Int))
  let D : Int := denoms.foldl (fun acc x => acc * x) 1
  let w1 : Int := weights.foldl (fun acc (k, c) => if k == 1 then acc + c else acc) 0
  let mu (j : Nat) : Int :=
    weights.foldl (fun acc (k, c) =>
      let kn := krawtchoukNum n k j
      let ck := (chooseFast n k : Int)
      -- c * (kn/ck - 1) * D = c * (kn - ck) * (D / ck)
      acc + c * (kn - ck) * (D / ck)) 0
  let mu0 := mu 0
  let M : Int := (List.range d).foldl (fun acc j' =>
    let v := (mu (j' + 1)).natAbs
    max acc (v : Int)) 0
  let negSum : Int := weights.foldl (fun acc (k, c) =>
    if k != 1 && c < 0 then acc + c else acc) 0
  let lower : Int := (2 ^ d : Int) * (w1 + negSum) * D
  let budget : Int := (2 ^ (2 * d - 2) : Int) * M
  D > 0 && mu0 == 0 && lower > budget

/-- Compute exact `E = H^2 I - F F^T - L L^T` row-by-row for Gershgorin bound check.
    `F` is `m × k`, `L` is `m × m` lower-triangular (rows may be stored as length `i+1`). -/
def checkBlockGershgorin (F : List (List Int)) (L : List (List Int)) (H limit : Int) : Bool :=
  let m := F.length
  if L.length != m || H < 0 || limit < 0 then false
  else
    let H2 := H * H
    let lim2 := limit * limit
    let rowErrOk := (List.range m).all (fun i =>
      let fi := F.getD i []
      let li := L.getD i []
      let rowAbsSum := (List.range m).foldl (fun acc j =>
        let fj := F.getD j []
        let lj := L.getD j []
        let ff := dotInt fi fj
        let ll := dotInt li lj
        let eij := (if i == j then H2 else 0) - ff - ll
        acc + (eij.natAbs : Int)) 0
      H2 + rowAbsSum ≤ lim2)
    rowErrOk

end TrackQ
