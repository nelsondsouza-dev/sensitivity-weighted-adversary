import TrackQProofs.Common

/-
Pure-kernel Lean 4.37.1 verification of the integer Walsh-capacity sensitivity
and block-sensitivity upper bounds B_4 <= 9, B_5 <= 14, B_6 <= 20, B_7 <= 26,
B_8 <= 34, B_9 <= 42, and B_10 <= 52.
-/

namespace TrackQ.Capacity

def weights_d4 : List (Nat × Int) := [(1, 200), (2, -135)]
theorem bound_d4_le_9 : checkWalshCapacity 4 10 weights_d4 = true := by decide

def weights_d5 : List (Nat × Int) := [(1, 343359), (2, -238636), (5, 2133), (13, 29457), (15, -12313)]
theorem bound_d5_le_14 : checkWalshCapacity 5 15 weights_d5 = true := by decide

def weights_d6 : List (Nat × Int) := [(1, 1000125), (2, -797596), (6, 130442), (19, -10096), (21, 971)]
theorem bound_d6_le_20 : checkWalshCapacity 6 21 weights_d6 = true := by decide

def weights_d7 : List (Nat × Int) := [(1, 2168775), (2, -1717591), (6, 304442), (21, -85045), (25, 72047), (27, -26314)]
theorem bound_d7_le_26 : checkWalshCapacity 7 27 weights_d7 = true := by decide

def weights_d8 : List (Nat × Int) := [(1, 5574707), (2, -4577719), (6, 1020217), (13, -256964), (29, 42601), (33, -27638), (35, 8617)]
theorem bound_d8_le_34 : checkWalshCapacity 8 35 weights_d8 = true := by decide

def weights_d9 : List (Nat × Int) := [(1, 12153582), (2, -9907122), (6, 2176116), (13, -589700), (30, 217598), (37, -253912), (41, 192795), (43, -69366)]
theorem bound_d9_le_42 : checkWalshCapacity 9 43 weights_d9 = true := by decide

def weights_d10 : List (Nat × Int) := [(1, 28530378), (2, -23318793), (6, 5214802), (13, -1586659), (26, 486494), (40, -334415), (47, 336519), (52, -384343), (53, 237871)]
theorem bound_d10_le_52 : checkWalshCapacity 10 53 weights_d10 = true := by decide

theorem all_walsh_bounds :
    checkWalshCapacity 4 10 weights_d4 = true ∧
    checkWalshCapacity 5 15 weights_d5 = true ∧
    checkWalshCapacity 6 21 weights_d6 = true ∧
    checkWalshCapacity 7 27 weights_d7 = true ∧
    checkWalshCapacity 8 35 weights_d8 = true ∧
    checkWalshCapacity 9 43 weights_d9 = true ∧
    checkWalshCapacity 10 53 weights_d10 = true := by
  exact ⟨bound_d4_le_9, bound_d5_le_14, bound_d6_le_20, bound_d7_le_26,
         bound_d8_le_34, bound_d9_le_42, bound_d10_le_52⟩

#print axioms all_walsh_bounds

end TrackQ.Capacity
