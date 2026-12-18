import Mathlib

namespace StepThree

noncomputable def binomAt (y : ℤ) (k : ℕ) : ℚ := Ring.choose ((y : ℚ) + k) k

theorem binomAt_pascal (y : ℤ) (k : ℕ) :
    binomAt (y+1) (k+1) = binomAt y (k+1) + binomAt (y+1) k := by
  unfold binomAt
  push_cast
  rw [show ((y : ℚ)+1+((k : ℚ)+1)) = (y : ℚ)+((k : ℚ)+1)+1 by ring]
  rw [Ring.choose_succ_succ]
  rw [show ((y : ℚ)+1+(k : ℚ)) = (y : ℚ)+(k+1) by ring]
  ring

noncomputable def left (x i k : ℕ) : ℚ :=
  (3 : ℚ)^(i+x) * binomAt ((i : ℤ)-x) k

noncomputable def right (x i k : ℕ) : ℚ :=
  binomAt (-(i : ℤ)-3*(x : ℤ)) k

noncomputable def row (x i k : ℕ) : ℚ := left x i k + right x i k

theorem left_pascal (x i k : ℕ) :
    left x (i+1) (k+1) - left x (i+1) k = 3 * left x i (k+1) := by
  have he : ((i+1 : ℕ) : ℤ)-(x : ℤ) = (i : ℤ)-x+1 := by push_cast; ring
  unfold left
  rw [he,binomAt_pascal]
  rw [show i+1+x=(i+x)+1 by omega, pow_succ]
  ring

theorem right_pascal (x i k : ℕ) :
    right x (i+1) (k+1) = right x i (k+1) - right x i k := by
  have he : (-((i+1 : ℕ) : ℤ)-3*(x : ℤ))+1 = -(i : ℤ)-3*(x : ℤ) := by
    push_cast
    ring
  have hp := binomAt_pascal (-((i+1 : ℕ) : ℤ)-3*(x : ℤ)) k
  rw [he] at hp
  unfold right
  linarith only [hp]

theorem row_recurrence (x i k : ℕ) :
    row x (i+2) (k+2) - row x (i+2) (k+1) =
      4*row x (i+1) (k+2)-2*row x (i+1) (k+1)+row x (i+1) k -
        3*row x i (k+2)+3*row x i (k+1) := by
  unfold row
  have l₁ := left_pascal x (i+1) (k+1)
  have l₂ := left_pascal x i (k+1)
  have l₃ := left_pascal x i k
  have r₁ := right_pascal x (i+1) (k+1)
  have r₂ := right_pascal x (i+1) k
  have r₃ := right_pascal x i (k+1)
  change left x (i+2) (k+2) - left x (i+2) (k+1) = 3 * left x (i+1) (k+2) at l₁
  change left x (i+1) (k+2) - left x (i+1) (k+1) = 3 * left x i (k+2) at l₂
  change right x (i+2) (k+2) = right x (i+1) (k+2) - right x (i+1) (k+1) at r₁
  change right x (i+2) (k+1) = right x (i+1) (k+1) - right x (i+1) k at r₂
  change right x (i+1) (k+2) = right x i (k+2) - right x i (k+1) at r₃
  linarith only [l₁,l₂,l₃,r₁,r₂,r₃]

theorem binomAt_vanish {y : ℤ} {k : ℕ} (negative : y < 0) (above : 0 ≤ y+k) :
    binomAt y k = 0 := by
  have he : ((y : ℚ)+(k : ℚ)) = ((y+(k : ℤ)).toNat : ℕ) := by
    exact_mod_cast (Int.toNat_of_nonneg above).symm
  unfold binomAt
  rw [he,Ring.choose_natCast,Nat.choose_eq_zero_of_lt (by omega : (y+(k : ℤ)).toNat < k)]
  rfl

theorem row_vanish_in_upper_right {x i j : ℕ} (hix : i < x) (hjx : x ≤ j)
    (gap : i ≤ 3*(j-x)) : row x i (3*j) = 0 := by
  have hneg : (i : ℤ)-x < 0 := by omega
  have hpos : 0 ≤ (i : ℤ)-x+((3*j : ℕ) : ℤ) := by omega
  have hrneg : -(i : ℤ)-3*(x : ℤ) < 0 := by omega
  have hrpos : 0 ≤ -(i : ℤ)-3*(x : ℤ)+((3*j : ℕ) : ℤ) := by omega
  simp [row,left,right,binomAt_vanish hneg hpos,binomAt_vanish hrneg hrpos]

end StepThree

#print axioms StepThree.row_recurrence
#print axioms StepThree.row_vanish_in_upper_right
