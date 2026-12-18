import ShiftedRows

namespace StepThree

theorem binomAt_two_backward (y : ℤ) (k : ℕ) :
    binomAt y (k+2) =
      binomAt (y+2) (k+2)-2*binomAt (y+2) (k+1)+binomAt (y+2) k := by
  have h₁ := binomAt_pascal y (k+1)
  have h₂ := binomAt_pascal (y+1) (k+1)
  have h₃ := binomAt_pascal (y+1) k
  rw [show y+1+1=y+2 by ring] at h₂ h₃
  change binomAt (y+1) (k+2) = binomAt y (k+2) + binomAt (y+1) (k+1) at h₁
  change binomAt (y+2) (k+2) = binomAt (y+1) (k+2) + binomAt (y+2) (k+1) at h₂
  change binomAt (y+2) (k+1) = binomAt (y+1) (k+1) + binomAt (y+2) k at h₃
  linarith only [h₁,h₂,h₃]

theorem row_shift (x i k : ℕ) :
    row (x+1) i (k+2) =
      row x (i+1) (k+2) - 2*row x (i+1) (k+1) + row x (i+1) k := by
  unfold row left right
  have lx : ((i : ℤ)-((x+1 : ℕ):ℤ))+2 = ((i+1 : ℕ):ℤ)-x := by push_cast; ring
  have rx : (-(i : ℤ)-3*((x+1 : ℕ):ℤ))+2 = -((i+1 : ℕ):ℤ)-3*(x : ℤ) := by push_cast; ring
  have l := binomAt_two_backward ((i : ℤ)-((x+1 : ℕ):ℤ)) k
  have r := binomAt_two_backward (-(i : ℤ)-3*((x+1 : ℕ):ℤ)) k
  rw [lx] at l
  rw [rx] at r
  rw [show i+(x+1)=i+1+x by omega]
  linear_combination (3 : ℚ)^(i+1+x) * l + r

end StepThree

#print axioms StepThree.row_shift
