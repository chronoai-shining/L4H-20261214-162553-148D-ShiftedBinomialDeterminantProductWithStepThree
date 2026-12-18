import ShiftedRows

namespace StepThree

open PowerSeries

noncomputable def tPower (k : ℤ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℚ (k : ℚ))

theorem tPower_add (a b : ℤ) : tPower (a+b) = tPower a * tPower b := by
  simp [tPower,PowerSeries.binomialSeries_add]

theorem coeff_tPower (y : ℤ) (k : ℕ) :
    coeff k (tPower (-(y+1))) = binomAt y k := by
  unfold tPower binomAt
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  push_cast
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul]
  rw [show (↑(Int.negOnePow k) : ℚ) = (-1 : ℚ)^k from Int.cast_negOnePow_natCast ℚ k]
  rw [show ((y : ℚ)+1+k-1) = (y : ℚ)+k by ring]
  rw [← mul_assoc, ← mul_pow]
  norm_num

noncomputable def rowSeries (x i : ℕ) : PowerSeries ℚ :=
  C ((3 : ℚ)^(i+x)) * tPower ((x : ℤ)-(i : ℤ)-1) + tPower ((i : ℤ)+3*(x : ℤ)-1)

theorem coeff_rowSeries (x i k : ℕ) : coeff k (rowSeries x i) = row x i k := by
  unfold rowSeries row left right
  rw [map_add, coeff_C_mul]
  have l : ((x : ℤ)-(i : ℤ)-1) = -(((i : ℤ)-(x : ℤ))+1) := by ring
  have r : ((i : ℤ)+3*(x : ℤ)-1) = -((-(i : ℤ)-3*(x : ℤ))+1) := by ring
  rw [l,r,coeff_tPower,coeff_tPower]

theorem rowSeries_factor (x i : ℕ) :
    rowSeries x i =
      tPower (2*(x : ℤ)-1) *
        (tPower ((i : ℤ)+(x : ℤ)) +
          C ((3 : ℚ)^(i+x)) * tPower (-((i : ℤ)+(x : ℤ)))) := by
  unfold rowSeries
  rw [mul_add,mul_left_comm (tPower (2*(x : ℤ)-1))
    (C ((3 : ℚ)^(i+x))), ← tPower_add, ← tPower_add]
  have h₁ : 2*(x : ℤ)-1 + ((i : ℤ)+(x : ℤ)) = i+3*(x : ℤ)-1 := by ring
  have h₂ : 2*(x : ℤ)-1 + -((i : ℤ)+(x : ℤ)) = (x : ℤ)-i-1 := by ring
  rw [h₁,h₂,add_comm]

end StepThree

#print axioms StepThree.coeff_rowSeries
#print axioms StepThree.rowSeries_factor
