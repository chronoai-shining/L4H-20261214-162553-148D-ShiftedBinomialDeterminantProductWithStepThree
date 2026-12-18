import AlternantSeries

namespace StepThree

open PowerSeries

/-- The entry expression of the admitted determinant, before taking its determinant. -/
noncomputable def admittedEntry (x i j : ℕ) : ℚ :=
  let binomial (a k : ℤ) : ℚ :=
    if k < 0 then 0 else Ring.choose (a : ℚ) k.toNat
  let rowNumber : ℤ := i
  let columnShift : ℤ := 3 * (j : ℤ)
  let shift : ℤ := x
  (3 : ℚ)^(i+x)*binomial (rowNumber+columnShift-shift) columnShift +
    binomial (-rowNumber+columnShift-3*shift) columnShift

theorem admittedEntry_eq_row (x i j : ℕ) :
    admittedEntry x i j = row x i (3*j) := by
  unfold admittedEntry row left right binomAt
  have hs : ¬ (3 * (j : ℤ) < 0) := not_lt_of_ge (by positivity)
  simp only [ite_eq_right hs]
  have k : (3*(j : ℤ)).toNat = 3*j := by omega
  rw [k]
  push_cast
  rw [show (i : ℚ)+3*(j : ℚ)-(x : ℚ) = (i : ℚ)-x+3*(j : ℚ) by ring]
  rw [show -(i : ℚ)+3*(j : ℚ)-3*(x : ℚ) = -(i : ℚ)-3*(x : ℚ)+3*(j : ℚ) by ring]

theorem admittedEntry_alternant (x i j : ℕ) :
    admittedEntry x i j = coeff (3*j)
      (tPower (2*(x : ℤ)-1) *
        (alternantPoly (i+x)).eval₂ C (tPower 1+C 3*tPower (-1))) := by
  rw [← rowSeries_eval_alternant, coeff_rowSeries, admittedEntry_eq_row]

end StepThree

#print axioms StepThree.admittedEntry_alternant
