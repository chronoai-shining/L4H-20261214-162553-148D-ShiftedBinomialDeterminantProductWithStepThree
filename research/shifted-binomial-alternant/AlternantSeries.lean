import RowPowerSeries
import GeneratingAlternant

namespace StepThree

open PowerSeries

theorem tPower_zero : tPower 0 = 1 := by simp [tPower]

theorem tPower_nat (k : ℕ) : tPower k = tPower 1 ^ k := by
  induction k with
  | zero => simp [tPower_zero]
  | succ k ih =>
    rw [Nat.cast_succ,tPower_add,ih,pow_succ]

theorem tPower_neg_nat (k : ℕ) : tPower (-(k : ℤ)) = tPower (-1) ^ k := by
  induction k with
  | zero => simp [tPower_zero]
  | succ k ih =>
    rw [Nat.cast_succ,neg_add,tPower_add,ih,pow_succ]

theorem eval_alternantSeries (n : ℕ) :
    (alternantPoly n).eval₂ C (tPower 1 + C 3 * tPower (-1)) =
      (tPower 1)^n + (C 3 * tPower (-1))^n := by
  let u := tPower 1
  let v : PowerSeries ℚ := C 3 * tPower (-1)
  have prod : u*v = C 3 := by
    change tPower 1*(C 3*tPower (-1)) = C 3
    rw [mul_left_comm, ← tPower_add]
    norm_num [tPower_zero]
  change (alternantPoly n).eval₂ C (u+v)=u^n+v^n
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [alternantPoly]
    norm_num
  | one => simp [alternantPoly]
  | more n h₀ h₁ =>
    simp only [alternantPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat, h₀,h₁, pow_succ]
    rw [show (3 : PowerSeries ℚ) = C 3 by simp only [map_ofNat], ←prod]
    ring

theorem rowSeries_eval_alternant (x i : ℕ) :
    rowSeries x i = tPower (2*(x : ℤ)-1) *
      (alternantPoly (i+x)).eval₂ C (tPower 1+C 3*tPower (-1)) := by
  rw [rowSeries_factor, eval_alternantSeries, mul_pow, ←tPower_nat, ←tPower_neg_nat, ←map_pow]
  push_cast
  rfl

end StepThree

#print axioms StepThree.rowSeries_eval_alternant
