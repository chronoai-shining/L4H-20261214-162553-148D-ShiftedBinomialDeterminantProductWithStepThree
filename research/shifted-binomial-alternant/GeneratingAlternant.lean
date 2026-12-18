import ShiftedRows

namespace StepThree

open Polynomial

noncomputable def alternantPoly : ℕ → ℚ[X]
  | 0 => 2
  | 1 => X
  | n+2 => X * alternantPoly (n+1) - 3 * alternantPoly n

theorem alternantPoly_eval (t : ℚ) (ht : t ≠ 0) (n : ℕ) :
    (alternantPoly n).eval (t+3/t) = t^n + (3/t)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [alternantPoly]
  | one => simp [alternantPoly]
  | more n e₀ e₁ =>
    simp only [alternantPoly, eval_sub, eval_mul, eval_X, eval_ofNat, e₀, e₁, pow_succ]
    field_simp
    ring

theorem alternantPoly_degree_monic (n : ℕ) :
    (alternantPoly n).natDegree = n ∧ (0 < n → (alternantPoly n).Monic) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [alternantPoly]
  | one => simp [alternantPoly, monic_X]
  | more n e₀ e₁ =>
    have left : (X * alternantPoly (n+1)).Monic := monic_X.mul (e₁.2 (by omega))
    have degree_left : (X * alternantPoly (n+1)).natDegree = n+2 := by
      rw [natDegree_X_mul (e₁.2 (by omega)).ne_zero, e₁.1]
    have degree_right : ((3 : ℚ[X]) * alternantPoly n).natDegree ≤ n := by
      exact (natDegree_mul_le).trans (by simp [e₀.1])
    have order : ((3 : ℚ[X]) * alternantPoly n).natDegree <
        (X * alternantPoly (n+1)).natDegree := by omega
    constructor
    · simp only [alternantPoly, natDegree_sub_eq_left_of_natDegree_lt order, degree_left]
    · intro _
      rw [alternantPoly]
      apply left.sub_of_left
      rw [degree_eq_natDegree left.ne_zero]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast order)

end StepThree

#print axioms StepThree.alternantPoly_eval
#print axioms StepThree.alternantPoly_degree_monic
