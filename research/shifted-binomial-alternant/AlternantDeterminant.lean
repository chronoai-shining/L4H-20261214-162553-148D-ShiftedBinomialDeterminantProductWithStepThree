import GeneratingAlternant

namespace StepThree

open Polynomial

noncomputable def normalizedAlternant (n : ℕ) : ℚ[X] :=
  if n = 0 then 1 else alternantPoly n

theorem normalizedAlternant_monic (n : ℕ) : (normalizedAlternant n).Monic := by
  by_cases hz : n=0
  · simp [normalizedAlternant,hz]
  · rw [normalizedAlternant,ite_eq_right hz]
    exact (alternantPoly_degree_monic n).2 (Nat.pos_of_ne_zero hz)

theorem normalizedAlternant_degree (n : ℕ) : (normalizedAlternant n).natDegree = n := by
  by_cases hz : n=0
  · simp [normalizedAlternant,hz]
  · rw [normalizedAlternant,ite_eq_right hz]
    exact (alternantPoly_degree_monic n).1

theorem unshifted_generating_determinant {n : ℕ} (hn : 0 < n) (t : Fin n → ℚ)
    (nonzero : ∀ j, t j ≠ 0) :
    (Matrix.of (fun (i j : Fin n) => (t j)^i.val+(3/t j)^i.val)).det =
      2 * (Matrix.vandermonde (fun j => t j + 3/t j)).det := by
  let s (j : Fin n) := t j+3/t j
  let p (i : Fin n) := normalizedAlternant i.val
  let factors (i : Fin n) : ℚ := if i.val=0 then 2 else 1
  let m : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i j => (p j).eval (s i))
  have detNormalized : (Matrix.vandermonde s).det = m.det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde s p
      (fun i => normalizedAlternant_degree i.val) (fun i => normalizedAlternant_monic i.val)
  have hM : Matrix.of (fun (i j : Fin n) => (t j)^i.val+(3/t j)^i.val) =
      Matrix.diagonal factors * m.transpose := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (t j)^i.val+(3/t j)^i.val = factors i * (p i).eval (s j)
    rw [← alternantPoly_eval (t j) (nonzero j)]
    by_cases hz : i.val=0
    · simp [factors,p,normalizedAlternant,hz,alternantPoly]
    · simp [factors,p,normalizedAlternant,hz,s]
  have d : (Matrix.diagonal factors).det = 2 := by
    rw [Matrix.det_diagonal]
    let zero : Fin n := ⟨0,hn⟩
    rw [Finset.prod_eq_single zero]
    · simp [factors,zero]
    · intro i hi hne
      have hi' : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [factors,hi']
    · simp
  rw [hM, Matrix.det_mul, d, Matrix.det_transpose, ← detNormalized]

end StepThree

#print axioms StepThree.unshifted_generating_determinant
