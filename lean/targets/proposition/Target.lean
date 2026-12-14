import Mathlib

def wishpool_target_prop : Prop :=
  let binomial (a k : ℤ) : ℚ :=
    if k < 0 then 0 else Ring.choose (a : ℚ) k.toNat
  let shiftedMatrix (x n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
    fun i j =>
      let row : ℤ := (i.val : ℤ)
      let columnShift : ℤ := 3 * (j.val : ℤ)
      let shift : ℤ := (x : ℤ)
      (3 : ℚ) ^ (i.val + x) * binomial (row + columnShift - shift) columnShift
        + binomial (-row + columnShift - 3 * shift) columnShift
  let rising (a : ℚ) (k : ℕ) : ℚ :=
    Finset.prod (Finset.range k) (fun h => a + (h : ℚ))
  let muOne (x : ℕ) : ℚ :=
    if x % 3 = 1 then 2 else 1
  let xi (x : ℕ) : ℚ :=
    Finset.prod (Finset.Icc 2 x) fun i =>
      (3 * (Nat.factorial (i - 1) : ℚ) * (Nat.factorial (4 * i - 4) : ℚ)
        * (Nat.factorial (4 * i - 3) : ℚ)) /
      (2 * (Nat.factorial (3 * i - 3) : ℚ) ^ 2 * (Nat.factorial (3 * i - 2) : ℚ))
  let sizeProduct (n : ℕ) : ℚ :=
    Finset.prod (Finset.Icc 1 n) fun i =>
      ((2 : ℚ) ^ (i - 1) * (Nat.factorial (4 * i - 4) : ℚ)) /
      ((Nat.factorial (3 * i - 3) : ℚ) * rising (((i : ℚ) + 1) / 3) (i - 1))
  ∀ x n : ℕ, 1 ≤ n → x ≤ n →
    Matrix.det (shiftedMatrix x n) =
      2 * muOne x * xi x * (-1 : ℚ) ^ (x / 3) * sizeProduct n
