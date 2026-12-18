import ShiftedRows

namespace StepThree

theorem binomAt_swap {k : ℕ} (i : ℕ) : binomAt (i : ℤ) k =
    Ring.choose ((i : ℚ)+k) i := by
  unfold binomAt
  push_cast
  rw [← Nat.cast_add, Ring.choose_natCast, Ring.choose_natCast]
  have h := Nat.choose_symm (by omega : k ≤ i+k)
  simpa only [show i+k-k=i by omega] using congrArg (fun n : ℕ => (n : ℚ)) h.symm

theorem row_tail (x i j : ℕ) (hix : x ≤ i) (hj : i+3*x ≤ 3*j) :
    row x i (3*j) =
      (3 : ℚ)^(i+x)*Ring.choose ((i-x : ℕ) + (3*j : ℕ) : ℚ) (i-x) +
        if i+3*x=0 then 1 else 0 := by
  have sub : (i : ℤ)-(x : ℤ) = ((i-x : ℕ) : ℤ) := by exact_mod_cast (Nat.cast_sub (R := ℤ) hix).symm
  have leftEq : left x i (3*j) =
      (3 : ℚ)^(i+x)*Ring.choose ((i-x : ℕ) + (3*j : ℕ) : ℚ) (i-x) := by
    unfold left
    rw [sub,binomAt_swap]
  have rightEq : right x i (3*j) = if i+3*x=0 then 1 else 0 := by
    by_cases hz : i+3*x=0
    · have hi : i=0 := by omega
      have hx : x=0 := by omega
      subst i
      subst x
      unfold right binomAt
      simp only [Int.cast_zero, Nat.cast_zero, neg_zero, mul_zero, sub_zero, zero_add,
        Ring.choose_natCast, Nat.choose_self, Nat.cast_one, ite_eq_left]
    · rw [ite_eq_right hz]
      apply binomAt_vanish
      · omega
      · exact_mod_cast (show (0 : ℤ) ≤ -(i : ℤ)-3*(x : ℤ)+((3*j : ℕ) : ℤ) by omega)
  rw [row,leftEq,rightEq]

end StepThree

#print axioms StepThree.row_tail
