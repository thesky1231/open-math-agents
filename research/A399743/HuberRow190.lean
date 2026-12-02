import Mathlib

namespace HuberRow190

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 66 distinct entries from row 190 equals Fibonacci(190). -/
theorem row190 :
    ∃ positive negative : Finset (Fin (190 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((190 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((190 : ℕ).choose k.val : ℤ)) = (Nat.fib 190 : ℤ) ∧
      positive.card + negative.card ≤ (190 + 2) / 3 + 2 := by
  let p : Finset (Fin 191) := {1, 2, 4, 8, 9, 11, 15, 17, 19, 26, 31, 39, 42, 44, 45, 49, 57, 59, 63, 67, 70, 73, 74, 76, 78, 89, 90, 112, 116, 131, 145, 151, 173}
  let q : Finset (Fin 191) := {5, 10, 12, 20, 23, 24, 29, 33, 34, 36, 41, 46, 48, 51, 53, 55, 56, 64, 65, 75, 79, 81, 83, 85, 88, 107, 125, 134, 137, 139, 161, 167, 178}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow190
