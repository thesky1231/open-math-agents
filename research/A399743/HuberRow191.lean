import Mathlib

namespace HuberRow191

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 66 distinct entries from row 191 equals Fibonacci(191). -/
theorem row191 :
    ∃ positive negative : Finset (Fin (191 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((191 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((191 : ℕ).choose k.val : ℤ)) = (Nat.fib 191 : ℤ) ∧
      positive.card + negative.card ≤ (191 + 2) / 3 + 2 := by
  let p : Finset (Fin 192) := {0, 4, 5, 11, 12, 16, 18, 20, 25, 27, 29, 32, 34, 38, 41, 42, 44, 45, 49, 51, 53, 56, 64, 67, 69, 79, 81, 82, 86, 90, 93, 95, 101, 109, 140, 159, 162, 171}
  let q : Finset (Fin 192) := {9, 10, 14, 28, 43, 46, 48, 52, 60, 61, 66, 70, 72, 74, 75, 76, 78, 83, 84, 88, 91, 94, 100, 103, 116, 143, 148, 181}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow191
