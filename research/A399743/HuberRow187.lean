import Mathlib

namespace HuberRow187

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 65 distinct entries from row 187 equals Fibonacci(187). -/
theorem row187 :
    ∃ positive negative : Finset (Fin (187 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((187 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((187 : ℕ).choose k.val : ℤ)) = (Nat.fib 187 : ℤ) ∧
      positive.card + negative.card ≤ (187 + 2) / 3 + 2 := by
  let p : Finset (Fin 188) := {1, 3, 10, 18, 22, 27, 28, 29, 33, 37, 39, 45, 48, 52, 61, 63, 64, 69, 74, 83, 84, 89, 93, 98, 104, 118, 139, 154, 159, 165, 169, 184}
  let q : Finset (Fin 188) := {0, 2, 6, 16, 20, 23, 30, 31, 38, 43, 46, 51, 53, 56, 58, 59, 62, 65, 68, 76, 86, 87, 90, 92, 101, 122, 128, 129, 134, 164, 167, 185, 187}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow187
