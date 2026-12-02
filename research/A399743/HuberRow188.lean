import Mathlib

namespace HuberRow188

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 64 distinct entries from row 188 equals Fibonacci(188). -/
theorem row188 :
    ∃ positive negative : Finset (Fin (188 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((188 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((188 : ℕ).choose k.val : ℤ)) = (Nat.fib 188 : ℤ) ∧
      positive.card + negative.card ≤ (188 + 2) / 3 + 2 := by
  let p : Finset (Fin 189) := {0, 1, 5, 6, 8, 11, 15, 17, 20, 21, 25, 26, 27, 28, 37, 50, 51, 54, 58, 66, 67, 68, 72, 74, 75, 77, 81, 87, 107, 111, 122, 173, 183}
  let q : Finset (Fin 189) := {3, 7, 9, 12, 19, 24, 29, 34, 38, 42, 44, 45, 47, 49, 53, 55, 56, 59, 62, 63, 65, 69, 82, 90, 123, 125, 144, 150, 159, 164, 176}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow188
