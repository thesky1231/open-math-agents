import Mathlib

namespace HuberRow192

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 65 distinct entries from row 192 equals Fibonacci(192). -/
theorem row192 :
    ∃ positive negative : Finset (Fin (192 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((192 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((192 : ℕ).choose k.val : ℤ)) = (Nat.fib 192 : ℤ) ∧
      positive.card + negative.card ≤ (192 + 2) / 3 + 2 := by
  let p : Finset (Fin 193) := {1, 7, 10, 11, 18, 22, 26, 30, 36, 38, 46, 50, 51, 56, 59, 61, 68, 70, 71, 79, 83, 89, 91, 92, 100, 101, 103, 109, 121, 170, 182}
  let q : Finset (Fin 193) := {8, 9, 15, 17, 20, 27, 39, 42, 43, 54, 55, 57, 60, 62, 66, 72, 73, 75, 78, 80, 81, 86, 88, 93, 95, 99, 104, 106, 112, 119, 130, 153, 165, 172}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow192
