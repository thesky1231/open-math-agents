import Mathlib

namespace HuberRow199

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 66 distinct entries from row 199 equals Fibonacci(199). -/
theorem row199 :
    ∃ positive negative : Finset (Fin (199 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((199 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((199 : ℕ).choose k.val : ℤ)) = (Nat.fib 199 : ℤ) ∧
      positive.card + negative.card ≤ (199 + 2) / 3 + 2 := by
  let p : Finset (Fin 200) := {0, 4, 5, 16, 17, 18, 22, 26, 35, 38, 45, 48, 54, 62, 65, 70, 73, 78, 80, 81, 86, 89, 93, 98, 134, 154, 183}
  let q : Finset (Fin 200) := {1, 3, 6, 8, 15, 19, 27, 29, 30, 33, 36, 37, 44, 46, 47, 52, 55, 58, 61, 63, 64, 69, 71, 72, 75, 82, 83, 85, 87, 88, 91, 94, 112, 117, 127, 128, 153, 172, 184}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow199
