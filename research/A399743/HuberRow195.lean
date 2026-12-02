import Mathlib

namespace HuberRow195

private def fastChoose (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

private theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    change fastChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

/-- A signed sum of 63 distinct entries from row 195 equals Fibonacci(195). -/
theorem row195_exact :
    ∃ positive negative : Finset (Fin (195 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((195 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((195 : ℕ).choose k.val : ℤ)) = (Nat.fib 195 : ℤ) ∧
      positive.card + negative.card = 63 := by
  let p : Finset (Fin 196) := {3, 13, 15, 31, 35, 36, 41, 42, 44, 45, 49, 58, 62, 63, 65, 68, 76, 81, 86, 90, 92, 97, 105, 109, 119, 150, 151, 153, 192}
  let q : Finset (Fin 196) := {0, 4, 8, 9, 11, 18, 25, 27, 30, 32, 34, 47, 51, 53, 54, 55, 72, 74, 77, 80, 83, 84, 87, 88, 96, 99, 107, 115, 121, 123, 140, 141, 161, 191}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

/-- The verified 63-term representation meets the conjectured 67-term budget. -/
theorem row195 :
    ∃ positive negative : Finset (Fin (195 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((195 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((195 : ℕ).choose k.val : ℤ)) = (Nat.fib 195 : ℤ) ∧
      positive.card + negative.card ≤ (195 + 2) / 3 + 2 := by
  obtain ⟨p, q, hd, hs, hc⟩ := row195_exact
  exact ⟨p, q, hd, hs, hc.le.trans (by decide)⟩

end HuberRow195
