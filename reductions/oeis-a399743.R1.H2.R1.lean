import OMAReductions.R_oeis_a399743_R1

/-!
# A 51-term signed representation for Fibonacci(147)

Huber's OEIS A399743 asks for an upper bound on the number of distinct positions of Pascal's
triangle needed to represent a Fibonacci number by a signed sum. A search of the reflected
half-row produced the positive and negative positions below. Lean checks the two finite sets
directly. The parent reduction supplies the other rows through 170, the selected rows through
205 and the equivalence with adjacent exchanges. This leaves eight odd rows through 205
and the odd rows beyond that window.

Sources: https://oeis.org/A399743 and
https://github.com/lefttosolve2/open-math-agents/pull/36770
-/

namespace HuberRow147

/-- A signed sum of 51 distinct entries from row 147 equals Fibonacci(147). -/
theorem row147 :
    ∃ positive negative : Finset (Fin (147 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((147 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((147 : ℕ).choose k.val : ℤ)) = (Nat.fib 147 : ℤ) ∧
      positive.card + negative.card ≤ (147 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 148) := {1, 5, 6, 7, 8, 15, 18, 21, 24, 25, 32, 33, 37, 43, 49, 60, 66, 69, 71, 78, 104, 110, 139, 140, 142, 146}
  let q : Finset (Fin 148) := {0, 10, 17, 22, 23, 26, 34, 36, 39, 46, 47, 52, 56, 61, 62, 63, 64, 65, 67, 68, 80, 100, 101, 108, 130}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow147

namespace OMA.R_oeis_a399743_R1_H2_R1

open Finset Fib743

/-- All rows through 170 meet Huber's bound. Row 147 provides the missing certificate. -/
theorem through170 (n : ℕ) (hn : n ≤ 170) : (∃ p q : Finset (Fin (n+1)), Disjoint p q ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ q, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + q.card ≤ (n+2)/3+2) := by
  by_cases h : n < 147
  · exact initial_checked n h
  have hlo : 147 ≤ n := by omega
  interval_cases n <;> first
    | exact HuberRow147.row147
    | exact initial_and_selected_checked _ (Or.inr (by decide))

/-- Odd rows in the previously studied window through 205 for which a witness is still needed. -/
def H1 : Prop := ∀ n ∈ ([171,187,189,191,193,195,197,199] : List ℕ), (∃ p q : Finset (Fin (n+1)), Disjoint p q ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ q, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + q.card ≤ (n+2)/3+2)

/-- All odd rows above the previous certificate window. -/
def H2 : Prop := ∀ m : ℕ, 205 < 2*m+1 → (∃ p q : Finset (Fin ((2*m+1)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((2*m+1).choose k.val : ℤ)) - (∑ k ∈ q, ((2*m+1).choose k.val : ℤ)) = (Nat.fib (2*m+1) : ℤ) ∧
    p.card + q.card ≤ ((2*m+1)+2)/3+2)

/-- Convert a signed witness into the adjacent exchange of the parent problem. -/
theorem main : H1 → H2 → OMA.R_oeis_a399743_R1.H2 := by
  intro h₁ h₂ m hm
  have signedRow : (∃ p q : Finset (Fin ((2*m+1)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((2*m+1).choose k.val : ℤ)) - (∑ k ∈ q, ((2*m+1).choose k.val : ℤ)) = (Nat.fib (2*m+1) : ℤ) ∧
    p.card + q.card ≤ ((2*m+1)+2)/3+2) := by
    by_cases ht : 205 < 2*m+1
    · exact h₂ m ht
    by_cases hfront : 2*m+1 ≤ 170
    · exact through170 _ hfront
    have hlo : 85 ≤ m := by omega
    have hhi : m ≤ 102 := by omega
    interval_cases m <;> first
      | exact h₁ _ (by decide)
      | exact initial_and_selected_checked _ (Or.inr (by decide))
  let v := fun k : ℕ =>
    (if k%5=m%5 then (1:ℤ) else 0) - (if k%5=(m+2)%5 then (1:ℤ) else 0)
  let r := fun k : ℕ => v k + v (2*m+1-k)
  have bv : ∑ k ∈ range ((2*m+1)/2+1), r k*((2*m+1).choose k:ℤ) = Nat.fib (2*m+1) := by
    simpa only [r,v,show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega,one_ne_zero,
      ↓reduceIte,add_zero,show ∀ k : ℕ, ¬ 2*k=2*m+1 by intro k; omega] using baseline (2*m+1)
  obtain ⟨z,edge,zero,cap,cost⟩ := exchange_of_witness _ r bv signedRow
  simp only [show (2*m+1)/2=m by omega] at edge zero cap cost
  refine ⟨z,edge,(adjacent_exchange m z edge).symm.trans zero,?_,?_⟩
  · intro k hk
    simpa only [show ¬ 2*k=2*m+1 by omega,↓reduceIte] using cap k hk
  · simpa only [show 2*m+1+2=2*m+3 by omega] using cost

private theorem signed_of_parent (h : OMA.R_oeis_a399743_R1.H2) (m : ℕ)
    (hm : 147 ≤ 2*m+1) : (∃ p q : Finset (Fin ((2*m+1)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((2*m+1).choose k.val : ℤ)) - (∑ k ∈ q, ((2*m+1).choose k.val : ℤ)) = (Nat.fib (2*m+1) : ℤ) ∧
    p.card + q.card ≤ ((2*m+1)+2)/3+2) := by
  apply (folded_iff _ _ _).mp
  let v := fun k : ℕ =>
    (if k%5=m%5 then (1:ℤ) else 0) - (if k%5=(m+2)%5 then (1:ℤ) else 0)
  let r := fun k : ℕ => v k + v (2*m+1-k)
  obtain ⟨z,edge,hz,hcap,hcost⟩ := h m hm
  have bv : ∑ k ∈ range (m+1), r k*((2*m+1).choose k:ℤ) = Nat.fib (2*m+1) := by
    simpa only [r,v,show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega,one_ne_zero,
      ↓reduceIte,add_zero,show ∀ k : ℕ, ¬ 2*k=2*m+1 by intro k; omega] using baseline (2*m+1)
  have zero := (adjacent_exchange m z edge).trans hz
  refine ⟨fun k => r k+z k, ?_, ?_, ?_⟩
  · intro k hk
    simpa only [show ¬ 2*k=2*m+1 by omega,↓reduceIte] using hcap k (by omega)
  · rw [show (2*m+1)/2=m by omega]
    simp_rw [add_mul,sum_add_distrib,bv,zero,add_zero]
  · simpa only [show (2*m+1)/2=m by omega,show 2*m+1+2=2*m+3 by omega] using hcost

theorem remaining_iff : OMA.R_oeis_a399743_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have he : n = 2*(n/2)+1 ∧ 147 ≤ 2*(n/2)+1 := by
        rcases hn with h'|h'|h'|h'|h'|h'|h'|h' <;> subst n <;> decide
      obtain ⟨m,rfl,hm⟩ : ∃ m : ℕ, n = 2*m+1 ∧ 147 ≤ 2*m+1 := ⟨n/2,he⟩
      exact signed_of_parent h m hm
    · intro m hm
      exact signed_of_parent h m (by omega)
  · rintro ⟨h₁,h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a399743_R1_H2_R1
