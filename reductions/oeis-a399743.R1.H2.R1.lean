import OMAReductions.R_oeis_a399743_R1

/-!
# Short signed representations of Fibonacci(197) and Fibonacci(199)

Felix Huber conjectured that row n of Pascal's triangle admits a signed representation
of Fibonacci(n) using at most ceil(n/3)+2 positions. The new certificate at n=197 uses
44 positive and 24 negative positions, against a budget of 68. At n=199 it uses
27 positive and 39 negative positions, against a budget of 69. The search used blocks
of folded coefficients and successive suffix gcds. Verification checks the explicit
unfolded positions, their disjointness, their signed sum and their total count.

The parent reduction by @connoranderson certifies the initial window and selected later
rows. The earlier project-board certificates by @PythonProgrammer77 establish rows 147
and 171 (board notes 983187, 985430 and 986219). Their two folded certificates below
are used with credit. The odd problem now has five outstanding cases through 205 and
an unbounded tail. The exact minima at 197 and 199 remain undetermined.

Sources: https://oeis.org/A399743 ,
https://github.com/lefttosolve2/open-math-agents/pull/36770 and
https://lefttosolve.com/api/desk/board?problem=oeis-a399743.R1.H2
-/

namespace HuberRow197

/-- A signed sum of 68 distinct entries from row 197 equals Fibonacci(197). -/
theorem row197 :
    ∃ positive negative : Finset (Fin (197 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((197 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((197 : ℕ).choose k.val : ℤ)) = (Nat.fib 197 : ℤ) ∧
      positive.card + negative.card ≤ (197 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 198) := {3, 4, 13, 15, 16, 17, 19, 21, 24, 25, 27, 28, 36, 37, 39, 42, 45, 47, 50, 52, 56, 58, 59, 63, 70, 72, 74, 75, 79, 88, 89, 96, 98, 108, 123, 127, 139, 147, 150, 152, 160, 161, 178, 181}
  let q : Finset (Fin 198) := {0, 2, 5, 12, 14, 20, 30, 32, 35, 49, 62, 67, 68, 69, 71, 82, 86, 90, 92, 97, 105, 115, 126, 148}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow197

namespace HuberRow199

/-- A signed sum of 66 distinct entries from row 199 equals Fibonacci(199). -/
theorem row199 :
    ∃ positive negative : Finset (Fin (199 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((199 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((199 : ℕ).choose k.val : ℤ)) = (Nat.fib 199 : ℤ) ∧
      positive.card + negative.card ≤ (199 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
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

open Finset
namespace EarlierHuberWitnesses
theorem row147_witness : ∃ p m : Finset (Fin (147+1)), Disjoint p m ∧
    (∑ i ∈ p, ((147:ℕ).choose i.val:ℤ))-(∑ i ∈ m, ((147:ℕ).choose i.val:ℤ))=(Nat.fib 147:ℤ) ∧
      p.card+m.card ≤ (147+2)/3+2 := by
  apply (Fib743.folded_iff 147 (Nat.fib 147:ℤ) ((147+2)/3+2)).mp
  let fast (n k : ℕ) : ℕ := Nat.rec 1 (fun j prev => prev*(n-j)/(j+1)) k
  have spec (n k : ℕ) : fast n k=n.choose k := by
    induction k with
    | zero => simp [fast]
    | succ k ih =>
      change fast n k*(n-k)/(k+1)=_
      rw [ih,←Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let w (k : ℕ) : ℤ := ((2692253567216499348620001102529930667164260855451571 / 5^k % 5 : ℕ):ℤ)-2
  have v : (∀ i : Fin (147/2+1), (w i.val).natAbs ≤ 2) ∧
      (∑ k ∈ range (147/2+1), w k*(Int.ofNat (fast 147 k)))=(Nat.fastFib 147:ℤ) ∧
      (∑ k ∈ range (147/2+1), (w k).natAbs) ≤ (147+2)/3+2 := by decide +kernel
  exact ⟨w,fun k hk => by rw [if_neg (show ¬2*k=147 by omega)];exact v.1 ⟨k,by omega⟩,
    by simpa only [Int.ofNat_eq_natCast,spec,Nat.fastFib_eq] using v.2.1,v.2.2⟩
theorem row171_witness : ∃ p m : Finset (Fin (171+1)), Disjoint p m ∧
    (∑ i ∈ p, ((171:ℕ).choose i.val:ℤ))-(∑ i ∈ m, ((171:ℕ).choose i.val:ℤ))=(Nat.fib 171:ℤ) ∧
      p.card+m.card ≤ (171+2)/3+2 := by
  apply (Fib743.folded_iff 171 (Nat.fib 171:ℤ) ((171+2)/3+2)).mp
  let fast (n k : ℕ) : ℕ := Nat.rec 1 (fun j prev => prev*(n-j)/(j+1)) k
  have spec (n k : ℕ) : fast n k=n.choose k := by
    induction k with
    | zero => simp [fast]
    | succ k ih =>
      change fast n k*(n-k)/(k+1)=_
      rw [ih,←Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let w (k : ℕ) : ℤ := ((695961504177936035137635384623557337039651720953018677023314 / 5^k % 5 : ℕ):ℤ)-2
  have v : (∀ i : Fin (171/2+1), (w i.val).natAbs ≤ 2) ∧
      (∑ k ∈ range (171/2+1), w k*(Int.ofNat (fast 171 k)))=(Nat.fastFib 171:ℤ) ∧
      (∑ k ∈ range (171/2+1), (w k).natAbs) ≤ (171+2)/3+2 := by decide +kernel
  exact ⟨w,fun k hk => by rw [if_neg (show ¬2*k=171 by omega)];exact v.1 ⟨k,by omega⟩,
    by simpa only [Int.ofNat_eq_natCast,spec,Nat.fastFib_eq] using v.2.1,v.2.2⟩
end EarlierHuberWitnesses

namespace OMA.R_oeis_a399743_R1_H2_R1

open Finset Fib743

/-- The initial range obtained from the earlier team's certificates. -/
theorem through170 (n : ℕ) (hn : n ≤ 170) : (∃ p q : Finset (Fin (n+1)), Disjoint p q ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ q, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + q.card ≤ (n+2)/3+2) := by
  by_cases h : n < 147
  · exact initial_checked n h
  have hlo : 147 ≤ n := by omega
  interval_cases n <;> first
    | exact EarlierHuberWitnesses.row147_witness
    | exact initial_and_selected_checked _ (Or.inr (by decide))

/-- Odd rows in the previously studied window through 205 for which a witness is still needed. -/
def H1 : Prop := ∀ n ∈ ([187,189,191,193,195] : List ℕ), (∃ p q : Finset (Fin (n+1)), Disjoint p q ∧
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
      | exact EarlierHuberWitnesses.row171_witness
      | exact HuberRow197.row197
      | exact HuberRow199.row199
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
        rcases hn with h'|h'|h'|h'|h' <;> subst n <;> decide
      obtain ⟨m,rfl,hm⟩ : ∃ m : ℕ, n = 2*m+1 ∧ 147 ≤ 2*m+1 := ⟨n/2,he⟩
      exact signed_of_parent h m hm
    · intro m hm
      exact signed_of_parent h m (by omega)
  · rintro ⟨h₁,h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a399743_R1_H2_R1
