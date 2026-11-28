import Mathlib
import LuschnyChain

/-! A concrete triangle obeying the rules, so `LuschnyChain.luschny` is not vacuous:
the conjecture holds for this `tri`, whose diagonal is A386381. -/

namespace LuschnyConcrete

def tri : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, 1 => tri n n
  | n+1, k+2 => tri (n+1) (k+1) + (n-1) * tri n (n-1-k)
termination_by n k => (n, k)

#eval (List.range 10).map fun n => tri n n

theorem tri_rules :
    tri 0 0 = 1 ∧ (∀ n, 0 < n → tri n 0 = 0) ∧ (∀ n, 0 < n → tri n 1 = tri (n-1) (n-1)) ∧
    (∀ n k, 2 ≤ k → k ≤ n → tri n k = tri n (k-1) + (n-2)*tri (n-1) (n-k)) := by
  refine ⟨by rw [tri], ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [tri]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [tri, Nat.add_sub_cancel]
  · intro n k hk hkn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    have e : tri (m+1) (j+2) = tri (m+1) (j+1) + (m-1) * tri m (m-1-j) := by rw [tri]
    rw [show j+2-1 = j+1 by omega, show m+1-2 = m-1 by omega, show m+1-1 = m by omega,
      show m+1-(j+2) = m-1-j by omega]
    exact e

/-- Luschny's conjecture for the concrete triangle, with no hypotheses left. -/
theorem luschny_concrete : ∀ n, 1 ≤ n → padicValNat 2 (tri n n) = n + 1 - LuschnyFinal.a n :=
  LuschnyChain.luschny tri tri_rules.1 tri_rules.2.1 tri_rules.2.2.1 tri_rules.2.2.2

#print axioms luschny_concrete

theorem a_le (n : ℕ) (hn : 1 ≤ n) : LuschnyFinal.a n ≤ n + 1 := by
  unfold LuschnyFinal.a
  split_ifs with h
  · have := Nat.digit_sum_le 2 n
    omega
  · have h2 : 2 ≤ n := by omega
    split <;> omega

/-- The conjecture in the exact orientation OEIS A402435 states it:
a(n) = n + 1 - valuation_2(A386381(n)) for n ≥ 1. -/
theorem oeis_statement : ∀ n, 1 ≤ n → LuschnyFinal.a n = n + 1 - padicValNat 2 (tri n n) := by
  intro n hn
  have h := luschny_concrete n hn
  have := a_le n hn
  omega

#print axioms oeis_statement

end LuschnyConcrete
