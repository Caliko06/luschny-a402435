import Mathlib
import LuschnyTail

/-! Two seams between the verified pieces, found by reading their statements:
1. `LuschnyTail.squared_falling_tail` is phrased with `rising`; `link3`/`integral` need `descFactorial`.
2. `luschny_from_links` needs `emultiplicity`, which needs the diagonal to be nonzero. -/

namespace LuschnySeams

theorem rising_desc (x k : ℕ) : LuschnyTail.rising (x+1) k = (x + k).descFactorial k := by
  induction k with
  | zero => simp [LuschnyTail.rising]
  | succ k ih =>
    rw [LuschnyTail.rising, ih, show x + (k+1) = (x + k) + 1 by omega, Nat.succ_descFactorial_succ]
    ring

/-- The `htail` hypothesis of `link3` and `integral`, now proved. -/
theorem htail : ∀ q h : ℕ, 4 ≤ h → 2*h ≤ q → 2^(2*h+6) ∣ (q.descFactorial (2*h))^2 := by
  intro q h hh hq
  have := LuschnyTail.squared_falling_tail q h hq hh
  rwa [show q + 1 - 2*h = (q - 2*h) + 1 by omega, rising_desc,
    show q - 2*h + 2*h = q by omega] at this

/-- Every diagonal entry of a triangle obeying the rules is positive. -/
theorem diag_pos (T : ℕ → ℕ → ℕ) (hT00 : T 0 0 = 1)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k)) :
    ∀ n, 0 < T n n := by
  have mono : ∀ n k, k + 1 ≤ n → T n 1 ≤ T n (k+1) := by
    intro n k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      rw [hT n (k+2) (by omega) hk]
      exact le_trans (ih (by omega)) (Nat.le_add_right _ _)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    have := mono (n+1) n le_rfl
    rw [h1 (n+1) (by omega)] at this
    simp only [Nat.add_sub_cancel] at this
    omega

#print axioms htail
#print axioms diag_pos

end LuschnySeams
