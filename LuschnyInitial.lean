import Mathlib

/-! Initial diagonal values b(2), b(4), b(6), b(8) of any T obeying the triangle rules.
They feed the `initial` hypothesis of `Luschny.unique_residues` (z_0..z_3 = 1, 2, 8, 7). -/

namespace LuschnyInitial

theorem initial_values (T : ℕ → ℕ → ℕ) (hT00 : T 0 0 = 1)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k)) :
    T 2 2 = 1 ∧ T 4 4 = 8 ∧ T 6 6 = 640 ∧ T 8 8 = 264640 := by
  have r : ∀ n k, T (n+1) (k+2) = T (n+1) (k+1) + (n-1)*T n (n-1-k) ∨ n < k+1 := by
    intro n k
    by_cases hk : k + 2 ≤ n + 1
    · left
      have := hT (n+1) (k+2) (by omega) hk
      simpa [show n + 1 - 2 = n - 1 by omega, show n + 1 - (k+2) = n - 1 - k by omega] using this
    · right; omega
  have e1 : ∀ n, T (n+1) 1 = T n n := fun n => by simpa using h1 (n+1) (by omega)
  have z : ∀ n, T (n+1) 0 = 0 := fun n => h0 (n+1) (by omega)
  have step : ∀ n k, k + 2 ≤ n + 1 → T (n+1) (k+2) = T (n+1) (k+1) + (n-1)*T n (n-1-k) := by
    intro n k hk
    rcases r n k with h | h
    · exact h
    · omega
  -- rows 1..8, each entry from the rule; `norm_num` closes numerals
  have t11 : T 1 1 = 1 := by rw [e1 0, hT00]
  have t21 : T 2 1 = 1 := by rw [e1 1, t11]
  have t22 : T 2 2 = 1 := by rw [step 1 0 (by omega)]; norm_num [t21, z]
  have t31 : T 3 1 = 1 := by rw [e1 2, t22]
  have t32 : T 3 2 = 2 := by rw [step 2 0 (by omega)]; norm_num [t31, t21]
  have t33 : T 3 3 = 2 := by rw [step 2 1 (by omega)]; norm_num [t32, z]
  have t41 : T 4 1 = 2 := by rw [e1 3, t33]
  have t42 : T 4 2 = 6 := by rw [step 3 0 (by omega)]; norm_num [t41, t32]
  have t43 : T 4 3 = 8 := by rw [step 3 1 (by omega)]; norm_num [t42, t31]
  have t44 : T 4 4 = 8 := by rw [step 3 2 (by omega)]; norm_num [t43, z]
  have t51 : T 5 1 = 8 := by rw [e1 4, t44]
  have t52 : T 5 2 = 32 := by rw [step 4 0 (by omega)]; norm_num [t51, t43]
  have t53 : T 5 3 = 50 := by rw [step 4 1 (by omega)]; norm_num [t52, t42]
  have t54 : T 5 4 = 56 := by rw [step 4 2 (by omega)]; norm_num [t53, t41]
  have t55 : T 5 5 = 56 := by rw [step 4 3 (by omega)]; norm_num [t54, z]
  have t61 : T 6 1 = 56 := by rw [e1 5, t55]
  have t62 : T 6 2 = 280 := by rw [step 5 0 (by omega)]; norm_num [t61, t54]
  have t63 : T 6 3 = 480 := by rw [step 5 1 (by omega)]; norm_num [t62, t53]
  have t64 : T 6 4 = 608 := by rw [step 5 2 (by omega)]; norm_num [t63, t52]
  have t65 : T 6 5 = 640 := by rw [step 5 3 (by omega)]; norm_num [t64, t51]
  have t66 : T 6 6 = 640 := by rw [step 5 4 (by omega)]; norm_num [t65, z]
  have t71 : T 7 1 = 640 := by rw [e1 6, t66]
  have t72 : T 7 2 = 3840 := by rw [step 6 0 (by omega)]; norm_num [t71, t65]
  have t73 : T 7 3 = 6880 := by rw [step 6 1 (by omega)]; norm_num [t72, t64]
  have t74 : T 7 4 = 9280 := by rw [step 6 2 (by omega)]; norm_num [t73, t63]
  have t75 : T 7 5 = 10680 := by rw [step 6 3 (by omega)]; norm_num [t74, t62]
  have t76 : T 7 6 = 10960 := by rw [step 6 4 (by omega)]; norm_num [t75, t61]
  have t77 : T 7 7 = 10960 := by rw [step 6 5 (by omega)]; norm_num [t76, z]
  have t81 : T 8 1 = 10960 := by rw [e1 7, t77]
  have t82 : T 8 2 = 76720 := by rw [step 7 0 (by omega)]; norm_num [t81, t76]
  have t83 : T 8 3 = 140800 := by rw [step 7 1 (by omega)]; norm_num [t82, t75]
  have t84 : T 8 4 = 196480 := by rw [step 7 2 (by omega)]; norm_num [t83, t74]
  have t85 : T 8 5 = 237760 := by rw [step 7 3 (by omega)]; norm_num [t84, t73]
  have t86 : T 8 6 = 260800 := by rw [step 7 4 (by omega)]; norm_num [t85, t72]
  have t87 : T 8 7 = 264640 := by rw [step 7 5 (by omega)]; norm_num [t86, t71]
  have t88 : T 8 8 = 264640 := by rw [step 7 6 (by omega)]; norm_num [t87, z]
  exact ⟨t22, t44, t66, t88⟩

#print axioms initial_values

end LuschnyInitial
