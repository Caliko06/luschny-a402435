import Mathlib
import LuschnyLink3
namespace LuschnyIntegral
open LuschnyLink3

theorem pn_pow2 (n : ℕ) : padicNorm 2 ((2:ℚ)^n) = (2:ℚ)^(-(n:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : padicNorm 2 (2:ℚ) = 2⁻¹ := by simpa using padicNorm.padicNorm_p_of_prime (p := 2)
    rw [pow_succ, padicNorm.mul, ih, h2]
    rw [show (-((n+1:ℕ):ℤ)) = -(n:ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num)]
    simp [div_eq_mul_inv]

theorem pn80640 : padicNorm 2 (80640:ℚ) = (2:ℚ)^(-(8:ℤ)) := by
  have h : (80640:ℚ) = (2:ℚ)^8 * (((315:ℤ)):ℚ) := by norm_num
  have h3 : padicNorm 2 (((315:ℤ)):ℚ) = 1 := by
    have := (padicNorm.int_eq_one_iff (p := 2) 315).mpr (by norm_num)
    simpa using this
  rw [h, padicNorm.mul, pn_pow2, h3]; simp

theorem afull_integral (t : ℕ → ℚ)
    (t1 : t 1 = 1) (t3 : t 3 = 1/3) (t5 : t 5 = 2/15) (t7 : t 7 = 17/315)
    (ht : ∀ j, padicNorm 2 (t j) ≤ 1)
    (htail : ∀ q h : ℕ, 4 ≤ h → 2*h ≤ q → 2^(2*h+6) ∣ (q.descFactorial (2*h))^2) :
    ∀ k h : ℕ, h < k+4 → padicNorm 2 (Afull t h (2*k+7)) ≤ 1 := by
  intro k h hh
  have key : padicNorm 2 (80640 * Afull t h (2*k+7)) ≤ (2:ℚ)^(-(8:ℤ)) := by
    have hint : ∀ a : ℤ, 256 ∣ a → (80640 * Afull t h (2*k+7) = (a:ℚ)) →
        padicNorm 2 (80640 * Afull t h (2*k+7)) ≤ (2:ℚ)^(-(8:ℤ)) := by
      intro a ha e
      rw [e]
      have := (padicNorm.dvd_iff_norm_le (p := 2) (n := 8) (z := a)).mp (by simpa using ha)
      simpa using this
    have hq : ((2*k+7 : ℕ) : ℤ) = 2*((k:ℤ)+3)+1 := by push_cast; ring
    by_cases h4 : 4 ≤ h
    · have := tail_bound t ht h (2*k+7) h4 (by omega) (htail _ _ h4 (by omega))
      rw [show Afull t h (2*k+7) = A t h (2*k+7) by simp [Afull]; omega]
      refine le_trans this ?_
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · interval_cases h
      · exact hint (a0 ((2*k+7:ℕ):ℤ)) (by rw [hq]; exact a0_dvd _) (by simp only [Afull, if_true]; exact match0 k)
      · exact hint (a1 ((2*k+7:ℕ):ℤ)) (by rw [hq]; exact a1_dvd _) (by simp only [Afull]; simpa using match1 t t1 t3 k)
      · exact hint (a2 ((2*k+7:ℕ):ℤ)) (by rw [hq]; exact a2_dvd _) (by simp only [Afull]; simpa using match2 t t3 t5 k)
      · exact hint (a3 ((2*k+7:ℕ):ℤ)) (by rw [hq]; exact a3_dvd _) (by simp only [Afull]; simpa using match3 t t5 t7 k)
  rw [padicNorm.mul, pn80640] at key
  have hp : (0:ℚ) < (2:ℚ)^(-(8:ℤ)) := by positivity
  by_contra hc
  push_neg at hc
  have := mul_lt_mul_of_pos_left hc hp
  linarith

theorem integral_rec (t : ℕ → ℚ) (w : ℕ → ℚ)
    (hA : ∀ k h : ℕ, h < k+4 → padicNorm 2 (Afull t h (2*k+7)) ≤ 1)
    (hrec : ∀ k : ℕ, w (k+4) = ∑ h ∈ Finset.range (k+4), Afull t h (2*k+7) * w (k+3-h))
    (base : ∀ k, k < 4 → padicNorm 2 (w k) ≤ 1) :
    ∀ k, padicNorm 2 (w k) ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · exact base n hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
      rw [hrec k]
      apply padicNorm.sum_le' _ (by norm_num)
      intro h hh
      rw [Finset.mem_range] at hh
      rw [padicNorm.mul]
      exact mul_le_one₀ (hA k h hh) (padicNorm.nonneg _) (ih _ (by omega))

theorem dvd_of_norm (B : ℤ) (k : ℕ) (h : padicNorm 2 ((B:ℚ)/2^(2*k)) ≤ 1) :
    ((2:ℤ)^(2*k)) ∣ B := by
  have e : (B:ℚ) = ((B:ℚ)/2^(2*k)) * 2^(2*k) := by field_simp
  have h2 : padicNorm 2 ((2:ℚ)^(2*k)) = (2:ℚ)^(-((2*k : ℕ):ℤ)) := by
    have : ((2:ℚ)^(2*k)) = ((2^(2*k) : ℤ) : ℚ) := by push_cast; rfl
    exact pn_pow2 _
  have hb : padicNorm 2 (B:ℚ) ≤ (2:ℚ)^(-((2*k : ℕ):ℤ)) := by
    rw [e, padicNorm.mul, h2]
    calc _ ≤ 1 * (2:ℚ)^(-((2*k : ℕ):ℤ)) := by
          gcongr
      _ = _ := one_mul _
  have := (padicNorm.dvd_iff_norm_le (p := 2) (n := 2*k) (z := B)).mpr hb
  simpa using this

theorem integral (t : ℕ → ℚ) (B : ℕ → ℤ)
    (t1 : t 1 = 1) (t3 : t 3 = 1/3) (t5 : t 5 = 2/15) (t7 : t 7 = 17/315)
    (ht : ∀ j, padicNorm 2 (t j) ≤ 1)
    (htail : ∀ q h : ℕ, 4 ≤ h → 2*h ≤ q → 2^(2*h+6) ∣ (q.descFactorial (2*h))^2)
    (hrec : ∀ k : ℕ, ((B (2*(k+4)+2) : ℤ) : ℚ)/2^(2*(k+4)) =
      ∑ h ∈ Finset.range (k+4), Afull t h (2*k+7) * (((B (2*(k+3-h)+2) : ℤ) : ℚ)/2^(2*(k+3-h))))
    (base : ∀ k, k < 4 → (2:ℤ)^(2*k) ∣ B (2*k+2)) :
    ∀ k, (2:ℤ)^(2*k) ∣ B (2*k+2) := by
  intro k
  apply dvd_of_norm
  refine integral_rec t (fun k => ((B (2*k+2) : ℤ) : ℚ)/2^(2*k))
    (afull_integral t t1 t3 t5 t7 ht htail) hrec ?_ k
  intro j hj
  obtain ⟨c, hc⟩ := base j hj
  rw [hc]; push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact padicNorm.of_int c

end LuschnyIntegral
#print axioms LuschnyIntegral.integral
