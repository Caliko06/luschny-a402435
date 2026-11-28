import Mathlib
import LuschnySeries

namespace LuschnyGlue
open PowerSeries LuschnyElimination

noncomputable abbrev σ : Series →+* Series := (PowerSeries.rescale (-1 : ℚ))

theorem σ_coeff (f : Series) (n : ℕ) : coeff n (σ f) = (-1)^n * coeff n f := by
  simp [σ, coeff_rescale]

theorem σ_S : σ S = -S := by
  ext n; rw [σ_coeff, map_neg]
  by_cases he : Even n
  · simp [S, PowerSeries.sin, he]
  · simp [S, PowerSeries.sin, he, Nat.not_even_iff_odd.mp he]

theorem σ_C : σ C₀ = C₀ := by
  ext n; rw [σ_coeff]
  by_cases he : Even n
  · simp [C₀, PowerSeries.cos, he]
  · simp [C₀, PowerSeries.cos, he]

theorem σ_X : σ X = -X := by
  ext n; rw [σ_coeff, map_neg]
  rcases n with _ | _ | n <;> simp [coeff_X]

theorem σ_D (f : Series) : D (σ f) = -σ (D f) := by
  ext n
  rw [coeff_derivative, map_neg, σ_coeff, σ_coeff, coeff_derivative, pow_succ]
  ring

theorem σ_L (f : Series) : σ (L f) = -L (σ f) := by
  simp only [L, map_add, map_mul, σ_X, σ_D, map_neg]
  ring

theorem σ_σ (f : Series) : σ (σ f) = f := by
  ext n; rw [σ_coeff, σ_coeff, ← mul_assoc, ← mul_pow]; simp

theorem L_add (f g : Series) : L (f + g) = L f + L g := by simp only [L, map_add]; ring
theorem L_sub (f g : Series) : L (f - g) = L f - L g := by simp only [L, map_sub]; ring
theorem L_C (q : ℚ) (f : Series) : L (C q * f) = C q * L f := by
  simp only [L, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C, map_add]; simp; ring

theorem split_ab (U : Series) (hU : C₀ * L U = (1 + S) * U) :
    let F : Series := mk (fun n => if Even n then coeff n U else 0)
    let G : Series := mk (fun n => if Even n then 0 else coeff n U)
    F = C₀ * L G - S * G ∧ L F = S * L G + C₀ * G := by
  intro F G
  have hF : C (2:ℚ) * F = U + σ U := by
    ext n; rw [coeff_C_mul, map_add, σ_coeff]
    by_cases he : Even n
    · simp [F, he, he.neg_one_pow]; ring
    · simp [F, he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
  have hG : C (2:ℚ) * G = U - σ U := by
    ext n; rw [coeff_C_mul, map_sub, σ_coeff]
    by_cases he : Even n
    · simp [G, he, he.neg_one_pow]
    · simp [G, he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
  have h2 : C₀ * L (σ U) = -((1 - S) * σ U) := by
    have := congrArg σ hU
    rw [map_mul, σ_C, σ_L, map_mul, map_add, map_one, σ_S] at this
    linear_combination -this
  have LG : C (2:ℚ) * L G = L U - L (σ U) := by rw [← L_C, hG, L_sub]
  have LF : C (2:ℚ) * L F = L U + L (σ U) := by rw [← L_C, hF, L_add]
  have tr := trig_identity
  have hn : C (2:ℚ) ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp at h0
  have hc : C₀ ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp [C₀, PowerSeries.cos] at h0
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination hF - C₀ * LG + S * hG - hU + h2
  · apply mul_left_cancel₀ (mul_ne_zero hn hc)
    linear_combination C₀ * LF - C₀*S*LG - C₀^2*hG + (1 - S)*hU + (1+S)*h2 - (U - σ U)*tr

theorem glue (U : Series) (hU : C₀ * L U = (1 + S) * U) :
    let G : Series := mk (fun n => if Even n then 0 else coeff n U)
    L (L G) = X * L G + 2 * X * D G + 2 * G +
      T*(2 * X * D (L G) + 3 * L G - X * G) := by
  obtain ⟨a, b⟩ := split_ab U hU
  exact eliminate _ _ a b

#print axioms split_ab
#print axioms glue
end LuschnyGlue
