import Mathlib

namespace LuschnyElimination
open PowerSeries

abbrev Series := PowerSeries ℚ
noncomputable abbrev D := @PowerSeries.derivative ℚ _
noncomputable abbrev L (f : Series) : Series := X * D (D f) + D f
noncomputable abbrev S : Series := PowerSeries.sin ℚ
noncomputable abbrev C₀ : Series := PowerSeries.cos ℚ
noncomputable def T : Series := S * C₀⁻¹

theorem derivative_sin : D S = C₀ := by
  ext n
  rw [PowerSeries.coeff_derivative]
  by_cases he : Even n
  · obtain ⟨r, hr⟩ := he
    have h : Even n := ⟨r, hr⟩
    have h' : ¬ Even (n+1) := by rw [Nat.even_iff] at *; omega
    have hd : (n+1)/2 = n/2 := by omega
    simp [S, C₀, PowerSeries.sin, PowerSeries.cos, h, h', hd, Nat.factorial_succ]
    field_simp
  · have h' : Even (n+1) := by rw [Nat.even_iff] at *; omega
    simp [S, C₀, PowerSeries.sin, PowerSeries.cos, he, h']

theorem derivative_cos : D C₀ = -S := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg]
  by_cases he : Even n
  · have h' : ¬ Even (n+1) := by rw [Nat.even_iff] at *; omega
    simp [S, C₀, PowerSeries.sin, PowerSeries.cos, he, h']
  · have h' : Even (n+1) := by rw [Nat.even_iff] at *; omega
    have hd : (n+1)/2 = n/2+1 := by rw [Nat.even_iff] at *; omega
    simp [S, C₀, PowerSeries.sin, PowerSeries.cos, he, h', hd, Nat.factorial_succ, pow_succ]
    field_simp

theorem cos_tan : C₀*T = S := by
  have h : PowerSeries.constantCoeff C₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [C₀, PowerSeries.cos]
  calc
    C₀ * T = S * (C₀*C₀⁻¹) := by unfold T; ring
    _ = S := by rw [PowerSeries.mul_inv_cancel _ h, mul_one]

theorem eliminate (F G : Series) (hF : F = C₀ * L G - S * G)
    (hLF : L F = S * L G + C₀ * G) :
    L (L G) = X * L G + 2 * X * D G + 2 * G +
      T*(2 * X * D (L G) + 3 * L G - X * G) := by
  let J := L G
  have h1 : L (C₀*J-S*G) = S*J+C₀*G := by
    simpa only [J, ← hF] using hLF
  have h2 : C₀ * (L J - X*J - 2*X*D G - 2*G) =
      S * (2*X*D J + 3*J-X*G) := by
    change X * D (D (C₀*J-S*G)) + D (C₀*J-S*G) = S*J+C₀*G at h1
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, derivative_sin, derivative_cos,
      map_neg] at h1
    have hj : X * D (D G) + D G = J := rfl
    unfold L
    linear_combination h1 + S*hj
  have hn : C₀ ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp [C₀, PowerSeries.cos] at h0
  apply mul_left_cancel₀ hn
  change C₀ * L J = C₀ * (X*J + 2*X*D G + 2*G + T*(2*X*D J + 3*J - X*G))
  rw [mul_add C₀ (X*J + 2*X*D G + 2*G), ← mul_assoc C₀ T, cos_tan]
  linear_combination h2


theorem trig_identity : C₀*C₀ + S*S = 1 := by
  let u : Series := C₀*C₀ + S*S
  have hu : D u = 0 := by
    simp only [u, map_add, Derivation.leibniz, smul_eq_mul, derivative_sin, derivative_cos]
    ring
  change u = 1
  ext n
  cases n with
  | zero =>
    simp [u, C₀, S, PowerSeries.cos, PowerSeries.sin]
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hu
    simp only [PowerSeries.coeff_derivative, map_zero] at h
    have hn : (n+1 : ℚ) ≠ 0 := by positivity
    have hz := (mul_eq_zero.mp h).resolve_right hn
    simpa using hz

theorem cos_sec : C₀ * C₀⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [C₀, PowerSeries.cos]

theorem eliminate_split (F G : Series)
    (hG : L G = C₀⁻¹ * F + T*G)
    (hF : L F = T*F + C₀⁻¹*G) :
    L (L G) = X * L G + 2 * X * D G + 2 * G +
      T*(2 * X * D (L G) + 3 * L G - X * G) := by
  have F_eq : F = C₀ * L G - S * G := by
    rw [hG, mul_add, ← mul_assoc, cos_sec, one_mul, ← mul_assoc, cos_tan]
    ring
  apply eliminate F G F_eq
  have hn : C₀ ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp [C₀, PowerSeries.cos] at h0
  apply mul_left_cancel₀ hn
  rw [hF, mul_add, ← mul_assoc, cos_tan, ← mul_assoc, cos_sec, one_mul, F_eq]
  linear_combination -G * trig_identity


theorem derivative_tan : D T = 1 + T*T := by
  have h := congrArg (fun z : Series => D z) cos_tan
  simp only [Derivation.leibniz, smul_eq_mul, derivative_cos, derivative_sin] at h
  have hn : C₀ ≠ 0 := by
    intro h₀
    have h0 := congrArg (PowerSeries.coeff 0) h₀
    simp [C₀, PowerSeries.cos] at h0
  apply mul_left_cancel₀ hn
  linear_combination h - T * cos_tan

theorem tangent_recurrence (n : Nat) :
    PowerSeries.coeff (n+1) T * (n+1) =
    PowerSeries.coeff n (1 : Series) + PowerSeries.coeff n (T*T) := by
  have h := congrArg (PowerSeries.coeff n) derivative_tan
  simpa only [PowerSeries.coeff_derivative, map_add] using h


theorem tangent_recurrence_sum (n : Nat) :
    PowerSeries.coeff (n+1) T * (n+1) =
    PowerSeries.coeff n (1 : Series) +
    ∑ k ∈ Finset.range (n+1), PowerSeries.coeff k T * PowerSeries.coeff (n-k) T := by
  rw [tangent_recurrence, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i T * PowerSeries.coeff j T) n]

theorem tan0 : PowerSeries.coeff 0 T = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [T, map_mul]
  have hs : PowerSeries.constantCoeff S = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [S, PowerSeries.sin]
  rw [hs, zero_mul]
private theorem tan1 : PowerSeries.coeff 1 T = 1 := by
  have h := tangent_recurrence_sum 0
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0] at h
  linarith
private theorem tan2 : PowerSeries.coeff 2 T = 0 := by
  have h := tangent_recurrence_sum 1
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0, tan1] at h
  linarith
private theorem tan3 : PowerSeries.coeff 3 T = 1/3 := by
  have h := tangent_recurrence_sum 2
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0, tan1, tan2] at h
  linarith
private theorem tan4 : PowerSeries.coeff 4 T = 0 := by
  have h := tangent_recurrence_sum 3
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0, tan1, tan2, tan3] at h
  linarith
private theorem tan5 : PowerSeries.coeff 5 T = 2/15 := by
  have h := tangent_recurrence_sum 4
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0, tan1, tan2, tan3, tan4] at h
  linarith
private theorem tan6 : PowerSeries.coeff 6 T = 0 := by
  have h := tangent_recurrence_sum 5
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0, tan1, tan2, tan3, tan4, tan5] at h
  linarith
private theorem tan7 : PowerSeries.coeff 7 T = 17/315 := by
  have h := tangent_recurrence_sum 6
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_one, tan0, tan1, tan2, tan3, tan4, tan5, tan6] at h
  linarith

theorem tangent_first_odd :
    PowerSeries.coeff 1 T = 1 ∧ PowerSeries.coeff 3 T = 1/3 ∧
    PowerSeries.coeff 5 T = 2/15 ∧ PowerSeries.coeff 7 T = 17/315 :=
  ⟨tan1, tan3, tan5, tan7⟩

#print axioms eliminate_split
#print axioms derivative_tan
#print axioms tangent_first_odd
end LuschnyElimination


namespace LuschnyCoefficients
open PowerSeries Finset
noncomputable section

abbrev S := PowerSeries ℚ
def L (f : S) : S := derivative (X * derivative f)
def E (f : S) : S := X * derivative f
def lag (f : S) : Nat → ℚ
  | 0 => 0
  | j+1 => coeff j f

theorem coeff_L (j : ℕ) (f : S) :
    coeff j (L f) = ((j : ℚ)+1)^2 * coeff (j+1) f := by
  rw [L, coeff_derivative, coeff_succ_X_mul, coeff_derivative]
  ring

theorem coeff_E (j : ℕ) (f : S) :
    coeff j (E f) = j * coeff j f := by
  cases j with
  | zero => simp [E, coeff_zero_X_mul]
  | succ j => rw [E, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_xL (j : ℕ) (f : S) :
    coeff j (X * L f) = (j : ℚ)^2 * coeff j f := by
  cases j with
  | zero => simp [coeff_zero_X_mul]
  | succ j => simp [coeff_succ_X_mul, coeff_L]

theorem coeff_lag (j : ℕ) (f : S) : coeff j (X * f) = lag f j := by
  cases j with
  | zero => exact coeff_zero_X_mul f
  | succ j => exact coeff_succ_X_mul j f

-- Coefficient identity prior to collecting the two tangent terms of each lag.
theorem scalar_coefficients (f t : S)
    (ode : L (L f) = X * L f + 2 * E f + 2*f + t * (2*E (L f) + 3*L f - X*f))
    (q : ℕ) :
    ((q : ℚ)+2)^2*((q : ℚ)+1)^2*coeff (q+2) f =
      ((q : ℚ)^2+2*q+2)*coeff q f +
      ∑ p ∈ antidiagonal q, coeff p.1 t *
        (((2*(p.2 : ℚ)+3)*((p.2 : ℚ)+1)^2)*coeff (p.2+1) f - lag f p.2) := by
  have H := congrArg (coeff (R := ℚ) q) ode
  simp only [coeff_L, map_add, coeff_ofNat_mul, coeff_E,
    coeff_mul q t, map_sub, coeff_lag, Nat.cast_add, Nat.cast_one] at H
  rw [← coeff_lag q (L f), coeff_xL] at H
  calc
    _ = ((q : ℚ)+1)^2 * (((q : ℚ)+1+1)^2 * coeff (q+2) f) := by ring
    _ = _ := H
    _ = _ := by
      congr 1
      · ring
      · apply sum_congr rfl
        intro p hp
        ring

-- Put r=u+1 and q=r+2h. This is exactly the scale multiplying
-- the two tangent coefficients attached to the input monomial of degree r.
theorem normalize_lag (u h : ℕ) :
    let r := u+1
    let q := r+2*h
    (q.factorial : ℚ)^2 / 2^(q+1) * (2^u / (r.factorial : ℚ)^2) =
      (q.descFactorial (2*h) : ℚ)^2 / 2^(2*h+2) := by
  dsimp
  have hd := Nat.factorial_mul_descFactorial (n := u+1+2*h) (k := 2*h) (by omega)
  rw [show u+1+2*h-2*h = u+1 by omega] at hd
  have H : ((u+1+2*h).factorial : ℚ) =
      (u+1).factorial * ((u+1+2*h).descFactorial (2*h) : ℚ) := by exact_mod_cast hd.symm
  rw [H, show u+1+2*h+1 = u+(2*h+2) by omega, pow_add]
  have hn : ((u+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

#print axioms normalize_lag
#print axioms scalar_coefficients
end
end LuschnyCoefficients

namespace LuschnyTangent
open PowerSeries Finset
noncomputable section

-- A coefficientwise consequence of the formal tangent differential equation.
theorem integral_and_odd (t : PowerSeries ℚ) (h0 : coeff 0 t = 0)
    (hd : derivative t = 1 + t^2) (n : ℕ) :
    padicNorm 2 (coeff n t) ≤ 1 ∧ (Even n → coeff n t = 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [h0]
    | succ j =>
      have eqn := congrArg (coeff (R := ℚ) j) hd
      simp only [coeff_derivative, map_add, coeff_one, pow_two, coeff_mul] at eqn
      by_cases he : Even (j+1)
      · have hz : j ≠ 0 := by rw [Nat.even_iff] at he; omega
        have hs : ∑ p ∈ antidiagonal j, coeff p.1 t * coeff p.2 t = 0 := by
          apply sum_eq_zero
          intro p hp
          have h : p.1 + p.2 = j := by simpa using hp
          have he' : Even p.1 ∨ Even p.2 := by
            simp only [Nat.even_iff] at he ⊢
            omega
          rcases he' with h1 | h2
          · rw [(ih p.1 (by omega)).2 h1, zero_mul]
          · rw [(ih p.2 (by omega)).2 h2, mul_zero]
        simp only [hz, ite_false, hs, add_zero] at eqn
        have hz' : (j : ℚ)+1 ≠ 0 := by positivity
        have hcoeff := (mul_eq_zero.mp eqn).resolve_right hz'
        simp [hcoeff]
      · have hnorm : padicNorm 2 ((j : ℚ)+1) = 1 := by
          rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
          apply (padicNorm.nat_eq_one_iff _).2
          rw [Nat.even_iff] at he
          omega
        have hconst : padicNorm 2 (if j = 0 then 1 else 0) ≤ 1 := by split <;> simp
        have hsum : padicNorm 2 (∑ p ∈ antidiagonal j, coeff p.1 t * coeff p.2 t) ≤ 1 := by
          apply padicNorm.sum_le' _ (by norm_num)
          intro p hp
          have hp' : p.1 + p.2 = j := by simpa using hp
          rw [padicNorm.mul]
          exact (mul_le_mul ((ih p.1 (by omega)).1) ((ih p.2 (by omega)).1) (padicNorm.nonneg _) (by norm_num)).trans_eq (one_mul _)
        have H := congrArg (padicNorm 2) eqn
        rw [padicNorm.mul, hnorm, mul_one] at H
        constructor
        · rw [H]
          exact padicNorm.nonarchimedean.trans (max_le hconst hsum)
        · exact fun h => False.elim (he h)

#print axioms integral_and_odd
end
end LuschnyTangent

namespace LuschnySeries
open PowerSeries LuschnyElimination Finset

theorem actual_tangent_integral (j : ℕ) :
    padicNorm 2 (coeff j T) ≤ 1 ∧ (Even j → coeff j T = 0) := by
  apply LuschnyTangent.integral_and_odd
  · exact tan0
  · simpa only [pow_two] using derivative_tan

private theorem same_L (f : Series) : LuschnyCoefficients.L f = L f := by
  simp [LuschnyCoefficients.L, L, Derivation.leibniz, smul_eq_mul, add_comm]

-- One theorem connects the separated first-order system to the scalar
-- convolution for the actual rational coefficients of the tangent series.
theorem convolution_from_split (F G : Series)
    (hG : L G = C₀⁻¹ * F + T * G) (hF : L F = T * F + C₀⁻¹ * G) (q : ℕ) :
    ((q : ℚ)+2)^2*((q : ℚ)+1)^2*coeff (q+2) G =
      ((q : ℚ)^2+2*q+2)*coeff q G +
      ∑ p ∈ antidiagonal q, coeff p.1 T *
        (((2*(p.2 : ℚ)+3)*((p.2 : ℚ)+1)^2)*coeff (p.2+1) G -
          LuschnyCoefficients.lag G p.2) := by
  apply LuschnyCoefficients.scalar_coefficients
  simpa only [same_L, LuschnyCoefficients.E, ← mul_assoc] using eliminate_split F G hG hF

#print axioms actual_tangent_integral
#print axioms convolution_from_split
end LuschnySeries
