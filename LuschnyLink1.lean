import Mathlib
import LuschnyBoustro

noncomputable section
namespace LuschnyBridge
open Finset Complex

section Link1
open PowerSeries
noncomputable def ev (t : ℕ) : ℚ := (t.factorial : ℚ) * coeff t (PowerSeries.cos ℚ)
noncomputable def od (t : ℕ) : ℚ := (t.factorial : ℚ) * coeff t (PowerSeries.sin ℚ)
noncomputable def uq (T : ℕ → ℕ → ℕ) (n : ℕ) : ℚ := (T (n+1) (n+1) : ℚ) / n.factorial
noncomputable def cq (T : ℕ → ℕ → ℕ) (n : ℕ) : ℚ := (T (n+2) (n+2) : ℚ) / n.factorial

theorem ev_eq (t : ℕ) : ev t = if Even t then (-1)^(t/2) else 0 := by
  unfold ev
  have : (t.factorial : ℚ) ≠ 0 := by positivity
  by_cases h : Even t <;> simp [PowerSeries.cos, h]
  field_simp

theorem od_eq (t : ℕ) : od t = if Even t then 0 else (-1)^(t/2) := by
  unfold od
  have : (t.factorial : ℚ) ≠ 0 := by positivity
  by_cases h : Even t <;> simp [PowerSeries.sin, h]
  field_simp

theorem pow_negI (t : ℕ) : (-I : ℂ)^t = (ev t : ℂ) - I * (od t : ℂ) := by
  rw [ev_eq, od_eq]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · have : (-I : ℂ)^(2*k) = (-1)^k := by
      rw [pow_mul]; congr 1; simp [sq, Complex.I_mul_I]
    simp [this]
  · have : (-I : ℂ)^(2*k+1) = (-1)^k * (-I) := by
      rw [pow_succ, pow_mul]; congr 2; simp [sq, Complex.I_mul_I]
    have h2 : ¬ Even (2*k+1) := by simp
    have h3 : (2*k+1)/2 = k := by omega
    simp [this, h2, h3]
    ring

theorem scalar_identity (T : ℕ → ℕ → ℕ)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k))
    (n : ℕ) : uq T n = ∑ t ∈ Finset.range (n+1),
      (n.choose t : ℚ) * (ev t * cq T (n-t) - od t * uq T (n-t)) := by
  have h := diagonal_ode_coefficients T h0 h1 hT n
  have hU : ∀ m, U T m = (uq T m : ℂ) := by intro m; simp [U, uq, diag]
  have hC : ∀ m, C T m = (cq T m : ℂ) := by intro m; simp [C, cq, diag]
  simp only [hU, hC, pow_negI] at h
  have key : (∑ t ∈ Finset.range (n+1), (n.choose t : ℂ) * (((ev t : ℂ) - I * (od t : ℂ)) *
      ((uq T (n-t) : ℂ) + I * (cq T (n-t) : ℂ)))) =
      ((∑ t ∈ Finset.range (n+1), (n.choose t : ℚ) * (ev t * uq T (n-t) + od t * cq T (n-t)) : ℚ) : ℂ)
      + I * ((∑ t ∈ Finset.range (n+1), (n.choose t : ℚ) * (ev t * cq T (n-t) - od t * uq T (n-t)) : ℚ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := Complex.I_sq
    linear_combination (-(n.choose t : ℂ) * (od t : ℂ) * (cq T (n-t) : ℂ)) * this
  rw [key] at h
  have := congrArg Complex.im h
  simp at this; exact_mod_cast this

noncomputable abbrev Dq := @PowerSeries.derivative ℚ _

noncomputable def Lop (f : PowerSeries ℚ) : PowerSeries ℚ :=
  X * Dq (Dq f) + Dq f

theorem coeff_Lop (f : PowerSeries ℚ) (j : ℕ) :
    coeff j (Lop f) = ((j:ℚ)+1)^2 * coeff (j+1) f := by
  unfold Lop
  rcases j with _ | j
  · rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative]; simp
  · rw [map_add, PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_derivative]
    push_cast
    ring

noncomputable def Useries (T : ℕ → ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => uq T j / (j.factorial : ℚ)

theorem coeff_Lop_U (T : ℕ → ℕ → ℕ) (n : ℕ) :
    coeff n (Lop (Useries T)) = cq T n / (n.factorial : ℚ) := by
  rw [coeff_Lop]
  simp only [Useries, PowerSeries.coeff_mk, uq, cq, Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem series_identity (T : ℕ → ℕ → ℕ)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k)) :
    PowerSeries.cos ℚ * Lop (Useries T) = (1 + PowerSeries.sin ℚ) * Useries T := by
  ext n
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  have hs := scalar_identity T h0 h1 hT n
  rw [PowerSeries.coeff_mul, add_mul, one_mul, map_add, mul_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
  have hb : ∀ k ∈ Finset.range (n+1), (n.factorial : ℚ) * (coeff k (PowerSeries.cos ℚ) *
      coeff (n-k) (Lop (Useries T))) = (n.choose k : ℚ) * (ev k * cq T (n-k)) := by
    intro k hk
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [coeff_Lop_U, Nat.cast_choose ℚ hk', ev]
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : ((n-k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hc : ∀ k ∈ Finset.range (n+1), (n.factorial : ℚ) * (coeff k (PowerSeries.sin ℚ) *
      coeff (n-k) (Useries T)) = (n.choose k : ℚ) * (od k * uq T (n-k)) := by
    intro k hk
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [Nat.cast_choose ℚ hk', od]
    simp only [Useries, PowerSeries.coeff_mk]
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : ((n-k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl hb, Finset.sum_congr rfl hc]
  simp only [Useries, PowerSeries.coeff_mk]
  have e : (n.factorial : ℚ) * (uq T n / n.factorial) = uq T n := by field_simp
  rw [e, hs, ← Finset.sum_add_distrib] 
  exact Finset.sum_congr rfl fun x _ => by ring
end Link1
#print axioms scalar_identity
#print axioms series_identity
end LuschnyBridge
