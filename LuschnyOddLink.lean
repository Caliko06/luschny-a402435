import Mathlib
import LuschnyBoustro
import LuschnyOdd

noncomputable section
namespace LuschnyBridge
open Finset Complex

lemma imterm (k : ℕ) (x y : ℚ) :
    ((-I)^(2*k) * ((x:ℂ) + I * y)).im = ((-1:ℚ)^k * y : ℚ) ∧
    ((-I)^(2*k+1) * ((x:ℂ) + I * y)).im = ((-((-1:ℚ)^k * x) : ℚ)) := by
  have h : (-I)^2 = (-1:ℂ) := by simp [sq]
  have e1 : (-I)^(2*k) = (((-1:ℚ)^k : ℚ) : ℂ) := by rw [pow_mul, h]; simp
  rw [pow_succ, e1]
  generalize (-1:ℚ)^k = s
  constructor <;> simp [Complex.mul_im, -Complex.ofReal_ratCast]

lemma split_sum (g : ℕ → ℚ) (m : ℕ) :
    ∑ t ∈ range (2*m+1), g t = ∑ k ∈ range (m+1), g (2*k) + ∑ k ∈ range m, g (2*k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2*(m+1) = 2*m+1+1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k => g (2*k)) (m+1), sum_range_succ (fun k => g (2*k+1)) m]
    simp only [e]
    ring

theorem transform_identity (T : ℕ → ℕ → ℕ)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k))
    (r : ℕ) :
    ((T (2*r+1) (2*r+1) : ℕ) : ℚ) / (2*r).factorial =
      ∑ s ∈ Finset.range (r+1), (-1:ℚ)^(r-s) *
        ((Nat.choose (2*r) (2*s) : ℚ) + (Nat.choose (2*r) (2*s+1) : ℚ)/(2*s+1 : ℕ)) *
        (T (2*s+2) (2*s+2) : ℚ) / ((2*s).factorial : ℚ) := by
  set uq : ℕ → ℚ := fun m => (T (m+1) (m+1) : ℚ) / m.factorial with huq
  set cq : ℕ → ℚ := fun m => (T (m+2) (m+2) : ℚ) / m.factorial with hcq
  have hU : ∀ m, U T m = ((uq m : ℚ) : ℂ) := by intro m; simp [U, diag, huq]
  have hC : ∀ m, C T m = ((cq m : ℚ) : ℂ) := by intro m; simp [C, diag, hcq]
  have H := congrArg Complex.im (diagonal_ode_coefficients T h0 h1 hT (2*r))
  simp only [hU, hC, Complex.im_sum] at H
  set F : ℕ → ℚ := fun t => ((2*r).choose t : ℚ) *
    (if Even t then (-1:ℚ)^(t/2) * cq (2*r-t) else -((-1:ℚ)^(t/2) * uq (2*r-t))) with hF
  have term : ∀ t ∈ range (2*r+1), (((2*r).choose t : ℂ) * ((-I)^t * (((uq (2*r-t) : ℚ) : ℂ) + I * ((cq (2*r-t) : ℚ) : ℂ)))).im
      = ((F t : ℚ) : ℝ) := by
    intro t _
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · have := (imterm k (uq (2*r-2*k)) (cq (2*r-2*k))).1
      rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, this]
      have e : (2*k)/2 = k := by omega
      simp [hF, e]
    · have := (imterm k (uq (2*r-(2*k+1))) (cq (2*r-(2*k+1)))).2
      rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, this]
      have e : (2*k+1)/2 = k := by omega
      simp [hF, e]
  rw [sum_congr rfl term] at H
  have H3 : ((uq (2*r) : ℚ) : ℝ) = ((∑ t ∈ range (2*r+1), F t : ℚ) : ℝ) := by
    rw [Rat.cast_sum, ← H]; simp
  have key : uq (2*r) = ∑ t ∈ range (2*r+1), F t := Rat.cast_injective H3
  rw [split_sum F r] at key
  have hE : ∑ k ∈ range (r+1), F (2*k) = ∑ s ∈ range (r+1),
      (-1:ℚ)^(r-s) * (Nat.choose (2*r) (2*s) : ℚ) * ((T (2*s+2) (2*s+2) : ℚ) / ((2*s).factorial : ℚ)) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro s hs
    have hs : s ≤ r := by simp at hs; omega
    have h1 : 2*(r+1-1-s) = 2*r-(2*s) := by omega
    have e : (2*(r+1-1-s))/2 = r-s := by omega
    have h2 : 2*r-(2*r-2*s) = 2*s := by omega
    simp only [hF]
    rw [if_pos (even_two_mul _), e, h1, Nat.choose_symm (show 2*s ≤ 2*r by omega), h2]
    simp only [hcq]
    ring
  have hO : ∑ k ∈ range r, F (2*k+1) = ∑ s ∈ range r,
      (-1:ℚ)^(r-s) * (Nat.choose (2*r) (2*s+1) : ℚ) / (2*s+1 : ℕ) * ((T (2*s+2) (2*s+2) : ℚ) / ((2*s).factorial : ℚ)) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro s hs
    have hs : s < r := by simpa using hs
    have h1 : 2*(r-1-s)+1 = 2*r-(2*s+1) := by omega
    have e : (2*(r-1-s)+1)/2 = r-1-s := by omega
    have hp : (-1:ℚ)^(r-s) = -(-1)^(r-1-s) := by
      rw [show r-s = (r-1-s)+1 by omega, pow_succ]; ring
    have hodd : ¬ Even (2*(r-1-s)+1) := by simp [Nat.even_add_one]
    have h2 : 2*r-(2*r-(2*s+1)) = 2*s+1 := by omega
    simp only [hF]
    rw [if_neg hodd, e, h1, Nat.choose_symm (show 2*s+1 ≤ 2*r by omega), h2, hp]
    simp only [huq, Nat.factorial_succ]
    push_cast
    field_simp
  have hB : ∑ s ∈ range (r+1), (-1:ℚ)^(r-s) * (Nat.choose (2*r) (2*s+1) : ℚ) / (2*s+1 : ℕ) * ((T (2*s+2) (2*s+2) : ℚ) / ((2*s).factorial : ℚ))
      = ∑ s ∈ range r, (-1:ℚ)^(r-s) * (Nat.choose (2*r) (2*s+1) : ℚ) / (2*s+1 : ℕ) * ((T (2*s+2) (2*s+2) : ℚ) / ((2*s).factorial : ℚ)) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : 2*r < 2*r+1)]
    simp
  show uq (2*r) = _
  rw [key, hE, hO, ← hB, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  push_cast
  ring

#print axioms transform_identity
end LuschnyBridge

namespace LuschnyOdd

theorem odd_case (T : ℕ → ℕ → ℕ) (hT00 : T 0 0 = 1)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k))
    (he : ∀ s, 2^(2*s) ∣ T (2*s+2) (2*s+2)) (r : ℕ) :
    multiplicity 2 (T (2*r+1) (2*r+1)) = 2*r - (Nat.digits 2 (2*r)).sum := by
  have hb : T 2 2 = 1 := by
    have a := hT 2 2 le_rfl le_rfl
    have b := h1 2 (by norm_num)
    have c := h1 1 (by norm_num)
    simp at a b c
    omega
  exact odd_valuation_of_transform (fun n => T n n) hb he r
    (LuschnyBridge.transform_identity T h0 h1 hT r)

#print axioms odd_case
end LuschnyOdd
