import Mathlib
import LuschnySeries

namespace LuschnyLink2
open PowerSeries Finset LuschnyCoefficients

-- Intermediate lemma: the antidiagonal sum splits into the two tangent-weighted
-- sums (one through coeff (s+1) f, one through lag f s), indexed by i = p.1 in range (q+1).
theorem split_sum (f t : S) (q : ℕ) :
    ∑ p ∈ antidiagonal q, coeff p.1 t *
        (((2*(p.2 : ℚ)+3)*((p.2 : ℚ)+1)^2)*coeff (p.2+1) f - lag f p.2) =
      ∑ i ∈ range (q+1), coeff i t * (((2*((q-i : ℕ) : ℚ)+3)*(((q-i : ℕ) : ℚ)+1)^2)*coeff (q-i+1) f)
      - ∑ i ∈ range (q+1), coeff i t * lag f (q-i) := by
  rw [← sum_sub_distrib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  ring

-- Terms with even tangent index vanish; only odd i survive.
theorem split_sum_odd (f t : S) (ht : ∀ n, Even n → coeff n t = 0) (q : ℕ) :
    ∑ p ∈ antidiagonal q, coeff p.1 t *
        (((2*(p.2 : ℚ)+3)*((p.2 : ℚ)+1)^2)*coeff (p.2+1) f - lag f p.2) =
      ∑ p ∈ (antidiagonal q).filter (fun p => ¬ Even p.1), coeff p.1 t *
        (((2*(p.2 : ℚ)+3)*((p.2 : ℚ)+1)^2)*coeff (p.2+1) f - lag f p.2) := by
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : Even p.1
  · simp [h, ht _ h]
  · simp [h]

#print axioms split_sum
#print axioms split_sum_odd

theorem sum_range_two_mul (g : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (2*n), g i = ∑ h ∈ range n, (g (2*h) + g (2*h+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

-- Lemma 1: the coeff (s+1) f sum, odd i = 2h+1, r = q-2h, q = 2m+1.
theorem sum_one_odd (f t : S) (ht : ∀ n, Even n → coeff n t = 0) (m : ℕ) :
    ∑ i ∈ range (2*m+1+1), coeff i t * (((2*((2*m+1-i : ℕ) : ℚ)+3)*(((2*m+1-i : ℕ) : ℚ)+1)^2)*coeff (2*m+1-i+1) f)
    = ∑ h ∈ range (m+1), coeff (2*h+1) t *
        ((2*((2*m+1-2*h : ℕ) : ℚ)+1)*((2*m+1-2*h : ℕ) : ℚ)^2 * coeff (2*m+1-2*h) f) := by
  rw [show 2*m+1+1 = 2*(m+1) by ring, sum_range_two_mul]
  apply sum_congr rfl
  intro h hh
  rw [mem_range] at hh
  obtain ⟨k, rfl⟩ : ∃ k, m = h + k := ⟨m - h, by omega⟩
  rw [ht (2*h) (even_two_mul h), zero_mul, zero_add]
  have e1 : 2*(h+k)+1-(2*h+1) = 2*k := by omega
  have e2 : 2*(h+k)+1-2*h = 2*k+1 := by omega
  rw [e1, e2]
  push_cast
  ring_nf

-- Lemma 2: the lag sum, odd i = 2j+1 (so h = j+1, i = 2h-1), r = q-2(j+1).
theorem sum_lag_odd (f t : S) (ht : ∀ n, Even n → coeff n t = 0) (m : ℕ) :
    ∑ i ∈ range (2*m+1+1), coeff i t * lag f (2*m+1-i)
    = ∑ j ∈ range m, coeff (2*j+1) t * coeff (2*m+1-2*(j+1)) f := by
  rw [show 2*m+1+1 = 2*(m+1) by ring, sum_range_two_mul, sum_range_succ]
  have hl : coeff (2*m+1) t * lag f (2*m+1-(2*m+1)) = 0 := by simp [lag]
  have h0 : coeff (2*m) t * lag f (2*m+1-2*m) = 0 := by rw [ht _ (even_two_mul m)]; simp
  rw [show 2*m+1 = 2*m+1 from rfl, h0, zero_add, hl, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [ht (2*j) (even_two_mul j), zero_mul, zero_add]
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - (j+1), by omega⟩
  have e1 : 2*(j+1+k)+1-(2*j+1) = (2*(j+1+k)+1-2*(j+1)) + 1 := by omega
  rw [e1]
  simp [lag]

#print axioms sum_one_odd
#print axioms sum_lag_odd

-- Combined: for q = 2m+1, f arbitrary, t with even coeffs 0 and t_1 = 1.
theorem paired_form (f t : S) (ode : L (L f) = X * L f + 2 * E f + 2*f + t * (2*E (L f) + 3*L f - X*f))
    (ht : ∀ n, Even n → coeff n t = 0) (t1 : coeff 1 t = 1) (m : ℕ) :
    (((2*m+1 : ℕ) : ℚ)+2)^2*(((2*m+1 : ℕ) : ℚ)+1)^2*coeff (2*m+1+2) f =
      ((((2*m+1 : ℕ) : ℚ))^2+2*((2*m+1 : ℕ) : ℚ)+2 + (2*((2*m+1 : ℕ) : ℚ)+1)*(((2*m+1 : ℕ) : ℚ))^2) * coeff (2*m+1) f +
      ∑ j ∈ range m, (coeff (2*j+3) t * ((2*((2*m+1-2*(j+1) : ℕ) : ℚ)+1)*((2*m+1-2*(j+1) : ℕ) : ℚ)^2)
          - coeff (2*j+1) t) * coeff (2*m+1-2*(j+1)) f := by
  rw [scalar_coefficients f t ode (2*m+1), split_sum, sum_one_odd f t ht, sum_lag_odd f t ht,
    sum_range_succ' _ m]
  simp only [t1, Nat.mul_zero, Nat.sub_zero, mul_zero, zero_add, one_mul]
  simp only [sub_mul, sum_sub_distrib]
  push_cast
  have h : ∀ k ∈ range m, coeff (2*(k+1)+1) t *
              ((2 * ((2 * m + 1 - 2 * (k + 1) : ℕ) : ℚ) + 1) * ((2 * m + 1 - 2 * (k + 1) : ℕ) : ℚ) ^ 2 *
                coeff (2 * m + 1 - 2 * (k + 1)) f) =
      coeff (2*k+3) t * ((2 * ((2 * m + 1 - 2 * (k + 1) : ℕ) : ℚ) + 1) * ((2 * m + 1 - 2 * (k + 1) : ℕ) : ℚ) ^ 2) *
            coeff (2 * m + 1 - 2 * (k + 1)) f := by
    intro k _
    rw [show 2*(k+1)+1 = 2*k+3 by ring]; ring
  rw [sum_congr rfl h]
  ring

#print axioms paired_form

noncomputable def d (f : S) (n : ℕ) : ℚ := coeff n f * ((n.factorial : ℚ))^2 / 2^(n-1)

theorem term_norm (f : S) (j k m : ℕ) (hm : m = j+1+k) (X : ℚ) :
    ((((2*m+1).factorial : ℚ))^2 / 2^(2*m+1+1)) * (X * coeff (2*m+1-2*(j+1)) f) =
      ((2*m+1).descFactorial (2*(j+1)) : ℚ)^2 / 2^(2*(j+1)+2) * X * d f (2*m+1-2*(j+1)) := by
  have e : 2*m+1-2*(j+1) = 2*k+1 := by omega
  have hn := normalize_lag (2*k) (j+1)
  simp only at hn
  rw [e, show 2*m+1 = 2*k+1+2*(j+1) by omega]
  rw [show 2*k+1+2*(j+1)+1 = 2*k+1+2*(j+1)+1 from rfl] 
  unfold d
  rw [show 2*k+1-1 = 2*k by omega]
  have hr : ((2*k+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((2*k+1+2*(j+1)).factorial : ℚ)^2 / 2^(2*k+1+2*(j+1)+1) =
      ((2*k+1+2*(j+1)).descFactorial (2*(j+1)) : ℚ)^2 / 2^(2*(j+1)+2) * (((2*k+1).factorial : ℚ)^2 / 2^(2*k)) := by
    rw [← mul_div_assoc] at hn
    have := hn
    field_simp at this ⊢
    linarith
  calc _ = (((2*k+1+2*(j+1)).factorial : ℚ)^2 / 2^(2*k+1+2*(j+1)+1)) * (X * coeff (2*k+1) f) := rfl
    _ = _ := by rw [this]; ring

theorem link2 (f t : S) (ode : L (L f) = X * L f + 2 * E f + 2*f + t * (2*E (L f) + 3*L f - X*f))
    (ht : ∀ n, Even n → coeff n t = 0) (t1 : coeff 1 t = 1) (m : ℕ) :
    d f (2*m+1+2) = (((2*m+1 : ℕ) : ℚ)+1)*((((2*m+1 : ℕ) : ℚ))^2+1)/2 * d f (2*m+1) +
      ∑ j ∈ range m, (((2*m+1).descFactorial (2*(j+1)) : ℚ)^2 / 2^(2*(j+1)+2) *
        (coeff (2*j+3) t * ((2*((2*m+1-2*(j+1) : ℕ) : ℚ)+1)*((2*m+1-2*(j+1) : ℕ) : ℚ)^2)
          - coeff (2*j+1) t)) * d f (2*m+1-2*(j+1)) := by
  have P := paired_form f t ode ht t1 m
  have hc : d f (2*m+1+2) = ((((2*m+1).factorial : ℚ))^2 / 2^(2*m+1+1)) *
      ((((2*m+1 : ℕ) : ℚ)+2)^2*(((2*m+1 : ℕ) : ℚ)+1)^2*coeff (2*m+1+2) f) := by
    unfold d
    rw [show 2*m+1+2 = (2*m+1)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      show 2*m+1+1+1-1 = 2*m+1+1 by omega]
    push_cast
    field_simp
    ring
  rw [hc, P, mul_add, mul_sum]
  congr 1
  · unfold d
    rw [show 2*m+1-1 = 2*m by omega]
    push_cast
    field_simp
    rw [pow_succ, pow_succ]
    ring
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    obtain ⟨k, hk⟩ : ∃ k, m = j+1+k := ⟨m-(j+1), by omega⟩
    rw [term_norm f j k m hk]

#print axioms term_norm
#print axioms link2
end LuschnyLink2
