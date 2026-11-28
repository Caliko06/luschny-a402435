import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic
namespace LuschnyOdd

private theorem ratio_small {n : ℕ} (hn : 0 < n) :
    padicNorm 2 ((2 : ℚ)^n / (n.factorial : ℚ)) < 1 := by
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hv : multiplicity 2 n.factorial < n :=
    multiplicity_factorial_lt_of_ne_zero 2 (by omega)
  rw [padicNorm.eq_zpow_of_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) hf),
    padicValRat.div (pow_ne_zero _ (by norm_num)) hf, padicValRat.pow, padicValRat.of_nat]
  have he : padicValRat 2 (2:ℚ) = 1 := by
    norm_num [padicValRat]
    exact padicValInt.self (by decide : 1 < 2)
  rw [he]
  apply zpow_lt_one_of_neg₀ (by norm_num)
  simp only [mul_one]
  omega

def term (u : ℕ → ℕ) (r s : ℕ) : ℚ :=
  (-1:ℚ)^(r-s) *
  ((Nat.choose (2*r) (2*s) : ℚ) + (Nat.choose (2*r) (2*s+1) : ℚ)/(2*s+1 : ℕ)) *
  u s * ((2:ℚ)^(2*s) / ((2*s).factorial : ℚ))

private lemma sign_unit (k : ℕ) : padicNorm 2 ((-1:ℚ)^k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ]

private theorem term_small {u : ℕ → ℕ} {r s : ℕ} (hs : 0 < s) :
    padicNorm 2 (term u r s) < 1 := by
  have ho : padicNorm 2 ((2*s+1 : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (by omega)
  have ha := padicNorm.of_nat (p := 2) ((2*r).choose (2*s))
  have hb := padicNorm.of_nat (p := 2) ((2*r).choose (2*s+1))
  have hc := padicNorm.of_nat (p := 2) (u s)
  have hd := ratio_small (n := 2*s) (by omega)
  have hbr : padicNorm 2 (((2*r).choose (2*s) : ℚ) + ((2*r).choose (2*s+1) : ℚ)/((2*s+1 : ℕ) : ℚ)) ≤ 1 := by
    apply padicNorm.nonarchimedean.trans (max_le ha _)
    rw [padicNorm.div, ho, div_one]
    exact hb
  unfold term
  rw [padicNorm.mul, padicNorm.mul, padicNorm.mul, sign_unit, one_mul]
  apply lt_of_le_of_lt _ hd
  calc
    _ ≤ (1*1) * padicNorm 2 ((2:ℚ)^(2*s) / ((2*s).factorial : ℚ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hbr hc (padicNorm.nonneg _) (by norm_num)) (padicNorm.nonneg _)
    _ = _ := by ring

/-- The sum is the coefficient of cos(x) L G_odd − sin(x) G_odd,
    after combining the two terms involving b(2s+2) = 2^(2s) u(s). -/
theorem odd_valuation (u : ℕ → ℕ) (hu : u 0 = 1) (r b : ℕ)
    (htransform : (b : ℚ) / (2*r).factorial =
      ∑ s ∈ Finset.range (r+1), term u r s) :
    multiplicity 2 b = 2*r - (Nat.digits 2 (2*r)).sum := by
  have ht : padicNorm 2 (term u r 0) = 1 := by
    have ho : padicNorm 2 ((1+2*r : ℕ) : ℚ) = 1 :=
      (padicNorm.nat_eq_one_iff _).2 (by omega)
    simp [term, hu, padicNorm.mul] at *
    exact_mod_cast ho
  have hsum : padicNorm 2 (∑ s ∈ Finset.range r, term u r (s+1)) < 1 :=
    padicNorm.sum_lt' (fun i _ => term_small (by omega)) (by norm_num)
  have hunit : padicNorm 2 ((b:ℚ)/(2*r).factorial) = 1 := by
    rw [htransform, Finset.sum_range_succ', padicNorm.add_eq_max_of_ne (by rw [ht]; exact hsum.ne),
      ht, max_eq_right hsum.le]
  have hz : b ≠ 0 := by
    rintro rfl
    simp at hunit
  have hf : (((2*r).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : (b:ℚ) ≠ 0 := by exact_mod_cast hz
  rw [padicNorm.eq_zpow_of_ne_zero (div_ne_zero hb hf), padicValRat.div hb hf,
    padicValRat.of_nat, padicValRat.of_nat] at hunit
  have he : (-(↑(multiplicity 2 b) - ↑(multiplicity 2 (2*r).factorial)) : ℤ) = 0 :=
    (zpow_eq_one_iff_right₀ (by norm_num : (0:ℚ)≤2) (by norm_num : (2:ℚ) ≠ 1)).mp hunit
  have hfact := Nat.Prime.sub_one_mul_multiplicity_factorial (n:=2*r) Nat.prime_two
  simp at hfact
  omega

/-- Extraction directly from the sequence b and its even-index lower bound.
    Binomial coefficients outside the row are zero. -/
theorem odd_valuation_of_transform (b : ℕ → ℕ) (hb : b 2 = 1)
    (he : ∀ s, 2^(2*s) ∣ b (2*s+2)) (r : ℕ)
    (ht : (b (2*r+1) : ℚ) / (2*r).factorial =
      ∑ s ∈ Finset.range (r+1), (-1:ℚ)^(r-s) *
        ((Nat.choose (2*r) (2*s) : ℚ) + (Nat.choose (2*r) (2*s+1) : ℚ)/(2*s+1 : ℕ)) *
        (b (2*s+2) : ℚ) / ((2*s).factorial : ℚ)) :
    multiplicity 2 (b (2*r+1)) = 2*r - (Nat.digits 2 (2*r)).sum := by
  choose u hu using he
  have h0 := hu 0
  simp [hb] at h0
  apply odd_valuation u h0.symm r _ 
  rw [ht]
  apply Finset.sum_congr rfl
  intro s _
  unfold term
  rw [hu s]
  push_cast
  ring

#print axioms odd_valuation_of_transform
end LuschnyOdd
