import Mathlib
import LuschnyEvenCert

namespace LuschnyLink3

def fall2 (q : ℤ) : ℤ := q * (q-1)
def factor (r : ℤ) : ℤ := (2*r+1)*r*r
def a0 (q : ℤ) : ℤ := 40320*(q+1)*(q*q+1)
def a1 (q : ℤ) : ℤ := 1680*(fall2 q)^2*(factor (q-2)-3)
def a2 (q : ℤ) : ℤ := 84*(fall2 q * fall2 (q-2))^2*(2*factor (q-4)-5)
def a3 (q : ℤ) : ℤ := (fall2 q * fall2 (q-2) * fall2 (q-4))^2*(17*factor (q-6)-42)

private theorem dvd_of_zmod {n : ℤ} (h : ((n : ℤ) : ZMod 256) = 0) : (256:ℤ) ∣ n := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd n 256).mp (by simpa using h)
  exact_mod_cast this

theorem a0_dvd (m : ℤ) : 256 ∣ a0 (2*m+1) := by
  apply dvd_of_zmod
  have : ∀ x : ZMod 256, 40320*(2*x+1+1)*((2*x+1)*(2*x+1)+1) = 0 := by decide +kernel
  simpa [a0] using this (m : ZMod 256)

theorem a1_dvd (m : ℤ) : 256 ∣ a1 (2*m+1) := by
  apply dvd_of_zmod
  have : ∀ x : ZMod 256, 1680*((2*x+1)*((2*x+1)-1))^2*((2*((2*x+1)-2)+1)*((2*x+1)-2)*((2*x+1)-2)-3) = 0 := by decide +kernel
  simpa [a1, fall2, factor] using this (m : ZMod 256)

theorem a2_dvd (m : ℤ) : 256 ∣ a2 (2*m+1) := by
  apply dvd_of_zmod
  have : ∀ x : ZMod 256, 84*(((2*x+1)*((2*x+1)-1))*(((2*x+1)-2)*(((2*x+1)-2)-1)))^2*(2*((2*((2*x+1)-4)+1)*((2*x+1)-4)*((2*x+1)-4))-5) = 0 := by decide +kernel
  simpa [a2, fall2, factor] using this (m : ZMod 256)

theorem a3_dvd (m : ℤ) : 256 ∣ a3 (2*m+1) := by
  apply dvd_of_zmod
  have : ∀ x : ZMod 256, (((2*x+1)*((2*x+1)-1))*(((2*x+1)-2)*(((2*x+1)-2)-1))*(((2*x+1)-4)*(((2*x+1)-4)-1)))^2*(17*((2*((2*x+1)-6)+1)*((2*x+1)-6)*((2*x+1)-6))-42) = 0 := by decide +kernel
  simpa [a3, fall2, factor] using this (m : ZMod 256)

/-- replacing w by w % 16 changes a*w by a multiple of 4096 when 256 ∣ a -/
theorem mod16_replace {a : ℤ} (h : 256 ∣ a) (w : ℤ) : 4096 ∣ a*w - a*(w%16) := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c*(w/16), ?_⟩
  have e : w = w%16+16*(w/16) := (Int.emod_add_mul_ediv w 16).symm
  nth_rewrite 1 [e]
  ring

/-- rhs as in LuschnyEvenCert, q = 2k+7 -/
def rhs (k : ℕ) (w x y z : ℤ) : ℤ :=
  let q : ℤ := (2*k+7 : ℕ)
  a0 q*w + a1 q*x + a2 q*y + a3 q*z

theorem rhs_mod16 (k : ℕ) (w x y z : ℤ) :
    4096 ∣ rhs k w x y z - rhs k (w%16) (x%16) (y%16) (z%16) := by
  have hq : ((2*k+7 : ℕ) : ℤ) = 2*((k:ℤ)+3)+1 := by push_cast; ring
  have h0 := mod16_replace (a0_dvd ((k:ℤ)+3)) w
  have h1 := mod16_replace (a1_dvd ((k:ℤ)+3)) x
  have h2 := mod16_replace (a2_dvd ((k:ℤ)+3)) y
  have h3 := mod16_replace (a3_dvd ((k:ℤ)+3)) z
  simp only [rhs, hq]
  have := dvd_add (dvd_add (dvd_add h0 h1) h2) h3
  convert this using 1; ring


/-- A_h(q) for h ≥ 1, q natural, t tangent coefficients -/
noncomputable def A (t : ℕ → ℚ) (h q : ℕ) : ℚ :=
  ((q.descFactorial (2*h) : ℕ) : ℚ)^2 / 2^(2*h+2) *
    ((2*((q:ℚ)-2*h)+1)*((q:ℚ)-2*h)^2 * t (2*h+1) - t (2*h-1))

theorem match1 (t : ℕ → ℚ) (t1 : t 1 = 1) (t3 : t 3 = 1/3) (k : ℕ) :
    80640 * A t 1 (2*k+7) = (a1 ((2*k+7 : ℕ) : ℤ) : ℚ) := by
  have hd : (2*k+7).descFactorial 2 = (2*k+7)*(2*k+6) := by
    simp [Nat.descFactorial_succ]; ring
  simp only [A, hd, a1, fall2, factor]
  norm_num [t1, t3]
  push_cast
  ring

theorem match2 (t : ℕ → ℚ) (t3 : t 3 = 1/3) (t5 : t 5 = 2/15) (k : ℕ) :
    80640 * A t 2 (2*k+7) = (a2 ((2*k+7 : ℕ) : ℤ) : ℚ) := by
  have hd : (2*k+7).descFactorial 4 = (2*k+7)*(2*k+6)*(2*k+5)*(2*k+4) := by
    simp [Nat.descFactorial_succ]; ring
  simp only [A, hd, a2, fall2, factor]
  norm_num [t3, t5]
  push_cast
  ring

theorem match3 (t : ℕ → ℚ) (t5 : t 5 = 2/15) (t7 : t 7 = 17/315) (k : ℕ) :
    80640 * A t 3 (2*k+7) = (a3 ((2*k+7 : ℕ) : ℤ) : ℚ) := by
  have hd : (2*k+7).descFactorial 6 = (2*k+7)*(2*k+6)*(2*k+5)*(2*k+4)*(2*k+3)*(2*k+2) := by
    simp [Nat.descFactorial_succ]; ring
  simp only [A, hd, a3, fall2, factor]
  norm_num [t5, t7]
  push_cast
  ring

theorem match0 (k : ℕ) :
    80640 * (((((2*k+7 : ℕ):ℚ)+1)*(((2*k+7 : ℕ):ℚ)^2+1))/2) = (a0 ((2*k+7 : ℕ) : ℤ) : ℚ) := by
  simp only [a0]; push_cast; ring


theorem pn_int (z : ℤ) : padicNorm 2 (z : ℚ) ≤ 1 := padicNorm.of_int z


theorem tail_bound (t : ℕ → ℚ) (ht : ∀ j, padicNorm 2 (t j) ≤ 1)
    (h q : ℕ) (hh : 4 ≤ h) (hq : 2*h ≤ q)
    (hF : 2^(2*h+6) ∣ (q.descFactorial (2*h))^2) :
    padicNorm 2 (80640 * A t h q) ≤ (2:ℚ)^(-(12:ℤ)) := by
  obtain ⟨m, hm⟩ := hF
  have hB : padicNorm 2 ((2*((q:ℚ)-2*h)+1)*((q:ℚ)-2*h)^2 * t (2*h+1) - t (2*h-1)) ≤ 1 := by
    have hr : ((q:ℚ)-2*h) = (((q-2*h : ℕ)) : ℤ) := by
      push_cast [Nat.cast_sub hq]; ring
    rw [hr]
    refine le_trans (padicNorm.sub) (max_le ?_ (ht _))
    rw [padicNorm.mul]
    have h1 : padicNorm 2 (2*(((q-2*h : ℕ) : ℤ) : ℚ)+1) ≤ 1 := by
      have := pn_int (2*((q-2*h : ℕ):ℤ)+1); push_cast at this ⊢; exact this
    have h2 : padicNorm 2 ((((q-2*h : ℕ) : ℤ) : ℚ)^2) ≤ 1 := by
      have := pn_int (((q-2*h : ℕ):ℤ)^2); push_cast at this ⊢; exact this
    rw [padicNorm.mul]
    exact mul_le_one₀ (mul_le_one₀ h1 (padicNorm.nonneg _) h2) (padicNorm.nonneg _) (ht _)
  have hA : A t h q = 16 * (m:ℚ) * ((2*((q:ℚ)-2*h)+1)*((q:ℚ)-2*h)^2 * t (2*h+1) - t (2*h-1)) := by
    unfold A
    have : (((q.descFactorial (2*h))^2 : ℕ) : ℚ) = 2^(2*h+6) * m := by exact_mod_cast hm
    push_cast at this
    rw [this]
    have : (2:ℚ)^(2*h+6) = 2^(2*h+2) * 16 := by rw [pow_add]; norm_num [pow_add]; ring
    rw [this]; field_simp
  rw [hA]
  have e : (80640:ℚ) * (16 * (m:ℚ) * ((2*((q:ℚ)-2*h)+1)*((q:ℚ)-2*h)^2 * t (2*h+1) - t (2*h-1)))
      = ((4096:ℤ):ℚ) * (((315:ℤ):ℚ) * (m:ℚ)) *
        ((2*((q:ℚ)-2*h)+1)*((q:ℚ)-2*h)^2 * t (2*h+1) - t (2*h-1)) := by push_cast; ring
  rw [e, padicNorm.mul, padicNorm.mul]
  have h4096 : padicNorm 2 ((4096:ℤ):ℚ) ≤ (2:ℚ)^(-(12:ℤ)) := by
    have := (padicNorm.dvd_iff_norm_le (p := 2) (n := 12) (z := 4096)).mp (by norm_num)
    simpa using this
  have h315 : padicNorm 2 (((315:ℤ):ℚ) * (m:ℚ)) ≤ 1 := by
    have := pn_int (315 * (m:ℤ)); push_cast at this ⊢; exact this
  calc _ ≤ (2:ℚ)^(-(12:ℤ)) * 1 * 1 := by
        gcongr
        all_goals exact padicNorm.nonneg _
    _ = _ := by ring


noncomputable def Afull (t : ℕ → ℚ) (h q : ℕ) : ℚ :=
  if h = 0 then (((q:ℚ)+1)*((q:ℚ)^2+1))/2 else A t h q

theorem link3 (v : ℕ → ℤ) (t : ℕ → ℚ)
    (t1 : t 1 = 1) (t3 : t 3 = 1/3) (t5 : t 5 = 2/15) (t7 : t 7 = 17/315)
    (ht : ∀ j, padicNorm 2 (t j) ≤ 1)
    (htail : ∀ q h : ℕ, 4 ≤ h → 2*h ≤ q → 2^(2*h+6) ∣ (q.descFactorial (2*h))^2)
    (hrec : ∀ k : ℕ, (v (k+4) : ℚ) =
      ∑ h ∈ Finset.range (k+4), Afull t h (2*k+7) * (v (k+3-h) : ℚ)) :
    ∀ k : ℕ, (80640*v (k+4) - rhs k (v (k+3)%16) (v (k+2)%16) (v (k+1)%16) (v k%16)) % 4096 = 0 := by
  intro k
  have hs := hrec k
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : 4 ≤ k+4)] at hs
  have h4 : ∑ h ∈ Finset.range 4, Afull t h (2*k+7) * (v (k+3-h) : ℚ)
      = ∑ h ∈ Finset.range 4, Afull t h (2*k+7) * (v (k+3-h) : ℚ) := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Afull] at hs
  have e1 : k+3-1 = k+2 := by omega
  have e2 : k+3-2 = k+1 := by omega
  have e3 : k+3-3 = k := by omega
  simp only [e1, e2, e3, Nat.add_sub_cancel_left, if_true, one_ne_zero, two_ne_zero,
    if_false, OfNat.ofNat_ne_zero, Nat.add_zero, zero_add] at hs
  set S := ∑ k_1 ∈ Finset.Ico 4 (k + 4),
        (if k_1 = 0 then (((2 * k + 7 : ℕ):ℚ) + 1) * (((2 * k + 7 : ℕ):ℚ) ^ 2 + 1) / 2 else A t k_1 (2 * k + 7)) * (v (k + 3 - k_1) : ℚ) with hSdef
  have hSn : padicNorm 2 (80640 * S) ≤ (2:ℚ)^(-(12:ℤ)) := by
    rw [hSdef, Finset.mul_sum]
    apply padicNorm.sum_le'
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [if_neg (by omega), ← mul_assoc, padicNorm.mul]
      calc _ ≤ (2:ℚ)^(-(12:ℤ)) * 1 :=
            mul_le_mul (tail_bound t ht i (2*k+7) (by omega) (by omega) (htail _ _ (by omega) (by omega)))
              (pn_int _) (padicNorm.nonneg _) (by positivity)
        _ = _ := by ring
    · positivity
  have m0 := match0 k
  have m1 := match1 t t1 t3 k
  have m2 := match2 t t3 t5 k
  have m3 := match3 t t5 t7 k
  have hc : ∀ w x y z : ℤ, ((rhs k w x y z : ℤ) : ℚ) =
      (a0 ((2*k+7:ℕ):ℤ) : ℚ)*w + (a1 ((2*k+7:ℕ):ℤ) : ℚ)*x + (a2 ((2*k+7:ℕ):ℤ) : ℚ)*y + (a3 ((2*k+7:ℕ):ℤ) : ℚ)*z := by
    intro w x y z; simp only [rhs]; push_cast; ring
  have hE : (((80640*v (k+4) - rhs k (v (k+3)) (v (k+2)) (v (k+1)) (v k) : ℤ)) : ℚ) = 80640 * S := by
    simp only [Int.cast_sub, Int.cast_mul, hc, Int.cast_ofNat]
    simp only [Nat.add_zero, Nat.sub_zero] at hs
    linear_combination 80640 * hs + (v (k+3) : ℚ) * m0 + (v (k+2) : ℚ) * m1 + (v (k+1) : ℚ) * m2 + (v k : ℚ) * m3
  have hd : (4096:ℤ) ∣ 80640*v (k+4) - rhs k (v (k+3)) (v (k+2)) (v (k+1)) (v k) := by
    have := (padicNorm.dvd_iff_norm_le (p := 2) (n := 12) (z := 80640*v (k+4) - rhs k (v (k+3)) (v (k+2)) (v (k+1)) (v k))).mpr (by rw [hE]; exact hSn)
    simpa using this
  have hr := rhs_mod16 k (v (k+3)) (v (k+2)) (v (k+1)) (v k)
  have : (4096:ℤ) ∣ 80640*v (k+4) - rhs k (v (k+3)%16) (v (k+2)%16) (v (k+1)%16) (v k%16) := by
    have := dvd_add hd hr
    convert this using 1; ring
  exact Int.emod_eq_zero_of_dvd this

end LuschnyLink3
#print axioms LuschnyLink3.link3

namespace Luschny

theorem rhs_eq (k : Nat) (w x y z : Int) : rhs k w x y z = LuschnyLink3.rhs k w x y z := by
  simp only [rhs, LuschnyLink3.rhs, Id.run, pure, LuschnyLink3.a0, LuschnyLink3.a1, LuschnyLink3.a2, LuschnyLink3.a3,
    LuschnyLink3.fall2, LuschnyLink3.factor, fall2, factor, Int.pow_succ, Int.pow_zero, Int.one_mul]

end Luschny
#print axioms Luschny.rhs_eq
