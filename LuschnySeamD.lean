import Mathlib
import LuschnyLink1
import LuschnyLink2

/-! Seam between link 2 and `LuschnyIntegral.integral`: the normalized coefficient
`d G (2i+1)` of the odd part G of U equals b(2i+2)/4^i. -/

namespace LuschnySeamD
open PowerSeries

theorem d_odd (T : ℕ → ℕ → ℕ) (i : ℕ) :
    LuschnyLink2.d (PowerSeries.mk fun n =>
        if Even n then 0 else coeff n (LuschnyBridge.Useries T)) (2*i+1) =
      ((T (2*i+2) (2*i+2) : ℤ) : ℚ) / 2^(2*i) := by
  have hne : ¬ Even (2*i+1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)
  have hf : ((2*i+1).factorial : ℚ) ≠ 0 := by positivity
  simp only [LuschnyLink2.d, PowerSeries.coeff_mk, hne, if_false, LuschnyBridge.Useries,
    LuschnyBridge.uq, Nat.add_sub_cancel, Int.cast_natCast]
  field_simp

#print axioms d_odd

end LuschnySeamD
