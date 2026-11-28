import Mathlib
import LuschnySeries

namespace LuschnyInstance
open Finset

def A (t : ℕ → ℚ) (h q : ℕ) : ℚ :=
  ((q.descFactorial (2*h) : ℕ) : ℚ)^2 / 2^(2*h+2) * ((2*((q:ℚ)-2*h)+1)*((q:ℚ)-2*h)^2 * t (2*h+1) - t (2*h-1))

def Afull (t : ℕ → ℚ) (h q : ℕ) : ℚ :=
  if h = 0 then (((q:ℚ)+1)*((q:ℚ)^2+1))/2 else A t h q

theorem sum_convert (d t : ℕ → ℚ)
    (H : ∀ m : ℕ, d (2*m+1+2) = (((2*m+1:ℕ):ℚ)+1)*((((2*m+1:ℕ):ℚ))^2+1)/2 * d (2*m+1) +
      ∑ j ∈ range m, (((2*m+1).descFactorial (2*(j+1)) : ℚ)^2 / 2^(2*(j+1)+2) *
        (t (2*j+3) * ((2*((2*m+1-2*(j+1) : ℕ) : ℚ)+1)*((2*m+1-2*(j+1) : ℕ) : ℚ)^2) - t (2*j+1))) *
        d (2*m+1-2*(j+1))) (k : ℕ) :
    d (2*(k+4)+1) = ∑ h ∈ range (k+4), Afull t h (2*k+7) * d (2*(k+3-h)+1) := by
  have h0 := H (k+3)
  rw [sum_range_succ']
  have e1 : 2*(k+3)+1+2 = 2*(k+4)+1 := by ring
  rw [e1] at h0
  rw [h0]
  simp only [Afull, A]
  have e2 : 2*(k+3)+1 = 2*k+7 := by ring
  simp only [e2]
  simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.sub_zero]
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have e3 : 2*k+7-2*(j+1) = 2*(k+2-j)+1 := by omega
    have e4 : 2*(k+3-(j+1))+1 = 2*(k+2-j)+1 := by congr 1; omega
    have e5 : 2*(j+1)+1 = 2*j+3 := by ring
    have e6 : 2*(j+1)-1 = 2*j+1 := by omega
    have hc : ((2*k+7:ℕ):ℚ) - 2*((j+1:ℕ):ℚ) = ((2*(k+2-j)+1 : ℕ):ℚ) := by
      rw [← e3, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e3, e4, e5, e6, hc]
    ring

open LuschnyElimination in
theorem tan_facts :
    (PowerSeries.coeff 1 T = 1 ∧ PowerSeries.coeff 3 T = 1/3 ∧
      PowerSeries.coeff 5 T = 2/15 ∧ PowerSeries.coeff 7 T = 17/315) ∧
    ∀ j, padicNorm 2 (PowerSeries.coeff j T) ≤ 1 ∧ (Even j → PowerSeries.coeff j T = 0) :=
  ⟨LuschnyElimination.tangent_first_odd, LuschnySeries.actual_tangent_integral⟩

theorem L_bridge (f : PowerSeries ℚ) :
    LuschnyCoefficients.L f = LuschnyElimination.L f := by
  simp [LuschnyCoefficients.L, LuschnyElimination.L, Derivation.leibniz, smul_eq_mul, add_comm]

theorem E_bridge (f : PowerSeries ℚ) :
    LuschnyCoefficients.E f = PowerSeries.X * LuschnyElimination.D f := rfl

theorem ode_bridge (G : PowerSeries ℚ)
    (h : LuschnyElimination.L (LuschnyElimination.L G) =
      PowerSeries.X * LuschnyElimination.L G + 2 * PowerSeries.X * LuschnyElimination.D G + 2 * G +
      LuschnyElimination.T * (2 * PowerSeries.X * LuschnyElimination.D (LuschnyElimination.L G)
        + 3 * LuschnyElimination.L G - PowerSeries.X * G)) :
    LuschnyCoefficients.L (LuschnyCoefficients.L G) =
      PowerSeries.X * LuschnyCoefficients.L G + 2 * LuschnyCoefficients.E G + 2*G +
      LuschnyElimination.T * (2*LuschnyCoefficients.E (LuschnyCoefficients.L G)
        + 3*LuschnyCoefficients.L G - PowerSeries.X*G) := by
  simp only [L_bridge, E_bridge]
  rw [h]; ring

end LuschnyInstance
#print axioms LuschnyInstance.sum_convert
#print axioms LuschnyInstance.tan_facts
#print axioms LuschnyInstance.ode_bridge
