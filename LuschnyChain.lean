import Mathlib
import LuschnyLink1
import LuschnyLink2
import LuschnyLink3
import LuschnyGlue
import LuschnyInstance
import LuschnyIntegral
import LuschnyInitial
import LuschnySeams
import LuschnySeamD
import LuschnyOddLink
import LuschnyFinal

/-! Even half of Luschny's conjecture, end to end from the triangle rules:
b(2k+2) = 4^k * v with v ≡ z_k (mod 16), z the 16-periodic residue table. -/

namespace LuschnyChain
open PowerSeries Finset

theorem afull_eq : LuschnyInstance.Afull = LuschnyLink3.Afull := rfl

theorem even_chain (T : ℕ → ℕ → ℕ) (hT00 : T 0 0 = 1)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k)) :
    ∀ k, ∃ w : ℤ, ((T (2*k+2) (2*k+2) : ℕ) : ℤ) = 2^(2*k) * w ∧ w % 16 = Luschny.d k := by
  have hode := LuschnyGlue.glue (LuschnyBridge.Useries T) (LuschnyBridge.series_identity T h0 h1 hT)
  dsimp only at hode
  have ode2 := LuschnyInstance.ode_bridge _ hode
  obtain ⟨⟨t1, t3, t5, t7⟩, tint⟩ := LuschnyInstance.tan_facts
  have H := LuschnyLink2.link2 _ LuschnyElimination.T ode2 (fun n hn => (tint n).2 hn) t1
  have hrec := LuschnyInstance.sum_convert _ (fun j => coeff j LuschnyElimination.T) H
  simp only [LuschnySeamD.d_odd, afull_eq] at hrec
  obtain ⟨i2, i4, i6, i8⟩ := LuschnyInitial.initial_values T hT00 h0 h1 hT
  have hdiv := LuschnyIntegral.integral (fun j => coeff j LuschnyElimination.T)
    (fun n => ((T n n : ℕ) : ℤ)) t1 t3 t5 t7 (fun j => (tint j).1) LuschnySeams.htail hrec
    (by intro k hk; interval_cases k <;> norm_num [i2, i4, i6, i8])
  let v : ℕ → ℤ := fun k => ((T (2*k+2) (2*k+2) : ℕ) : ℤ) / 2^(2*k)
  have hv : ∀ k, (v k : ℚ) = (((T (2*k+2) (2*k+2) : ℕ) : ℤ) : ℚ) / 2^(2*k) := by
    intro k
    simp only [v]
    rw [Int.cast_div (hdiv k) (by push_cast; positivity)]
    push_cast; ring
  have hrec3 : ∀ k : ℕ, (v (k+4) : ℚ) =
      ∑ h ∈ Finset.range (k+4), LuschnyLink3.Afull (fun j => coeff j LuschnyElimination.T) h (2*k+7)
        * (v (k+3-h) : ℚ) := by
    intro k
    simp only [hv]
    exact hrec k
  have step := LuschnyLink3.link3 v _ t1 t3 t5 t7 (fun j => (tint j).1) LuschnySeams.htail hrec3
  have res := Luschny.unique_residues v
    (by intro n hn; interval_cases n <;> simp only [v] <;> norm_num [i2, i4, i6, i8] <;> decide) step
  intro k
  exact ⟨v k, (Int.mul_ediv_cancel' (hdiv k)).symm, res k⟩

#print axioms even_chain

/-- Luschny's conjecture (OEIS A402435): for every triangle obeying the rules,
v₂(b n) = n + 1 - a n for all n ≥ 1, where b n = T n n. -/
theorem luschny (T : ℕ → ℕ → ℕ) (hT00 : T 0 0 = 1)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k)) :
    ∀ n, 1 ≤ n → padicValNat 2 (T n n) = n + 1 - LuschnyFinal.a n := by
  have he := even_chain T hT00 h0 h1 hT
  have hdiv : ∀ s, 2^(2*s) ∣ T (2*s+2) (2*s+2) := by
    intro s
    obtain ⟨w, hw, -⟩ := he s
    exact Int.natCast_dvd_natCast.mp (by rw [hw]; push_cast; exact dvd_mul_right _ _)
  have dd : ∀ k, LuschnyFinal.d k = Luschny.d k := fun k => rfl
  apply LuschnyFinal.luschny_from_links (fun n => T n n)
  · intro k
    obtain ⟨w, hw, hw16⟩ := he k
    exact ⟨w, hw, by rw [dd]; exact hw16⟩
  · intro r
    show emultiplicity 2 (T (2*r+1) (2*r+1)) = _
    rw [(Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, LuschnySeams.diag_pos T hT00 h1 hT _⟩
      ).emultiplicity_eq_multiplicity, LuschnyOdd.odd_case T hT00 h0 h1 hT hdiv r]

#print axioms luschny

end LuschnyChain
