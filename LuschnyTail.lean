import Std

namespace LuschnyTail

/-- Product of k consecutive integers beginning at x. -/
def rising (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => rising x k * (x + k)

private theorem rising_congr (x y m : Nat) (h : x % m = y % m) (k : Nat) :
    rising x k % m = rising y k % m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rising]
    rw [Nat.mul_mod, ih, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]

set_option maxRecDepth 20000 in
private theorem eight (x : Nat) : 128 ∣ rising x 8 := by
  have tab : ∀ r : Fin 128, rising r.val 8 % 128 = 0 := by decide
  exact Nat.dvd_iff_mod_eq_zero.mpr <| (rising_congr x (x % 128) 128
    (Nat.mod_mod _ _).symm 8).trans (tab ⟨_, Nat.mod_lt _ (by decide)⟩)

private theorem pair (x : Nat) : 2 ∣ x * (x+1) := by
  by_cases h : 2 ∣ x
  · exact Nat.dvd_mul_right_of_dvd h _
  · have hh : 2 ∣ (x+1) := by omega
    exact Nat.dvd_mul_left_of_dvd hh _

private theorem block (x e : Nat) : 2^(4+e+3) ∣ rising x (2*(4+e)) := by
  induction e with
  | zero => exact eight x
  | succ e ih =>
    let k := 2*(4+e)
    have hk : 2*(4+(e+1)) = k+2 := by dsimp [k]; omega
    have hp : 4+(e+1)+3 = (4+e+3)+1 := by omega
    rw [hk, hp, Nat.pow_succ, rising, rising, Nat.mul_assoc]
    exact Nat.mul_dvd_mul ih (pair (x+k))

/-- The falling product (q)_(2h), for 2h ≤ q, begins at q+1−2h
    when its factors are written in increasing order. -/
theorem squared_falling_tail (q h : Nat) (_hq : 2*h ≤ q) (hh : 4 ≤ h) :
    2^(2*h+6) ∣ (rising (q+1-2*h) (2*h))^2 := by
  let e := h-4
  have he : h = 4+e := by dsimp [e]; omega
  have hb : 2^(h+3) ∣ rising (q+1-2*h) (2*h) := by
    rw [he]
    exact block _ _
  have hp : 2*h+6 = (h+3)+(h+3) := by omega
  rw [hp, Nat.pow_add, Nat.pow_two]
  exact Nat.mul_dvd_mul hb hb

#print axioms squared_falling_tail
end LuschnyTail
