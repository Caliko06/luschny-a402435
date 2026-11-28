import Std

namespace Luschny

-- Listed in increasing order of even n from 2 to 32.
def residues : Array Int := #[1, 2, 8, 7, 9, 10, 12, 7, 9, 2, 8, 7, 9, 10, 12, 15]

-- Index k corresponds to q = 2*k+7. The four inputs have indices k+3,...,k.
def d (k : Nat) : Int := residues[k % 16]!

def fall2 (q : Int) : Int := q * (q-1)
def factor (r : Int) : Int := (2*r+1)*r*r

-- Clear denominators by D = 315 * 256 = 80640.
def rhs (k : Nat) (w x y z : Int) : Int := Id.run do
  let q : Int := (2*k+7 : Nat)
  let f2 := fall2 q
  let f4 := f2 * fall2 (q-2)
  let f6 := f4 * fall2 (q-4)
  let a0 := 40320*(q+1)*(q*q+1)
  let a1 := 1680*f2^2*(factor (q-2)-3)
  let a2 := 84*f4^2*(2*factor (q-4)-5)
  let a3 := f6^2*(17*factor (q-6)-42)
  return a0*w + a1*x + a2*y + a3*z

def discrepancy (k : Nat) : Int :=
  80640*d (k+4) - rhs k (d (k+3)) (d (k+2)) (d (k+1)) (d k)

def check (k : Nat) : Bool := discrepancy k % 4096 == 0

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem finite_certificate : (List.range 2048).all check = true := by decide +kernel

private def EqMod (a b : Int) := a % 4096 = b % 4096
private theorem congr_self (a : Int) : EqMod a a := rfl
private theorem congr_add {a b c d : Int} (h : EqMod a b) (i : EqMod c d) :
    EqMod (a+c) (b+d) := by
  unfold EqMod at *
  rw [Int.add_emod a, Int.add_emod b, h, i]
private theorem congr_sub {a b c d : Int} (h : EqMod a b) (i : EqMod c d) :
    EqMod (a-c) (b-d) := by
  unfold EqMod at *
  rw [Int.sub_emod a, Int.sub_emod b, h, i]
private theorem congr_mul {a b c d : Int} (h : EqMod a b) (i : EqMod c d) :
    EqMod (a*c) (b*d) := by
  unfold EqMod at *
  rw [Int.mul_emod a, Int.mul_emod b, h, i]

private theorem d_reduce (k j : Nat) : d (k+j) = d (k%2048+j) := by
  have h : (k+j)%16 = (k%2048+j)%16 := by omega
  simp only [d, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem reduce (k : Nat) : EqMod (discrepancy k) (discrepancy (k%2048)) := by
  have hq : EqMod ((2*k+7 : Nat) : Int) ((2*(k%2048)+7 : Nat) : Int) := by
    unfold EqMod
    omega
  have hd := d_reduce k
  have hd0 : d k = d (k%2048) := by simpa using hd 0
  simp only [discrepancy, rhs, Id.run, pure, fall2, factor, Int.pow_succ, Int.pow_zero,
    Int.one_mul, hd 1, hd 2, hd 3, hd 4, hd0]
  repeat' first | with_reducible exact hq | with_reducible apply congr_self | with_reducible apply congr_add | with_reducible apply congr_sub | with_reducible apply congr_mul

theorem universal_certificate (k : Nat) : discrepancy k % 4096 = 0 := by
  have h := List.all_eq_true.mp finite_certificate (k%2048)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h' : discrepancy (k%2048) % 4096 = 0 := by simpa [check] using h
  exact (reduce k).trans h'


private theorem d_canonical (k : Nat) : d k % 16 = d k := by
  unfold d
  have h : k % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize k % 16 = j at h ⊢
  have all : (List.range 16).all (fun i => residues[i]! % 16 == residues[i]!) = true := by decide
  have h' := List.all_eq_true.mp all j (List.mem_range.mpr h)
  simpa using h'

-- Any integer sequence satisfying the normalized recurrence and its first four
-- residues has exactly the tabulated residues at every index.
theorem unique_residues (v : Nat → Int)
    (initial : ∀ n, n < 4 → v n % 16 = d n)
    (step : ∀ k, (80640*v (k+4) - rhs k
      (v (k+3)%16) (v (k+2)%16) (v (k+1)%16) (v k%16)) % 4096 = 0) :
    ∀ n, v n % 16 = d n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 4
    · exact initial n small
    · let k := n-4
      have hn : n = k+4 := by dsimp [k]; omega
      suffices v (k+4) % 16 = d (k+4) by simpa only [hn] using this
      have stepRow := step k
      rw [ih (k+3) (by omega), ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)] at stepRow
      have ref := universal_certificate k
      unfold discrepancy at ref
      have h := d_canonical (k+4)
      omega

-- The boundary data are computed directly from the original triangle.
def row : Nat → Array Nat
  | 0 => #[1]
  | n + 1 => Id.run do
    let prev := row n
    let mut acc := prev[n]!
    let mut out := #[0, acc]
    for i in [:n] do
      acc := acc + (n-1) * prev[n-1-i]!
      out := out.push acc
    return out

def diagonal (n : Nat) : Nat := (row n)[n]!

theorem triangle_initial (k : Fin 4) :
    diagonal (2*k.val+2) % (16*2^(2*k.val)) =
    (d k.val).toNat * 2^(2*k.val) := by
  revert k
  decide +kernel

#print axioms triangle_initial
#print axioms universal_certificate
#print axioms unique_residues
end Luschny
