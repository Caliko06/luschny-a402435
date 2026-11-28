import Mathlib

namespace LuschnyFinal

def residues : Array Int := #[1, 2, 8, 7, 9, 10, 12, 7, 9, 2, 8, 7, 9, 10, 12, 15]
def d (k : Nat) : Int := residues[k % 16]!

def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then 1 + (Nat.digits 2 n).sum else
  match n % 16 with
  | 0 | 2 | 8 | 10 => 3
  | 4 | 12 => 2
  | 6 => 0
  | 14 => 1
  | _ => 0

lemma val_of (v : ℤ) (e : ℕ) (w : ℤ) (hw : ¬ (2:ℤ) ∣ w) (h : v = 2^e * w) :
    padicValInt 2 v = e := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  subst h
  rw [padicValInt.mul (by positivity) hw0]
  have : padicValInt 2 w = 0 := padicValInt.eq_zero_of_not_dvd hw
  have h2 : padicValInt 2 ((2:ℤ)^e) = e := by
    have := padicValInt.self (p := 2) (by norm_num)
    simp [padicValInt, padicValNat.prime_pow]
  omega

lemma digit_succ (r : ℕ) : (Nat.digits 2 (2*r+1)).sum = (Nat.digits 2 (2*r)).sum + 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have A : Nat.digits 2 (2*r+1) = 1 :: Nat.digits 2 r := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      have e1 : (2*r+1) % 2 = 1 := by omega
      have e2 : (2*r+1) / 2 = r := by omega
      rw [e1, e2]
    have B : Nat.digits 2 (2*r) = 0 :: Nat.digits 2 r := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      have e1 : (2*r) % 2 = 0 := by omega
      have e2 : (2*r) / 2 = r := by omega
      rw [e1, e2]
    rw [A, B]; simp; omega

def e (j : ℕ) : ℕ := match j with
  | 1 | 5 | 9 | 13 => 1
  | 2 | 10 => 3
  | 6 | 14 => 2
  | _ => 0

lemma v_val (k : ℕ) (v : ℤ) (hv : v % 16 = d k) : padicValInt 2 v = e (k % 16) := by
  have hj : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
  unfold d at hv
  generalize k % 16 = j at hj hv ⊢
  interval_cases j <;> simp [residues] at hv <;> simp only [e] <;>
  first
  | exact val_of v 0 (v / 2^0) (by omega) (by omega)
  | exact val_of v 1 (v / 2^1) (by omega) (by omega)
  | exact val_of v 2 (v / 2^2) (by omega) (by omega)
  | exact val_of v 3 (v / 2^3) (by omega) (by omega)

theorem luschny_from_links (b : ℕ → ℕ)
    (heven : ∀ k, ∃ v : ℤ, (b (2*k+2) : ℤ) = 2^(2*k) * v ∧ v % 16 = d k)
    (hodd : ∀ r, emultiplicity 2 (b (2*r+1)) = ((2*r - (Nat.digits 2 (2*r)).sum : ℕ) : ℕ∞)) :
    ∀ n, 1 ≤ n → padicValNat 2 (b n) = n + 1 - a n := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩
    obtain ⟨v, hb, hv⟩ := heven k
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp [d, residues] at hv
      have : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
      generalize k % 16 = j at this hv
      interval_cases j <;> simp at hv
    have h1 := v_val k v hv
    have h2 : padicValNat 2 (b (2*(k+1))) = 2*k + e (k % 16) := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : (b (2*(k+1)) : ℤ) = 2^(2*k) * v := by rw [← hb]; rfl
      have h3 : padicValInt 2 (b (2*(k+1)) : ℤ) = 2*k + e (k % 16) := by
        rw [this, padicValInt.mul (by positivity) hv0, h1]
        simp [padicValInt, padicValNat.prime_pow]
      rw [padicValInt.of_nat] at h3; rw [padicValNat_def']; exact h3
    rw [h2]
    have hk : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have key : ∀ j, j < 16 → k % 16 = j → 2*k + e j = 2*(k+1) + 1 - a (2*(k+1)) := by
      intro j hj hkj
      have hn : (2*(k+1)) % 2 = 0 := by omega
      interval_cases j <;>
      · have hm : (2*(k+1)) % 16 = (2*(k%8)+2) % 16 := by omega
        simp only [a, e, hn]
        have : k % 8 = k % 16 % 8 := by omega
        rw [hkj] at this
        rw [hm, this]
        simp
        omega
    exact key _ hk rfl
  · have h := hodd m
    have hne : b (2*m+1) ≠ 0 := by
      intro h0; rw [h0, emultiplicity_zero] at h; exact ENat.top_ne_coe _ h
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h5 : padicValNat 2 (b (2*m+1)) = 2*m - (Nat.digits 2 (2*m)).sum := by
      rw [padicValNat_def', multiplicity, h]; exact ENat.toNat_coe _
    rw [h5]
    unfold a
    have : (2*m+1) % 2 = 1 := by omega
    simp only [this, if_true]
    rw [digit_succ]
    omega

end LuschnyFinal

#print axioms LuschnyFinal.luschny_from_links

namespace LuschnyFinal

theorem initial_values (T : ℕ → ℕ → ℕ) (h00 : T 0 0 = 1)
    (h0 : ∀ n, 0 < n → T n 0 = 0) (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2) * T (n-1) (n-k)) :
    T 2 2 = 1 ∧ T 4 4 = 8 ∧ T 6 6 = 640 ∧ T 8 8 = 264640 := by
  have t_1_1 : T 1 1 = 1 := by rw [h1 1 (by norm_num)]; norm_num [h00]
  have t_2_1 : T 2 1 = 1 := by rw [h1 2 (by norm_num)]; norm_num [t_1_1]
  have t_1_0 : T 1 0 = 0 := h0 1 (by norm_num)
  have t_2_2 : T 2 2 = 1 := by rw [hT 2 2 (by norm_num) (by norm_num)]; norm_num [t_2_1, t_1_0]
  have t_3_1 : T 3 1 = 1 := by rw [h1 3 (by norm_num)]; norm_num [t_2_2]
  have t_3_2 : T 3 2 = 2 := by rw [hT 3 2 (by norm_num) (by norm_num)]; norm_num [t_3_1, t_2_1]
  have t_2_0 : T 2 0 = 0 := h0 2 (by norm_num)
  have t_3_3 : T 3 3 = 2 := by rw [hT 3 3 (by norm_num) (by norm_num)]; norm_num [t_3_2, t_2_0]
  have t_4_1 : T 4 1 = 2 := by rw [h1 4 (by norm_num)]; norm_num [t_3_3]
  have t_4_2 : T 4 2 = 6 := by rw [hT 4 2 (by norm_num) (by norm_num)]; norm_num [t_4_1, t_3_2]
  have t_4_3 : T 4 3 = 8 := by rw [hT 4 3 (by norm_num) (by norm_num)]; norm_num [t_4_2, t_3_1]
  have t_3_0 : T 3 0 = 0 := h0 3 (by norm_num)
  have t_4_4 : T 4 4 = 8 := by rw [hT 4 4 (by norm_num) (by norm_num)]; norm_num [t_4_3, t_3_0]
  have t_5_1 : T 5 1 = 8 := by rw [h1 5 (by norm_num)]; norm_num [t_4_4]
  have t_5_2 : T 5 2 = 32 := by rw [hT 5 2 (by norm_num) (by norm_num)]; norm_num [t_5_1, t_4_3]
  have t_5_3 : T 5 3 = 50 := by rw [hT 5 3 (by norm_num) (by norm_num)]; norm_num [t_5_2, t_4_2]
  have t_5_4 : T 5 4 = 56 := by rw [hT 5 4 (by norm_num) (by norm_num)]; norm_num [t_5_3, t_4_1]
  have t_4_0 : T 4 0 = 0 := h0 4 (by norm_num)
  have t_5_5 : T 5 5 = 56 := by rw [hT 5 5 (by norm_num) (by norm_num)]; norm_num [t_5_4, t_4_0]
  have t_6_1 : T 6 1 = 56 := by rw [h1 6 (by norm_num)]; norm_num [t_5_5]
  have t_6_2 : T 6 2 = 280 := by rw [hT 6 2 (by norm_num) (by norm_num)]; norm_num [t_6_1, t_5_4]
  have t_6_3 : T 6 3 = 480 := by rw [hT 6 3 (by norm_num) (by norm_num)]; norm_num [t_6_2, t_5_3]
  have t_6_4 : T 6 4 = 608 := by rw [hT 6 4 (by norm_num) (by norm_num)]; norm_num [t_6_3, t_5_2]
  have t_6_5 : T 6 5 = 640 := by rw [hT 6 5 (by norm_num) (by norm_num)]; norm_num [t_6_4, t_5_1]
  have t_5_0 : T 5 0 = 0 := h0 5 (by norm_num)
  have t_6_6 : T 6 6 = 640 := by rw [hT 6 6 (by norm_num) (by norm_num)]; norm_num [t_6_5, t_5_0]
  have t_7_1 : T 7 1 = 640 := by rw [h1 7 (by norm_num)]; norm_num [t_6_6]
  have t_7_2 : T 7 2 = 3840 := by rw [hT 7 2 (by norm_num) (by norm_num)]; norm_num [t_7_1, t_6_5]
  have t_7_3 : T 7 3 = 6880 := by rw [hT 7 3 (by norm_num) (by norm_num)]; norm_num [t_7_2, t_6_4]
  have t_7_4 : T 7 4 = 9280 := by rw [hT 7 4 (by norm_num) (by norm_num)]; norm_num [t_7_3, t_6_3]
  have t_7_5 : T 7 5 = 10680 := by rw [hT 7 5 (by norm_num) (by norm_num)]; norm_num [t_7_4, t_6_2]
  have t_7_6 : T 7 6 = 10960 := by rw [hT 7 6 (by norm_num) (by norm_num)]; norm_num [t_7_5, t_6_1]
  have t_6_0 : T 6 0 = 0 := h0 6 (by norm_num)
  have t_7_7 : T 7 7 = 10960 := by rw [hT 7 7 (by norm_num) (by norm_num)]; norm_num [t_7_6, t_6_0]
  have t_8_1 : T 8 1 = 10960 := by rw [h1 8 (by norm_num)]; norm_num [t_7_7]
  have t_8_2 : T 8 2 = 76720 := by rw [hT 8 2 (by norm_num) (by norm_num)]; norm_num [t_8_1, t_7_6]
  have t_8_3 : T 8 3 = 140800 := by rw [hT 8 3 (by norm_num) (by norm_num)]; norm_num [t_8_2, t_7_5]
  have t_8_4 : T 8 4 = 196480 := by rw [hT 8 4 (by norm_num) (by norm_num)]; norm_num [t_8_3, t_7_4]
  have t_8_5 : T 8 5 = 237760 := by rw [hT 8 5 (by norm_num) (by norm_num)]; norm_num [t_8_4, t_7_3]
  have t_8_6 : T 8 6 = 260800 := by rw [hT 8 6 (by norm_num) (by norm_num)]; norm_num [t_8_5, t_7_2]
  have t_8_7 : T 8 7 = 264640 := by rw [hT 8 7 (by norm_num) (by norm_num)]; norm_num [t_8_6, t_7_1]
  have t_7_0 : T 7 0 = 0 := h0 7 (by norm_num)
  have t_8_8 : T 8 8 = 264640 := by rw [hT 8 8 (by norm_num) (by norm_num)]; norm_num [t_8_7, t_7_0]
  exact ⟨t_2_2, t_4_4, t_6_6, t_8_8⟩

end LuschnyFinal
#print axioms LuschnyFinal.initial_values
