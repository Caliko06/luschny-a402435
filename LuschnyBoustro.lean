import Mathlib

noncomputable section
namespace LuschnyBridge
open Finset Complex

-- Exponential generating coefficients: Pascal translation of a boundary sequence.
theorem translation (w : ℕ → ℕ → ℂ) (c : ℂ)
    (hs : ∀ i j, w (i+1) j = w i (j+1) + c * w i j) (n j : ℕ) :
    w n j = ∑ t ∈ range (n+1), (n.choose t : ℂ) * (c^t * w 0 (j+(n-t))) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [hs, ih (j+1), ih j, Finset.mul_sum]
    have H := Finset.sum_choose_succ_mul (R := ℂ) (fun t s => c^t * w 0 (j+s)) n
    apply Eq.trans _ H.symm
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro t ht
      have h : t ≤ n := by simpa using ht
      rw [show j+1+(n-t) = j+(n+1-t) by omega]
    · apply sum_congr rfl
      intro t ht
      simp only [pow_succ]
      ring

def cell (T : ℕ → ℕ → ℕ) (i j : ℕ) : ℂ :=
  (T (i+j+2) (i+1) : ℂ) / (Nat.factorial (i+j) : ℂ)

-- The only hypothesis is the update in the triangular region.
theorem cell_step (T : ℕ → ℕ → ℕ)
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k))
    (i j : ℕ) : cell T (i+1) j = cell T i (j+1) + cell T j i := by
  have H := hT (i+j+3) (i+2) (by omega) (by omega)
  unfold cell
  simp only [show i+1+j = (i+j)+1 by omega, show i+(j+1) = (i+j)+1 by omega,
    show j+i = i+j by omega, Nat.factorial_succ]
  rw [show i+j+1+2 = i+j+3 by omega, H]
  simp only [show i+2-1 = i+1 by omega, show i+j+3-2=i+j+1 by omega,
    show i+j+3-1=i+j+2 by omega, show i+j+3-(i+2)=j+1 by omega,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hn : ((i : ℂ) + j + 1) ≠ 0 := by exact_mod_cast (show i+j+1 ≠ 0 by omega)
  have hf : (Nat.factorial (i+j) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i+j)
  field_simp

def wave (T : ℕ → ℕ → ℕ) (i j : ℕ) : ℂ := cell T i j + I * cell T j i

-- Imaginary parts give cos * C = (1+sin) * U; real parts give C = cos * U + sin * C.
theorem triangle_transform (T : ℕ → ℕ → ℕ)
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k))
    (n : ℕ) : wave T n 0 = ∑ t ∈ range (n+1),
      (n.choose t : ℂ) * ((-I)^t * wave T 0 (n-t)) := by
  simpa using translation (wave T) (-I) (by
    intro i j
    unfold wave
    rw [cell_step T hT i j, cell_step T hT j i]
    linear_combination (norm := ring) (cell T j i) * Complex.I_sq
  ) n 0

def diag (T : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := T n n
def U (T : ℕ → ℕ → ℕ) (n : ℕ) : ℂ := (diag T (n+1) : ℂ) / n.factorial
def C (T : ℕ → ℕ → ℕ) (n : ℕ) : ℂ := (diag T (n+2) : ℂ) / n.factorial

theorem diagonal_ode_coefficients (T : ℕ → ℕ → ℕ)
    (h0 : ∀ n, 0 < n → T n 0 = 0)
    (h1 : ∀ n, 0 < n → T n 1 = T (n-1) (n-1))
    (hT : ∀ n k, 2 ≤ k → k ≤ n → T n k = T n (k-1) + (n-2)*T (n-1) (n-k))
    (n : ℕ) : C T n + I * U T n = ∑ t ∈ range (n+1),
      (n.choose t : ℂ) * ((-I)^t * (U T (n-t) + I * C T (n-t))) := by
  have anchor (k : ℕ) : cell T 0 k = U T k := by
    simp [cell, U, diag, h1 (k+2) (by omega)]
  have last (k : ℕ) : cell T k 0 = C T k := by
    have H := hT (k+2) (k+2) (by omega) (by omega)
    simp [h0 (k+1) (by omega)] at H
    simp [cell, C, diag, H]
  simpa only [wave, last, anchor] using triangle_transform T hT n

#print axioms diagonal_ode_coefficients
end LuschnyBridge
