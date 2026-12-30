module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Auxiliary scalar inequalities from ThinCells.md and AnisotropicFlux.md.
They handle the signed short-step spectrum and the two directed
parity contributions in a slab. Existence of the lattice kernels
and the frame derivative estimates are separate paper results.
-/

namespace BufferedOccupation

/-- After rotating into a common frame, the two cross vectors have
    norms and inner product specified by a, b, t. -/
public theorem phase_pair (s a b t : ℝ) :
    2*s*((1+s^2)*t - s*(a+b)) =
      s*((1-s)^2*(a+b) - (1+s^2)*(a+b-2*t)) := by
  ring

/-- Control of the squared phase error x. The bound on the losses
    (1-s)^2 is provided by the normal frame comparison. -/
public theorem phase_cost {s u x e c : ℝ}
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hu : u ≤ 2) (hx : 0 ≤ x)
    (he : (1-s)^2 ≤ e)
    (hc : 2*c = s*((1-s)^2*u - (1+s^2)*x)) :
    x ≤ 4*(e-c) := by
  have hnon : 0 ≤ s := by linarith only [hs]
  have ha := mul_le_mul_of_nonneg_left hu (mul_nonneg hnon (sq_nonneg (1-s)))
  have hb := mul_le_mul_of_nonneg_right hs' (sq_nonneg (1-s))
  have hd := mul_le_mul_of_nonneg_right hs hx
  have hf := mul_nonneg (mul_nonneg hnon (sq_nonneg s)) hx
  linarith only [hc, ha, hb, hd, hf, he]

/-- Even powers have a tangent at one applicable to every real eigenvalue. -/
public theorem even_step (h : ℕ) (x : ℝ) :
    1 - x^(2*h) ≤ (2*h : ℝ) * (1-x) := by
  have hg : 1 - (x^2)^h ≤ (h : ℝ)*(1-x^2) := by
    induction h with
    | zero => simp
    | succ k ih =>
      have hh := mul_le_mul_of_nonneg_left ih (sq_nonneg x)
      rw [pow_succ, Nat.cast_succ]
      linarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1-x^2))]
  rw [pow_mul]
  linarith only [hg, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg (1-x))]

/-- No sign hypothesis on the eigenvalue ratios, only on their weights. -/
public theorem even_moments {ι : Type*} (s : Finset ι) (h : ℕ)
    (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) - (∑ i ∈ s, w i * (x i)^(2*h)) ≤
      (2*h : ℝ)*((∑ i ∈ s, w i) - (∑ i ∈ s, w i * x i)) := by
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_left (even_step h (x i)) (hw i hi)]

/-- Restrict to one orientation of an odd-even spectral pair. The arrays
    are the square roots of its weights at times L/2-2d and L/2.
    The sum of pair products is its contribution at L/2-d. -/
public theorem directed {ι : Type*} (s : Finset ι) (u v : ι → ℝ) {q : ℝ}
    (hu : (∑ i ∈ s, (u i)^2) ≤ 1)
    (hv : (∑ i ∈ s, (v i)^2)^2 ≤ q) :
    (∑ i ∈ s, u i * v i)^4 ≤ q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have a : 0 ≤ ∑ i ∈ s, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h' := h.trans (mul_le_mul_of_nonneg_right hu a)
  rw [one_mul] at h'
  have p := pow_le_pow_left₀ (sq_nonneg _) h' 2
  linarith only [p,hv]

/-- Add the two orientations, without equating their correlations. -/
public theorem combine {x y q : ℝ} (hx : x^4 ≤ q) (hy : y^4 ≤ q) :
    (x+y)^4 ≤ 16*q := by
  have a : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  have b := pow_le_pow_left₀ (sq_nonneg _) a 2
  linarith only [b,hx,hy,sq_nonneg (x^2-y^2)]

end BufferedOccupation
