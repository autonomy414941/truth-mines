module

public import TruthMines.Results.ReverseMagic.SwapIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrated leakage and factorial error for a projected unitary path

The skew generator drops out of the squared norm derivative. In particular
the error due to leakage is integrated without an exponential multiplier
even when the generator norm is extensive.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Exchange

open Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stability (u u' : ℝ → E) (du : ∀ t, HasDerivAt u (u' t) t)
    (hu : u 0 = 0) (T : ℝ) (hT : 0 ≤ T)
    (b b' : ℝ → ℝ) (db : ∀ t, HasDerivAt b (b' t) t) (hb : b 0 = 0)
    (A : ℝ → EndR E) (ha : ∀ t ∈ Icc 0 T, ∀ x, inner ℝ x (A t x) = 0)
    (he : ∀ t ∈ Icc 0 T, ‖u' t - A t (u t)‖ ≤ b' t) :
    ‖u T‖ ≤ b T := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let r := fun t => Real.sqrt (‖u t‖^2 + δ^2)
  have rp (t : ℝ) : 0 < ‖u t‖^2 + δ^2 := by positivity
  have rn (t : ℝ) : ‖u t‖ ≤ r t := by
    have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (a := ‖u t‖^2) (sq_nonneg δ))
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have dr (t : ℝ) :
      HasDerivAt r (2 * inner ℝ (u t) (u' t) / (2 * r t)) t :=
    (((du t).norm_sq).add_const (δ^2)).sqrt (rp t).ne'
  have dc (t : ℝ) : HasDerivAt (fun x => b x + δ) (b' t) t :=
    (db t).add_const δ
  apply (rn T).trans
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := r) (f' := fun t => 2 * inner ℝ (u t) (u' t) / (2 * r t))
    (fun x _ => (dr x).continuousAt.continuousWithinAt)
    (fun x _ => (dr x).hasDerivWithinAt) ?_
    (fun x _ => (dc x).continuousAt.continuousWithinAt)
    (fun x _ => (dc x).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hT)
  · simp [r,hu,hb,Real.sqrt_sq hδ.le]
  · intro t ht
    have e : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have h0 : 0 < r t := Real.sqrt_pos.2 (rp t)
    apply (div_le_iff₀ (by positivity : 0 < 2 * r t)).mpr
    have h := (le_abs_self _).trans
      (abs_real_inner_le_norm (u t) (u' t - A t (u t)))
    rw [inner_sub_right, ha t e, sub_zero] at h
    have h' := h.trans (mul_le_mul (rn t) (he t e) (norm_nonneg _) h0.le)
    linarith only [h']

variable [CompleteSpace E]

theorem approximate (A : ℝ → EndR E) (hA : Continuous A) (g T δ : ℝ)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hb : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ g)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, inner ℝ x (A t x) = 0)
    (S : ℕ → Submodule ℝ (EndR E)) (hc : ∀ i, IsClosed (S i : Set (EndR E)))
    (hm : Monotone S) (hs : ∀ i t B, B ∈ S i → A t * B ∈ S (i+1))
    (Y Y' : ℝ → EndR E) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (hv : Y 0 ∈ S 0) (he : ∀ t ∈ Icc 0 T, ‖Y' t - A t * Y t‖ ≤ δ) (m : ℕ) :
    ∃ Z ∈ S m, ‖Y T - Z‖ ≤ δ * T + term (m+1) g T * ‖Y 0‖ := by
  obtain ⟨z,z',hz0,hzm,hzd,hze⟩ := picard A hA g T hg hb S hc hm hs (Y 0) hv m
  refine ⟨z T,hzm T,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound
  · have := term_nonneg (m+1) hg hT
    positivity
  intro x
  let u := fun t => (Y t - z t) x
  let u' := fun t => (Y' t - z' t) x
  let b := fun t => (δ * t + term (m+1) g t * ‖Y 0‖) * ‖x‖
  let b' := fun t => (δ + g * term m g t * ‖Y 0‖) * ‖x‖
  have du (t : ℝ) : HasDerivAt u (u' t) t := by
    simpa [u,u'] using ((dY t).sub (hzd t)).clm_apply (hasDerivAt_const t x)
  have db (t : ℝ) : HasDerivAt b (b' t) t := by
    simpa [b,b'] using (((hasDerivAt_id' t).const_mul δ).add
      ((term_deriv m g t).mul_const ‖Y 0‖)).mul_const ‖x‖
  refine stability u u' du (by simp [u,hz0]) T hT b b' db (by simp [b]) A ha ?_
  intro t ht
  have eq : u' t - A t (u t) =
      ((Y' t - A t * Y t) - (z' t - A t * z t)) x := by
    change Y' t x - z' t x - A t (Y t x - z t x) =
      Y' t x - A t (Y t x) - (z' t x - A t (z t x))
    rw [map_sub]
    abel
  rw [eq]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add (he t ht) (hze t ht))) (norm_nonneg _)

end TruthMines.Results.ReverseMagic.Exchange
