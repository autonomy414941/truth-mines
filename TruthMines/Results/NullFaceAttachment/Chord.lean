module

public import TruthMines.Results.NullFaceAttachment.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Integrating quadratic cone inequalities -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

section

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set ℝ}
  {f : ℝ → F × G} {y : F × G} {t : ℝ}

lemma first (h : HasDerivWithinAt f y s t) :
    HasDerivWithinAt (fun x => (f x).1) y.1 s t :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivWithinAt t h

lemma second (h : HasDerivWithinAt f y s t) :
    HasDerivWithinAt (fun x => (f x).2) y.2 s t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivWithinAt t h

lemma fstD (h : HasDerivAt f y t) : HasDerivAt (fun x => (f x).1) y.1 t :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivAt t h

lemma sndD (h : HasDerivAt f y t) : HasDerivAt (fun x => (f x).2) y.2 t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivAt t h

end

lemma strict_on {f f' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Icc a b, 0 < f' t) : StrictMonoOn f (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) (fun t ht =>
    (h t ht).continuousAt.continuousWithinAt)
  intro x hx
  rw [(h x (interior_subset hx)).deriv]
  exact hp _ (interior_subset hx)

/-- A chord inequality for any norm on the transverse variables. This form
at the endpoints avoids choosing an inverse parameter or an orthogonal basis. -/
lemma chord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {A B A' B' : ℝ → ℝ} {X X' : ℝ → F}
    (hab : a ≤ b) (ha : A a < A b)
    (hA : ∀ t ∈ Icc a b, HasDerivWithinAt A (A' t) (Icc a b) t)
    (hB : ∀ t ∈ Icc a b, HasDerivWithinAt B (B' t) (Icc a b) t)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (X' t) (Icc a b) t)
    (h : ∀ t ∈ Ico a b, 0 < A' t ∧ ‖X' t‖ ^ 2 ≤ A' t * B' t) :
    ‖X b - X a‖ ^ 2 ≤ (A b - A a) * (B b - B a) := by
  let k := ‖X b - X a‖ / (A b - A a)
  have hk : 0 ≤ k := div_nonneg (norm_nonneg _) (sub_pos.mpr ha).le
  let f := fun t => (2*k) • (X t - X a)
  let g := fun t => k^2 * (A t - A a) + (B t - B a)
  have hf (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt f ((2*k) • X' t) (Icc a b) t :=
    ((hX t ht).sub_const _).const_smul _
  have hg (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt g (k^2 * A' t + B' t) (Icc a b) t :=
    (((hA t ht).sub_const _).const_mul _).add ((hB t ht).sub_const _)
  have bound (t : ℝ) (ht : t ∈ Ico a b) : ‖(2*k) • X' t‖ ≤ k^2 * A' t + B' t := by
    obtain ⟨hp,hb⟩ := h t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*k)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [hb,sq_nonneg (k * A' t - ‖X' t‖)]
  have hfinal := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := f) (f' := fun t => (2*k) • X' t) (B := g) (B' := fun t => k^2 * A' t + B' t)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by simp [f,g])
    (fun t ht => (hg t ht).continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) bound (right_mem_Icc.mpr hab)
  unfold f g at hfinal
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*k)] at hfinal
  have he : k * (A b - A a) = ‖X b - X a‖ := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  rw [← he] at hfinal ⊢
  linarith only [mul_le_mul_of_nonneg_right hfinal (sub_pos.mpr ha).le]

end TruthMines.Results.NullFaceAttachment
