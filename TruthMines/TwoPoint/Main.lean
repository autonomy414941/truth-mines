module

public import TruthMines.TwoPoint.Incidence
public import TruthMines.TwoPoint.Paste
public import TruthMines.TwoPoint.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # The part omitted by a σ-finite subset projects nontrivially in almost every direction -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.TwoPoint

open Projection

variable {S E : Set Plane}

theorem IsTwoPoint.twice_of_null (hs : IsTwoPoint S) (C : Curve) (m : ℝ)
    (hm : volume (level m '' (S \ C.trace)) = 0) :
    ∀ᵐ b : ℝ, Twice C.E (fun t => C.y t - m * C.x t) b := by
  have hh : ∀ᵐ b, b ∉ level m '' (S \ C.trace) := by
    rwa [ae_iff, show {b | ¬ b ∉ level m '' (S \ C.trace)} = level m '' (S \ C.trace) by
      ext; exact not_not]
  filter_upwards [hh] with b hb
  have he (p : Plane) (hp : p ∈ S) (h : level m p = b) : p ∈ C.trace :=
    by_contra fun h' => hb ⟨p,⟨hp,h'⟩,h⟩
  have ht : Twice S (level m) b := by
    rw [show level m = proj (-m) 1 by ext; simp [level, proj, sub_eq_neg_add]]
    exact hs.2 _ _ (.inr one_ne_zero) _
  obtain ⟨p,hp,q,hq,hne,h₁,h₂⟩ := ht
  obtain ⟨t,ht,rfl⟩ := he p hp h₁
  obtain ⟨u,hu,rfl⟩ := he q hq h₂
  exact ⟨t,ht,u,hu,fun h => hne (congr_arg C.point h),h₁,h₂⟩

theorem coverage_bound (hs : IsTwoPoint S) (he : MeasurableSet E) (hes : E ⊆ S)
    [SigmaFinite (Projection.length.restrict E)] :
    volume.restrict (Icc (-1:ℝ) 1) {m | volume (level m '' (S \ E)) = 0} <
      ENNReal.ofReal (7/4) := by
  by_contra! hn
  obtain ⟨P,hP⟩ := select_pieces he
  have hsub : E \ ⋃ n, (P n).trace ⊆ E := sdiff_subset
  have hm := he.diff (MeasurableSet.iUnion fun n => (P n).measurable_trace)
  have hh := projection hm (sparse_mono hs.1 (hsub.trans hes)) hP hsub
  have hc : (curve P he).Embedded S := ⟨(curve_embedded P he).1,
    (curve_embedded P he).2.trans hes⟩
  apply Curve.no_double_coverage hs hc
  apply hn.trans
  apply measure_mono_ae
  filter_upwards [hh] with m h₂
  intro h₁
  apply hs.twice_of_null
  have hu : S \ (curve P he).trace ⊆ (S \ E) ∪ (E \ ⋃ n, (P n).trace) := by
    intro p hp
    by_cases h : p ∈ E
    · exact .inr ⟨h,fun h' => hp.2 (curve_covers P he ⟨h,h'⟩)⟩
    · exact .inl ⟨hp.1,h⟩
  refine measure_mono_null (image_mono hu) ?_
  rw [image_union]
  exact measure_union_null h₁ h₂

/-- For any two-point set, regardless of measurability, and any fixed
σ-finite Borel part, for almost every slope the omitted points project to
a set of **positive outer length**. Equivalently, the slopes for which
the Borel part supplies both points at almost every intercept form a null set. -/
theorem no_sigmaFinite_core (hs : IsTwoPoint S) (he : MeasurableSet E) (hes : E ⊆ S)
    [SigmaFinite (Projection.length.restrict E)] :
    ∀ᵐ m : ℝ, 0 < volume (level m '' (S \ E)) := by
  rw [ae_iff]
  simp only [not_lt, nonpos_iff_eq_zero]
  by_contra hn
  obtain ⟨a,b,hb,h⟩ := normalize_thick hn
  have hm := he.image_of_measurable_injOn (normalize a b).continuous.measurable
    (normalize_bij a hb).1.injOn
  have := normalize_sigma (E:=E) a hb
  apply (coverage_bound (hs.normalize_image a hb) hm (image_mono hes)).not_ge
  exact h.trans (measure_mono fun t ht => normalized_coverage a b t ht)

/-- Any Borel set meeting each line in exactly two points has non-σ-finite
one-dimensional Hausdorff measure. The product metric uses the maximum norm,
bi-Lipschitz equivalent to the Euclidean norm. This consequence also appears
in Mira's paper on Borel two-point sets, Corollary 1.2. -/
theorem no_sigmaFinite_twoPoint (hs : IsTwoPoint S) (hm : MeasurableSet S) :
    ¬ SigmaFinite ((μH[1] : Measure Plane).restrict S) := by
  intro h
  have hh := no_sigmaFinite_core hs hm (Subset.refl _)
  obtain ⟨m,hpos⟩ := hh.exists
  simp at hpos

end TruthMines.TwoPoint
