module

public import TruthMines.Results.RingChiralObstruction.Frames
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

/-! Glue two segment primitives on the punctured three-space. -/

open MeasureTheory
open scoped Pointwise

private def sector (a : E) : Set E :=
  {x | ∃ f : E →L[ℝ] ℝ, 0 < f a ∧ 0 < f x}

private lemma sector_open (a : E) : IsOpen (sector a) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨f, ha, hx⟩
  exact Filter.mem_of_superset ((isOpen_lt continuous_const f.continuous).mem_nhds hx)
    (fun y hy => ⟨f, ha, hy⟩)

private lemma sector_self {a : E} (ha : a ≠ 0) : a ∈ sector a := by
  obtain ⟨f,u,hu,h⟩ := geometric_hahn_banach_point_closed
    (convex_singleton a) isClosed_singleton (x := (0 : E)) (by simpa using ha.symm)
  rw [map_zero] at hu
  exact ⟨f, hu.trans (h a rfl), hu.trans (h a rfl)⟩

private lemma sector_off {a x : E} (ha : a ≠ 0)
    (hx : x ∉ Submodule.span ℝ {a}) : x ∈ sector a := by
  have dis : (0 : E) ∉ segment ℝ a x := by
    rintro ⟨r,t,_,_,e,h⟩
    by_cases ht : t = 0
    · subst t
      simp at e
      subst r
      simp [ha] at h
    apply hx
    refine Submodule.mem_span_singleton.mpr ⟨t⁻¹ * -r, ?_⟩
    rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left (by rwa [add_comm] : t • x + r • a = 0)]
    exact inv_smul_smul₀ ht x
  have cl : IsClosed (segment ℝ a x) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨f,u,hu,h⟩ := geometric_hahn_banach_point_closed (convex_segment a x) cl dis
  rw [map_zero] at hu
  exact ⟨f, hu.trans (h a (left_mem_segment ..)), hu.trans (h x (right_mem_segment ..))⟩

private lemma sectors {a : E} (ha : a ≠ 0) :
    sector a ∩ sector (-a) = (↑(Submodule.span ℝ {a}) : Set E)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨f,hf,hx⟩,⟨g,hg,hy⟩⟩ he
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp he
    simp only [map_smul, smul_eq_mul, map_neg] at hx hy hg
    rcases le_total t 0 with ht|ht
    · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ht hf.le)) hx
    · exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht (by linarith : g a ≤ 0))) hy
  · intro hx
    exact ⟨sector_off ha hx, sector_off (neg_ne_zero.mpr ha)
      (by
        intro hn
        obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hn
        exact hx (Submodule.mem_span_singleton.mpr ⟨-t, by simpa using ht⟩))⟩

private lemma cover {a x : E} (ha : a ≠ 0) (hx : x ∈ U) : x ∈ sector a ∨ x ∈ sector (-a) := by
  by_cases h : x ∈ Submodule.span ℝ {a}
  · obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨f,hf,_⟩ := sector_self ha
    rcases lt_trichotomy r 0 with hr|hr|hr
    · right
      exact ⟨-f, by simpa, by simpa [smul_eq_mul] using mul_neg_of_neg_of_pos hr hf⟩
    · subst r
      simp [U] at hx
    · exact .inl ⟨f,hf,by simpa [smul_eq_mul] using mul_pos hr hf⟩
  exact .inl (sector_off ha h)

theorem punctured_primitive (w : E → E →L[ℝ] ℝ) (dw : DifferentiableOn ℝ w U)
    (symm : ∀ x ∈ U, ∀ u v, fderiv ℝ w x u v = fderiv ℝ w x v u) :
    ∃ f, ∀ x ∈ U, HasFDerivAt f (w x) x := by
  let p (a x : E) := curveIntegral w (Path.segment a x)
  have hp (a : E) (x : E) (hx : x ∈ sector a) : HasFDerivAt (p a) (w x) x := by
    obtain ⟨f,ha,hx⟩ := hx
    let s := {x | 0 < f x}
    have sub : s ⊆ U := by
      intro y hy h
      change y = 0 at h
      subst y
      simp [s] at hy
    have cv : Convex ℝ s := convex_halfSpace_gt f.isLinear 0
    exact (cv.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (dω := fderiv ℝ w)
      (fun y hy => ((dw.differentiableAt (Uopen.mem_nhds (sub hy))).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy u _ v _ => symm y (sub hy) u v) ha hx).hasFDerivAt
        ((isOpen_lt continuous_const f.continuous).mem_nhds hx)
  let a : E := 1
  have ha : a ≠ 0 := one_ne_zero
  have conn : IsPreconnected (sector a ∩ sector (-a)) := by
    rw [sectors ha]
    apply (isConnected_compl_of_one_lt_codim (Module.one_lt_rank_of_one_lt_finrank ?_)).isPreconnected
    have k := (Submodule.span ℝ {a}).finrank_quotient_add_finrank
    rw [finrank_span_singleton ha, Module.finrank_fin_fun] at k
    omega
  obtain ⟨c,hc⟩ := ((sector_open a).inter (sector_open (-a))).exists_eq_add_of_fderiv_eq
    conn (f := p a) (g := p (-a))
    (fun x hx => (hp a x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx => (hp (-a) x hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx => (hp a x hx.1).fderiv.trans (hp (-a) x hx.2).fderiv.symm)
  classical
  refine ⟨fun x => if x ∈ sector a then p a x else p (-a) x + c, ?_⟩
  intro x hx
  rcases cover ha hx with h|h
  · apply (hp a x h).congr_of_eventuallyEq
    filter_upwards [(sector_open a).mem_nhds h] with y hy using ite_eq_left hy
  · apply ((hp (-a) x h).add_const c).congr_of_eventuallyEq
    filter_upwards [(sector_open (-a)).mem_nhds h] with y hy
    split_ifs with he
    · exact hc ⟨he,hy⟩
    · rfl

end TruthMines.Results.RingChiralObstruction
