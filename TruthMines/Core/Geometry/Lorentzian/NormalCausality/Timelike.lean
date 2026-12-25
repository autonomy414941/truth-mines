module

public import TruthMines.Core.Geometry.Lorentzian.NormalCausality.Radial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Timelike curves preserve the genuine future cone in a normal domain

Gauss's lemma turns the derivative of the base squared radial norm into
twice the pairing of the radial vector with the actual curve tangent.
It is strictly negative at every future timelike point. A least exit
time would have a strictly negative squared norm and could not have lost
the future orientation. At the base itself, the derivative of the curve
gives its initial strict cone entrance.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Cone
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : LorentzianMetric I M}

/-- The open strict future timelike cone selected by the native time orientation. -/
def TimeOrientation.FutureTimelikeAt (T : TimeOrientation G) (p : M) (v : TangentSpace I p) : Prop :=
  G.form p v v < 0 ∧ G.form p (T.field p) v < 0

theorem TimeOrientation.isOpen_futureTimelikeAt (T : TimeOrientation G) (p : M) :
    IsOpen {v : E | T.FutureTimelikeAt p v} := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := G.form p
  let l : E →L[ℝ] ℝ := G.form p (T.field p)
  exact (isOpen_lt (B.continuous.clm_apply continuous_id) continuous_const).inter
    (isOpen_lt l.continuous continuous_const)

theorem TimeOrientation.isClosed_futureCausalAt (T : TimeOrientation G) (p : M) :
    IsClosed {v : E | G.FutureCausalAt (T.field p) v} := by
  exact T.isClosed_future_cone.preimage
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p)

theorem TimeOrientation.FutureTimelikeAt.causal {T : TimeOrientation G} {p : M}
    {v : TangentSpace I p} (h : T.FutureTimelikeAt p v) :
    G.FutureCausalAt (T.field p) v := ⟨h.1.le,h.2.le⟩

theorem TimeOrientation.FutureTimelikeAt.ne_zero {T : TimeOrientation G} {p : M}
    {v : TangentSpace I p} (h : T.FutureTimelikeAt p v) : v ≠ 0 := by
  intro hz
  have hs := h.1
  simp [hz] at hs

theorem TimeOrientation.FutureTimelikeAt.smul_pos {T : TimeOrientation G} {p : M}
    {v : TangentSpace I p} (h : T.FutureTimelikeAt p v) {a : ℝ} (ha : 0 < a) :
    T.FutureTimelikeAt p (a • v) := by
  have hs := h.1
  have ho := h.2
  constructor
  · simpa only [map_smul,smul_apply,smul_eq_mul] using
      mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg ha hs)
  · simpa only [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg ha ho

end Cone

namespace GeodesicExponential.NormalChartAt
open CausalRelations
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}
variable (N : NormalChartAt (E := E) (M := M) G p) (T : TimeOrientation G)

/-- Gauss's pairing is the derivative of the true radial squared norm. -/
theorem square_derivative {x : ℝ → E} {t : ℝ} {v : E}
    (h : HasDerivAt x v t) (hx : x t ∈ N.exp.source) :
    HasDerivAt (fun s => G.form p (x s) (x s))
      (2*G.form (N.exp (x t))
        (mfderiv I₀ I₀ (N.exp : E → M) (x t) (x t))
        (mfderiv I₀ I₀ (N.exp : E → M) (x t) v)) t := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := G.form p
  have gd := ((hasDerivAt_const t B).clm_apply h).clm_apply h
  have ga := N.gauss (x t) hx 1 v
  simp only [one_smul] at ga
  convert gd using 1
  simp only [zero_apply,zero_add,two_mul]
  rw [ga]
  change G.form p (x t) v + G.form p (x t) v = G.form p v (x t) + G.form p (x t) v
  rw [G.symmetric p v (x t)]

/-- A timelike coordinate curve in the real normal chart has a strictly
decreasing squared radial norm as long as its radius is future timelike. -/
theorem square_derivative_neg {x : ℝ → E} {t : ℝ}
    (sm : ContDiffAt ℝ ∞ x t) (hx : x t ∈ N.exp.source)
    (hr : T.FutureTimelikeAt p (x t))
    (hv : T.FutureTimelikeAt (N.exp (x t))
      (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t))) :
    deriv (fun s => G.form p (x s) (x s)) t < 0 := by
  have h := N.square_derivative (sm.differentiableAt (by simp)).hasDerivAt hx
  rw [h.deriv]
  have rad := N.radial_future T hx hr.causal (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [show (1:ℝ) • x t = x t from one_smul ℝ _] at rad
  have neg := G.pair_neg_of_future (T.timelike (N.exp (x t))) hv.1 hv.2 rad
    (N.derivative_ne_zero hx hr.ne_zero)
  rw [G.symmetric] at neg
  linarith

/-- A genuine timelike curve staying in a normal chart, whose initial
coordinate is in the open radial future cone, never exits that cone. -/
theorem timelike_preserves_strict {a b : ℝ} (ab : a ≤ b) (x : ℝ → E)
    (sm : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ N.exp.source)
    (future : ∀ t ∈ Icc a b, T.FutureTimelikeAt (N.exp (x t))
      (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t)))
    (start : T.FutureTimelikeAt p (x a)) : T.FutureTimelikeAt p (x b) := by
  let F : Set E := {v | T.FutureTimelikeAt p v}
  let bad : Set ℝ := Icc a b ∩ x ⁻¹' Fᶜ
  have xc : ContinuousOn x (Icc a b) := fun t ht => (sm t ht).continuousAt.continuousWithinAt
  have closed : IsClosed bad :=
    isClosed_Icc.inter_preimage_val_iff.mp
      ((T.isOpen_futureTimelikeAt p).isClosed_compl.preimage
        (continuousOn_iff_continuous_domRestrict.mp xc))
  by_contra last
  obtain ⟨c,hc⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isLeast
    (show bad.Nonempty from ⟨b,⟨⟨ab,le_rfl⟩,last⟩⟩)
  have ac : a < c := lt_of_le_of_ne hc.1.1.1 (fun eq => hc.1.2 (eq ▸ start))
  have good (t : ℝ) (ht : t ∈ Ico a c) : T.FutureTimelikeAt p (x t) := by
    by_contra h
    exact ht.2.not_ge (hc.2 ⟨⟨ht.1,ht.2.le.trans hc.1.1.2⟩,h⟩)
  let q : ℝ → ℝ := fun t => G.form p (x t) (x t)
  let o : ℝ → ℝ := fun t => G.form p (T.field p) (x t)
  have sub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.1.1.2
  let B : E →L[ℝ] E →L[ℝ] ℝ := G.form p
  let l : E →L[ℝ] ℝ := G.form p (T.field p)
  have qc : ContinuousOn q (Icc a c) :=
    ((B.continuous.comp_continuousOn xc).clm_apply xc).mono sub
  have oc : ContinuousOn o (Icc a c) :=
    l.continuous.comp_continuousOn (xc.mono sub)
  have anti : StrictAntiOn q (Icc a c) := strictAntiOn_of_deriv_neg (convex_Icc a c) qc
    (fun t ht => by
      rw [interior_Icc] at ht
      have hi := sub ⟨ht.1.le,ht.2.le⟩
      exact N.square_derivative_neg T (sm t hi) (inside t hi) (good t ⟨ht.1.le,ht.2⟩) (future t hi))
  have negc : q c < 0 := (anti ⟨le_rfl,ac.le⟩ ⟨ac.le,le_rfl⟩ ac).trans start.1
  have negt (t : ℝ) (ht : t ∈ Icc a c) : q t < 0 := by
    rcases ht.2.eq_or_lt with eq | lt
    · simpa [eq] using negc
    · exact (good t ⟨ht.1,lt⟩).1
  have orientc : o c < 0 := by
    by_contra! h
    obtain ⟨t,ht,zero⟩ := intermediate_value_Icc ac.le oc
      (show (0:ℝ) ∈ Icc (o a) (o c) from ⟨start.2.le,h⟩)
    have nz : x t ≠ 0 := by
      intro eq
      have n := negt t ht
      simp [q,eq] at n
    exact (ObserverFrame.positive_perpendicular G (T.timelike p) nz zero).not_ge (negt t ht).le
  exact hc.1.2 ⟨negc,orientc⟩

/-- A timelike curve starting at the base enters the strict radial cone
immediately and lies in that cone at every later parameter. -/
theorem timelike_from_origin {a b : ℝ} (ab : a < b) (x : ℝ → E)
    (sm : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ N.exp.source)
    (future : ∀ t ∈ Icc a b, T.FutureTimelikeAt (N.exp (x t))
      (mfderiv I₀ I₀ (N.exp : E → M) (x t) (deriv x t)))
    (start : x a = 0) : T.FutureTimelikeAt p (x b) := by
  have h0 := future a ⟨le_rfl,ab.le⟩
  rw [start,N.exp_zero,N.derivative_zero] at h0
  change T.FutureTimelikeAt p (deriv x a) at h0
  have dd := (sm a ⟨le_rfl,ab.le⟩).differentiableAt (by simp)
  have lim := dd.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
  have lim' : Tendsto (fun t => (t-a)⁻¹ • x t) (𝓝[>] a) (𝓝 (deriv x a)) := by
    simpa only [slope_fun_def,start,vsub_eq_sub,sub_zero] using lim
  have eve := lim'.eventually ((T.isOpen_futureTimelikeAt p).mem_nhds h0)
  have near : Ioo a b ∈ 𝓝[>] a := mem_nhdsWithin.2
    ⟨Iio b,isOpen_Iio,ab,fun t ht => ⟨ht.2,ht.1⟩⟩
  have near' : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := near
  obtain ⟨t,ht,htc⟩ := (near'.and eve).exists
  have strict := (show T.FutureTimelikeAt p ((t-a)⁻¹ • x t) from htc).smul_pos (sub_pos.mpr ht.1)
  rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr ht.1.ne'),one_smul] at strict
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1.le
  exact N.timelike_preserves_strict T ht.2.le x (fun s hs => sm s (sub hs))
    (fun s hs => inside s (sub hs)) (fun s hs => future s (sub hs)) strict

end GeodesicExponential.NormalChartAt
end TruthMines.Core.Geometry.Lorentzian
