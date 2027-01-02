module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineReparam
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineEnergy
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Exponential
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussLemma
public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Variation
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Restriction
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# First and Second Variation of Time-Minimizing Null Geodesics in 5D Vacuum

This module develops the intrinsic first- and second-variation calculus for a
proper-time maximizing causal curve with zero proper time (a null geodesic
free of chronological shortcuts) between two smooth endpoint curves in a
strongly causal Lorentzian manifold with compact causal diamonds:

1. `exists_maximizing_null_geodesic_unit`: Avez--Seifert realization of a
   causal pair `(p, q)` with `p ≠ q` and `¬ T.Chronological p q` by a single
   future-directed affine null geodesic `η` on `[0, 1] ⊂ (a, b)`.
2. `null_geodesic_first_variation_start` / `null_geodesic_first_variation_finish`:
   orthogonality of `η'(0)` and `η'(1)` to smooth endpoint curves admitting no
   chronological shortcuts.
3. `null_geodesic_vacuum_second_variation`: 5D second variation along a
   `3`-frame orthogonal to `η`, producing a genuinely chronological varied curve
   whenever `Ric(η', η') ≥ 0` and the trace of endpoint normal accelerations is
   strictly negative.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Set Filter Bundle Metric MeasureTheory
open scoped Topology Manifold ContDiff BigOperators

open TruthMines.Core.Geometry.Lorentzian

noncomputable section

section GeneralDimension

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I₁" => 𝓘(ℝ, E × E)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "TM" => TangentBundle 𝓘(ℝ, E) M
attribute [local instance] GeodesicFlow.tangentProductCharts
  GeodesicFlow.tangentProductManifold GeodesicFlow.tangentProductT2

/-! ## Section 1: Compactness Tube Helper & Antiderivative on Open Intervals -/

private theorem hasDerivAt_fst_line (u₀ v₀ : ℝ) :
    HasDerivAt (fun u : ℝ => (u, v₀)) (1, 0) u₀ :=
  (hasDerivAt_id' u₀).prodMk (hasDerivAt_const u₀ v₀)

private theorem hasDerivAt_snd_line (u₀ v₀ : ℝ) :
    HasDerivAt (fun v : ℝ => (u₀, v)) (0, 1) v₀ :=
  (hasDerivAt_const v₀ u₀).prodMk (hasDerivAt_id' v₀)

private theorem exists_pos_forall_Icc_of_isOpen {W : Set (ℝ × ℝ)} (oW : IsOpen W)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, (u, (0 : ℝ)) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioo (-δ) δ, (u, v) ∈ W := by
  have hball : ∀ u : Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      Ioo (u.1 - r) (u.1 + r) ×ˢ Ioo (-r) r ⊆ W := by
    intro u
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp oW (u.1, 0) (hW u.1 u.2)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  choose r hr_pos hr_sub using hball
  have hcov : (univ : Set (Icc (0 : ℝ) 1)) ⊆
      ⋃ u : Icc (0 : ℝ) 1, Subtype.val ⁻¹' Ioo (u.1 - r u) (u.1 + r u) := by
    intro u _
    exact mem_iUnion.mpr ⟨u, by linarith [hr_pos u], by linarith [hr_pos u]⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun u : Icc (0 : ℝ) 1 => Subtype.val ⁻¹' Ioo (u.1 - r u) (u.1 + r u))
    (fun u => isOpen_Ioo.preimage continuous_subtype_val) hcov
  have h0_mem : (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ (univ : Set (Icc (0 : ℝ) 1)) := mem_univ _
  obtain ⟨u₀, hu₀F, _⟩ := mem_iUnion₂.mp (hFcov h0_mem)
  have hFne : F.Nonempty := ⟨u₀, hu₀F⟩
  let δ : ℝ := (F.image r).min' (hFne.image r)
  have hδ_pos : 0 < δ := by
    obtain ⟨u, huF, hu_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (F.image r) (hFne.image r))
    dsimp [δ]
    rw [← hu_eq]
    exact hr_pos u
  refine ⟨δ, hδ_pos, fun u hu v hv => ?_⟩
  obtain ⟨u₁, hu₁F, hu₁_in⟩ := mem_iUnion₂.mp (hFcov (mem_univ (⟨u, hu⟩ : Icc (0 : ℝ) 1)))
  have hδ_le : δ ≤ r u₁ := Finset.min'_le (F.image r) (r u₁) (Finset.mem_image_of_mem r hu₁F)
  exact hr_sub u₁ ⟨hu₁_in, by linarith [hv.1], by linarith [hv.2]⟩

/-- Smooth antiderivative `u ↦ ∫ t in 0..u, q t` on an open interval `Ioo a b` containing `0`. -/
private theorem contDiffOn_intervalIntegral_zero {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q (Ioo a b)) :
    ContDiffOn ℝ ∞ (fun u => ∫ t in (0 : ℝ)..u, q t) (Ioo a b) ∧
      ∀ u ∈ Ioo a b, HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, q t) (q u) u := by
  let Q : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, q t
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  have hderiv : ∀ u ∈ Ioo a b, HasDerivAt Q (q u) u := by
    intro u hu
    have hsub : uIcc (0 : ℝ) u ⊆ Ioo a b :=
      ordConnected_Ioo.uIcc_subset h0 hu
    have hint : IntervalIntegrable q volume 0 u :=
      (hq.continuousOn.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter q (𝓝 u) volume :=
      ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo hq.continuousOn u hu
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hq.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hQ_cont : ContinuousOn Q (Ioo a b) := fun u hu =>
    (hderiv u hu).continuousAt.continuousWithinAt
  have hQ_diff : DifferentiableOn ℝ Q (Ioo a b) := fun u hu =>
    (hderiv u hu).differentiableAt.differentiableWithinAt
  have hQ_der_eq : EqOn (deriv Q) q (Ioo a b) := fun u hu => (hderiv u hu).deriv
  have hQ_nat : ∀ n : ℕ, ContDiffOn ℝ n Q (Ioo a b) := by
    intro n
    induction n with
    | zero => simpa using hQ_cont
    | succ k _ =>
      have hk_cast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := rfl
      rw [hk_cast]
      exact (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (k : WithTop ℕ∞)) isOpen_Ioo).mpr
        ⟨hQ_diff, fun h => by simp at h, (hq.of_le (by simp)).congr (fun u hu => hQ_der_eq hu)⟩
  exact ⟨contDiffOn_infty.mpr hQ_nat, hderiv⟩

/-! ## Section 2: Maximizing Affine Null Geodesic on `[0, 1]` -/

theorem exists_maximizing_null_geodesic_unit
    {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (strong : T.StronglyCausal)
    {p q : M} (compact : IsCompact (T.causalDiamond p q))
    (causal : T.Causal p q) (neq : p ≠ q) (no_chr : ¬ T.Chronological p q) :
    ∃ (a b : ℝ) (η : ℝ → M),
      a < 0 ∧ 1 < b ∧
      GeodesicExponential.IsGeodesicOn D η (Ioo a b) ∧
      η 0 = p ∧ η 1 = q ∧
      (∀ u ∈ Ioo a b,
        G.form (η u) (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u) = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        G.form (η u) (T.field (η u)) (curveVelocity (I := I₀) η u) < 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, curveVelocity (I := I₀) η u ≠ 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, T.Causal p (η u) ∧ T.Causal (η u) q) := by
  obtain ⟨P, hP_aff, hP_max⟩ :=
    GeodesicExponential.global_chain_maximum strong hreg hmet htor causal compact
  rcases GeodesicExponential.maximal_affine_chain_single hreg hmet htor P hP_aff hP_max with
    h | ⟨c₀, hc₀, hgeo₀, _⟩
  · exact (neq h.1).elim
  let slope := c₀.finish - c₀.start
  have hslope : 0 < slope := sub_pos.mpr c₀.ordered
  let c : SmoothCurvePiece I₀ p q := c₀.affineReparam slope c₀.start hslope
  have hc_start : c.start = 0 := by
    change (c₀.start - c₀.start) / slope = 0
    simp
  have hc_finish : c.finish = 1 := by
    change (c₀.finish - c₀.start) / slope = 1
    exact div_self hslope.ne'
  have hc_causal : c.IsFutureCausal T := c₀.affineReparam_causal hc₀ slope c₀.start hslope
  have hc_geo : c.IsAffineGeodesic D := c₀.affineReparam_geodesic hgeo₀ slope c₀.start hslope
  obtain ⟨a, b, ha', hb', geo⟩ := hc_geo
  have ha : a < 0 := by rwa [hc_start] at ha'
  have hb : 1 < b := by rwa [hc_finish] at hb'
  have h0_mem_Icc : c.start ∈ Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
  have hnorm0 : G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
      (curveVelocity (I := I₀) c.curve c.start) = 0 := by
    have hle : G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
        (curveVelocity (I := I₀) c.curve c.start) ≤ 0 := (hc_causal c.start h0_mem_Icc).1.1
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hspeed : 0 < c.properTimeSpeed G c.start := by
        unfold SmoothCurvePiece.properTimeSpeed
        exact Real.sqrt_pos.mpr (neg_pos.mpr hlt)
      have hpt : 0 < c.properTime G := by
        rw [c.affine_length hmet ⟨a, b, ha', hb', geo⟩]
        exact mul_pos (sub_pos.mpr c.ordered) hspeed
      have htl : c.IsFutureTimelike T :=
        c.timelike_of_affine_positive_length hmet ⟨a, b, ha', hb', geo⟩ hc_causal hpt
      exact no_chr (TimeOrientation.TimelikePiece.chronological ⟨c, htl⟩)
    · exact heq
  have hnorm_all : ∀ u ∈ Ioo a b,
      G.form (c.curve u) (curveVelocity (I := I₀) c.curve u)
        (curveVelocity (I := I₀) c.curve u) = 0 := by
    intro u hu
    have h0J : c.start ∈ Ioo a b := ⟨ha', c.ordered.trans hb'⟩
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (geo.energy_deriv_zero (G := G) hmet isOpen_Ioo hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (geo.energy_deriv_zero (G := G) hmet isOpen_Ioo hs).deriv)
      hu h0J
    exact hconst.trans hnorm0
  refine ⟨a, b, c.curve, ha, hb, geo, ?_, ?_, hnorm_all, ?_, ?_, ?_⟩
  · rw [← hc_start, c.start_eq]
  · rw [← hc_finish, c.finish_eq]
  · intro u hu
    have hu' : u ∈ Icc c.start c.finish := by rwa [hc_start, hc_finish]
    obtain ⟨hf, hnz⟩ := hc_causal u hu'
    exact G.pair_neg_of_future (T.timelike _) (T.timelike _) (T.timelike _) hf hnz
  · intro u hu
    have hu' : u ∈ Icc c.start c.finish := by rwa [hc_start, hc_finish]
    exact (hc_causal u hu').2
  · intro u hu
    have hu' : u ∈ Icc c.start c.finish := by rwa [hc_start, hc_finish]
    constructor
    · rcases eq_or_lt_of_le hu'.1 with heq | hlt
      · rw [← heq, c.start_eq]; exact Relation.ReflTransGen.refl
      · let c₁ := c.restrict le_rfl hu'.2 hlt
        have hc₁ : c₁.IsFutureCausal T := fun s hs =>
          hc_causal s ⟨hs.1, hs.2.trans hu'.2⟩
        have hp : T.CausalPiece (c.curve c.start) (c.curve u) := ⟨c₁, hc₁⟩
        rw [c.start_eq] at hp
        exact Relation.ReflTransGen.single hp
    · rcases eq_or_lt_of_le hu'.2 with heq | hlt
      · rw [heq, c.finish_eq]; exact Relation.ReflTransGen.refl
      · let c₂ := c.restrict hu'.1 le_rfl hlt
        have hc₂ : c₂.IsFutureCausal T := fun s hs =>
          hc_causal s ⟨hu'.1.trans hs.1, hs.2⟩
        have hq : T.CausalPiece (c.curve u) (c.curve c.finish) := ⟨c₂, hc₂⟩
        rw [c.finish_eq] at hq
        exact Relation.ReflTransGen.single hq

/-! ## Section 3: Normal Exponential Chart & 2nd-Order Curve Jet at `v = 0` -/

private theorem normal_exp_chart_at
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (x : M) :
    ∃ (exp : OpenPartialHomeomorph E M) (r : ℝ),
      0 < r ∧ exp.source = ball 0 r ∧ exp 0 = x ∧
      exp.symm ∈ IsManifold.maximalAtlas I₀ ∞ M ∧
      ContMDiffOn I₀ I₀ ∞ (exp : E → M) exp.source ∧
      ContMDiffOn I₀ I₀ ∞ (exp.symm : M → E) exp.target ∧
      mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E ∧
      mfderiv I₀ I₀ (exp.symm : M → E) x = ContinuousLinearMap.id ℝ E ∧
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) exp.symm D x = 0 ∧
      (∀ v ∈ exp.source, TotalSpace.mk' E x v ∈ GeodesicFlow.exponentialDomain D hreg ∧
        GeodesicFlow.exponential D hreg (TotalSpace.mk' E x v) = exp v) := by
  obtain ⟨exp, r, hr, src, exp0, sm, smi, hder, rad⟩ :=
    GeodesicExponential.geodesic_exp_radial_ball D hreg x
  have hc : exp.symm ∈ IsManifold.maximalAtlas I₀ ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp.symm smi sm
  have b0 : (0 : E) ∈ exp.source := src ▸ mem_ball_self hr
  have star : StarConvex ℝ 0 exp.source := by
    rw [src]; exact (convex_ball (0 : E) r).starConvex (mem_ball_self hr)
  obtain ⟨_, origin, _⟩ :=
    GeodesicExponential.intrinsic_gauss_of_radial_chart
      G.toPseudoRiemannianMetric x D hmet htor exp hc b0 star exp0 hder
      (fun v hv => by
        obtain ⟨γ, h, base, vel, end_, eq⟩ := rad v hv
        exact ⟨-2, 2, by norm_num, by norm_num, γ, h, base, vel, end_,
          fun t ht => eq t ⟨by linarith [ht.1], ht.2⟩⟩)
  have hder_symm : mfderiv I₀ I₀ (exp.symm : M → E) x = ContinuousLinearMap.id ℝ E := by
    have hev : (exp.symm : M → E) ∘ (exp : E → M) =ᶠ[𝓝 (0 : E)] id :=
      Filter.mem_of_superset (exp.open_source.mem_nhds b0) fun v hv => exp.left_inv hv
    have hcomp := hev.mfderiv_eq (I := I₀) (I' := I₀)
    have hmd_e : MDifferentiableAt I₀ I₀ (exp : E → M) 0 :=
      (sm.contMDiffAt (exp.open_source.mem_nhds b0)).mdifferentiableAt (by simp)
    have hmd_s : MDifferentiableAt I₀ I₀ (exp.symm : M → E) (exp 0) :=
      (smi.contMDiffAt (exp.open_target.mem_nhds (exp.map_source b0))).mdifferentiableAt (by simp)
    rw [mfderiv_comp 0 hmd_s hmd_e, mfderiv_id] at hcomp
    apply ContinuousLinearMap.ext; intro v
    have hv' := congrArg (fun L => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hder] at hv'
    have hcast : ∀ {a b : E} (hab : a = b) (u : TangentSpace I₀ a),
        ((tangentSpaceCast I₀ a b) u : E) = (u : E) := by
      rintro _ _ rfl u; rfl
    rw [← exp0]
    exact hv'.trans (hcast hev.self_of_nhds.symm v)
  refine ⟨exp, r, hr, src, exp0, hc, sm, smi, hder, hder_symm, origin, ?_⟩
  intro v hv
  obtain ⟨γ, geo, base, vel, endp, _⟩ := rad v hv
  have init : GeodesicFlow.tangentLift (E := E) γ 0 = TotalSpace.mk' E x v :=
    TotalSpace.ext base (heq_of_eq vel)
  have ext := GeodesicFlow.maximalGeodesic_maximal D hreg (TotalSpace.mk' E x v) isOpen_Ioo
    ordConnected_Ioo (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) geo init
  have h1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  exact ⟨ext.1 h1, (ext.2 h1).trans endp⟩

/-- Second-order jet at `v = 0` of a curve `σ v = exp_x (w v)` with `w 0 = 0`:
`σ'(0) = w'(0)` and `(D_v σ')(0) = w''(0)`. -/
private theorem exp_curve_velocity_and_alongRate_zero
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (x : M) {w : ℝ → E} {ε_w : ℝ} (hε_w : 0 < ε_w)
    (hw : ContDiffOn ℝ ∞ w (Ioo (-ε_w) ε_w)) (hw0 : w 0 = 0) :
    let σ : ℝ → M := fun v => GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w v))
    σ 0 = x ∧
      ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ σ 0 ∧
      (curveVelocity (I := I₀) σ 0 : E) = deriv w 0 ∧
      (Jacobi.alongRate D σ (curveVelocity (I := I₀) σ) 0 : E) = deriv (deriv w) 0 := by
  intro σ
  obtain ⟨exp, r, hr, src, exp0, hc, sm, _, _, hder_symm, origin, agree⟩ :=
    normal_exp_chart_at (G := G) D hmet htor hreg x
  have hb0 : (0 : E) ∈ exp.source := src ▸ mem_ball_self hr
  have h0_w : (0 : ℝ) ∈ Ioo (-ε_w) ε_w := ⟨by linarith, by linarith⟩
  have hw_at0 : ContDiffAt ℝ ∞ w 0 := hw.contDiffAt (isOpen_Ioo.mem_nhds h0_w)
  have hσ0 : σ 0 = x := by
    change GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w 0)) = x
    rw [hw0, (agree 0 hb0).2, exp0]
  have hw_src : ∀ᶠ v in 𝓝 (0 : ℝ), w v ∈ exp.source :=
    hw_at0.continuousAt.preimage_mem_nhds (hw0 ▸ exp.open_source.mem_nhds hb0)
  have hσ_ev : σ =ᶠ[𝓝 (0 : ℝ)] fun v => exp (w v) :=
    Filter.mem_of_superset hw_src fun v hv => (agree (w v) hv).2
  have hσ_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ σ 0 := by
    have he_at : ContMDiffAt I₀ I₀ ∞ (exp : E → M) (w 0) :=
      sm.contMDiffAt (hw0 ▸ exp.open_source.mem_nhds hb0)
    exact (he_at.comp 0 hw_at0.contMDiffAt).congr_of_eventuallyEq hσ_ev
  let c : OpenPartialHomeomorph M E := exp.symm
  have hxc : x ∈ c.source := exp0 ▸ exp.map_source hb0
  have hσ0_src : σ 0 ∈ c.source := hσ0 ▸ hxc
  have hvel_ev : GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) =ᶠ[𝓝 (0 : ℝ)]
      deriv w := by
    obtain ⟨U, hU_sub, oU, h0U⟩ := _root_.mem_nhds_iff.mp hw_src
    filter_upwards [(oU.inter isOpen_Ioo).mem_nhds ⟨h0U, h0_w⟩] with v hv
    have hvw_src : w v ∈ exp.source := hU_sub hv.1
    have hw_v : ContDiffAt ℝ ∞ w v := hw.contDiffAt (isOpen_Ioo.mem_nhds hv.2)
    have hσ_ev_v : σ =ᶠ[𝓝 v] fun s => exp (w s) :=
      Filter.mem_of_superset (oU.mem_nhds hv.1) fun s hs => (agree (w s) (hU_sub hs)).2
    have hσ_sm_v : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ σ v :=
      ((sm.contMDiffAt (exp.open_source.mem_nhds hvw_src)).comp v hw_v.contMDiffAt).congr_of_eventuallyEq hσ_ev_v
    have hσv_src : σ v ∈ c.source := by
      change GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w v)) ∈ exp.target
      rw [(agree (w v) hvw_src).2]
      exact exp.map_source hvw_src
    have hd1 : HasDerivAt (fun s => c (σ s)) (GeodesicExponential.chartVelocity c σ v) v :=
      chart_curve_hasDerivAt
        (contMDiffAt_of_mem_maximalAtlas hc hσv_src) hσ_sm_v
    have hev_v : (fun s => c (σ s)) =ᶠ[𝓝 v] w :=
      Filter.mem_of_superset (oU.mem_nhds hv.1) fun s hs => by
        change exp.symm (GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w s))) = w s
        rw [(agree (w s) (hU_sub hs)).2]
        exact exp.left_inv (hU_sub hs)
    have hd2 : HasDerivAt (fun s => c (σ s)) (deriv w v) v :=
      (hw_v.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq hev_v
    exact hd1.unique hd2
  have hvel0 : (curveVelocity (I := I₀) σ 0 : E) = deriv w 0 := by
    have h1 : GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) 0 = deriv w 0 :=
      hvel_ev.self_of_nhds
    change mfderiv I₀ I₀ (c : M → E) (σ 0) (curveVelocity (I := I₀) σ 0) = deriv w 0 at h1
    have haux : ∀ {y : M} (hy : y = x) (u : TangentSpace I₀ y),
        mfderiv I₀ I₀ (c : M → E) y u = (u : E) := by
      intro y hy u
      subst hy
      change mfderiv I₀ I₀ (exp.symm : M → E) y u = (u : E)
      rw [hder_symm]; rfl
    exact (haux hσ0 (curveVelocity (I := I₀) σ 0)).symm.trans h1
  have hV_sm : Jacobi.SmoothAt σ (curveVelocity (I := I₀) σ) 0 := by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h := GeodesicFlow.tangentLift_smoothAt hσ_sm
    rw [modelWithCornersSelf_prod] at h
    exact h
  have hrate := Jacobi.alongRate_chart D c hc hσ0_src hσ_sm hV_sm
  rw [hvel_ev.deriv_eq] at hrate
  have hΓ0 : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (σ 0)
      (GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) 0)
      (GeodesicExponential.chartVelocity c σ 0) = 0 := by
    rw [hσ0, origin]; simp
  rw [hΓ0, add_zero] at hrate
  have hacc0 : (Jacobi.alongRate D σ (curveVelocity (I := I₀) σ) 0 : E) = deriv (deriv w) 0 := by
    change mfderiv I₀ I₀ (c : M → E) (σ 0)
      (Jacobi.alongRate D σ (curveVelocity (I := I₀) σ) 0) = deriv (deriv w) 0 at hrate
    have haux : ∀ {y : M} (hy : y = x) (u : TangentSpace I₀ y),
        mfderiv I₀ I₀ (c : M → E) y u = (u : E) := by
      intro y hy u
      subst hy
      change mfderiv I₀ I₀ (exp.symm : M → E) y u = (u : E)
      rw [hder_symm]; rfl
    exact (haux hσ0 _).symm.trans hrate
  exact ⟨hσ0, hσ_sm, hvel0, hacc0⟩

/-- Inverse normal-chart representation `w v = exp.symm (γ v)` of a smooth curve `γ` with `γ 0 = x`:
`w 0 = 0`, `w'(0) = γ'(0)`, and `w''(0) = (D_v γ')(0)`. -/
private theorem normal_chart_coords_of_curve
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {x : M} {γ : ℝ → M} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ (Ioo (-ε₀) ε₀)) (hγ0 : γ 0 = x) :
    ∃ (ε₁ : ℝ) (w : ℝ → E),
      0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ContDiffOn ℝ ∞ w (Ioo (-ε₁) ε₁) ∧
      w 0 = 0 ∧
      (deriv w 0 : E) = (curveVelocity (I := I₀) γ 0 : E) ∧
      (deriv (deriv w) 0 : E) = (Jacobi.alongRate D γ (curveVelocity (I := I₀) γ) 0 : E) ∧
      (∀ v ∈ Ioo (-ε₁) ε₁,
        TotalSpace.mk' E x (w v) ∈ GeodesicFlow.exponentialDomain D hreg ∧
        GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w v)) = γ v) := by
  obtain ⟨exp, r, hr, src, exp0, hc, _, smi, _, hder_symm, origin, agree⟩ :=
    normal_exp_chart_at (G := G) D hmet htor hreg x
  have hb0 : (0 : E) ∈ exp.source := src ▸ mem_ball_self hr
  have hx_tgt : x ∈ exp.target := exp0 ▸ exp.map_source hb0
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  have hγ_at0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ 0 := hγ.contMDiffAt (isOpen_Ioo.mem_nhds h0_Ioo)
  have hpre : ∀ᶠ v in 𝓝 (0 : ℝ), γ v ∈ exp.target :=
    hγ_at0.continuousAt.preimage_mem_nhds (hγ0 ▸ exp.open_target.mem_nhds hx_tgt)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let ε₁ := min ε₀ (δ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (half_pos hδ)
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  have hmaps_tgt : ∀ v ∈ Ioo (-ε₁) ε₁, γ v ∈ exp.target := by
    intro v hv
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : ε₁ ≤ δ / 2 := min_le_right _ _
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  let w : ℝ → E := fun v => exp.symm (γ v)
  have hw_sm : ContDiffOn ℝ ∞ w (Ioo (-ε₁) ε₁) := by
    intro v hv
    have hv₀ : v ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hm : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ w v :=
      (smi.contMDiffAt (exp.open_target.mem_nhds (hmaps_tgt v hv))).comp v
        (hγ.contMDiffAt (isOpen_Ioo.mem_nhds hv₀))
    exact hm.contDiffAt.contDiffWithinAt
  have hw0 : w 0 = 0 := by
    change exp.symm (γ 0) = 0
    rw [hγ0, ← exp0, exp.left_inv hb0]
  have hagree_γ : ∀ v ∈ Ioo (-ε₁) ε₁,
      TotalSpace.mk' E x (w v) ∈ GeodesicFlow.exponentialDomain D hreg ∧
      GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w v)) = γ v := by
    intro v hv
    have hsrc_v : w v ∈ exp.source := exp.map_target (hmaps_tgt v hv)
    refine ⟨(agree (w v) hsrc_v).1, ?_⟩
    rw [(agree (w v) hsrc_v).2]
    exact exp.right_inv (hmaps_tgt v hv)
  have h0_I₁ : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨by linarith, by linarith⟩
  obtain ⟨_, _, hσ_vel, hσ_acc⟩ :=
    exp_curve_velocity_and_alongRate_zero (G := G) D hmet htor hreg x hε₁_pos hw_sm hw0
  let σ : ℝ → M := fun v => GeodesicFlow.exponential D hreg (TotalSpace.mk' E x (w v))
  have hσ_ev : σ =ᶠ[𝓝 (0 : ℝ)] γ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0_I₁) fun v hv => (hagree_γ v hv).2
  have hvel_eq_at0 : (curveVelocity (I := I₀) σ 0 : E) = (curveVelocity (I := I₀) γ 0 : E) :=
    Jacobi.curveVelocity_congr_germ (E := E) hσ_ev
  have hvel_ev : ∀ᶠ v in 𝓝 (0 : ℝ),
      (curveVelocity (I := I₀) σ v : E) = (curveVelocity (I := I₀) γ v : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_I₁] with v hv
    exact Jacobi.curveVelocity_congr_germ (E := E)
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) fun s hs => (hagree_γ s hs).2)
  have hacc_eq_at0 : (Jacobi.alongRate D σ (curveVelocity (I := I₀) σ) 0 : E) =
      (Jacobi.alongRate D γ (curveVelocity (I := I₀) γ) 0 : E) :=
    Jacobi.alongRate_congr_germ D hσ_ev hvel_ev
  exact ⟨ε₁, w, hε₁_pos, hε₁_le, hw_sm, hw0,
    hσ_vel.symm.trans hvel_eq_at0, hσ_acc.symm.trans hacc_eq_at0, hagree_γ⟩

/-! ## Section 4: First and Second Transverse Derivatives of `g(∂_u α, ∂_u α)` -/

/-- Directional derivative of `y ↦ connectionSymbol bE c D (c.symm y) a b` along `s` via basis
expansion, avoiding 3-level iterated continuous linear map spaces. -/
private def chartConnectionDeriv
    (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (y s a b : E) : E :=
  let bE := Module.finBasis ℝ E
  ∑ i, ∑ j, (bE.repr a i * bE.repr b j) •
    fderiv ℝ (fun z => AtlasChart.connectionSymbol bE c D (c.symm z) (bE i) (bE j)) y s

omit [CompleteSpace E] [T2Space M] in
private theorem connectionSymbol_basis_expand
    (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (y a b : E) :
    let bE := Module.finBasis ℝ E
    AtlasChart.connectionSymbol bE c D (c.symm y) a b =
      ∑ i, ∑ j, (bE.repr a i * bE.repr b j) •
        AtlasChart.connectionSymbol bE c D (c.symm y) (bE i) (bE j) := by
  intro bE
  let Γy := AtlasChart.connectionSymbol bE c D (c.symm y)
  change Γy a b = ∑ i, ∑ j, (bE.repr a i * bE.repr b j) • Γy (bE i) (bE j)
  conv_lhs => rw [← bE.sum_repr a]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← bE.sum_repr b]
  rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_smul]

omit [T2Space M] in
private theorem connectionSymbol_entry_smooth
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun z => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm z)
        (Module.finBasis ℝ E i) (Module.finBasis ℝ E j))
      c.target := by
  have hΓ := AtlasChart.metricSymbol_smooth G.toPseudoRiemannianMetric D hmet htor c hc
  exact (hΓ.clm_apply contDiffOn_const).clm_apply contDiffOn_const

omit [T2Space M] in
private theorem fderiv_connectionSymbol_const
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {y : E} (hy : y ∈ c.target) (s a b : E) :
    fderiv ℝ (fun z => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm z) a b) y s =
      chartConnectionDeriv c D y s a b := by
  let bE := Module.finBasis ℝ E
  let Γ_ij : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → E :=
    fun i j z => AtlasChart.connectionSymbol bE c D (c.symm z) (bE i) (bE j)
  have hfd_inner : ∀ i, HasFDerivAt
      (fun z => ∑ j, (bE.repr a i * bE.repr b j) • Γ_ij i j z)
      (∑ j, (bE.repr a i * bE.repr b j) • fderiv ℝ (Γ_ij i j) y) y := fun i => by
    have h1 := HasFDerivAt.sum (u := Finset.univ) fun j _ => by
      have hd : DifferentiableAt ℝ (Γ_ij i j) y :=
        ((connectionSymbol_entry_smooth (G := G) D hmet htor c hc i j).contDiffAt
          (c.open_target.mem_nhds hy)).differentiableAt (by simp)
      exact hd.hasFDerivAt.const_smul (bE.repr a i * bE.repr b j)
    have hfn : (∑ j : Fin (Module.finrank ℝ E),
        (bE.repr a i * bE.repr b j) • Γ_ij i j) =
        fun z => ∑ j, (bE.repr a i * bE.repr b j) • Γ_ij i j z := by
      ext z; simp
    rwa [hfn] at h1
  have hfd : HasFDerivAt
      (fun z => ∑ i, ∑ j, (bE.repr a i * bE.repr b j) • Γ_ij i j z)
      (∑ i, ∑ j, (bE.repr a i * bE.repr b j) • fderiv ℝ (Γ_ij i j) y) y := by
    have h1 := HasFDerivAt.sum (u := Finset.univ) fun i _ => hfd_inner i
    have hfn : (∑ i : Fin (Module.finrank ℝ E),
        fun z => ∑ j, (bE.repr a i * bE.repr b j) • Γ_ij i j z) =
        fun z => ∑ i, ∑ j, (bE.repr a i * bE.repr b j) • Γ_ij i j z := by
      ext z; simp
    rwa [hfn] at h1
  have hfun : (fun z => AtlasChart.connectionSymbol bE c D (c.symm z) a b) =
      fun z => ∑ i, ∑ j, (bE.repr a i * bE.repr b j) • Γ_ij i j z := by
    funext z; exact connectionSymbol_basis_expand c D z a b
  rw [hfun, hfd.fderiv]
  simp only [sum_apply, smul_apply, chartConnectionDeriv, Γ_ij, bE]

omit [T2Space M] in
private theorem hasDerivAt_connectionSymbol_apply
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {y a b : ℝ → E} {t₀ : ℝ} {y' a' b' : E}
    (hy_tgt : y t₀ ∈ c.target)
    (hy : HasDerivAt y y' t₀) (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    let Γ := fun z => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm z)
    HasDerivAt (fun t => Γ (y t) (a t) (b t))
      (chartConnectionDeriv c D (y t₀) y' (a t₀) (b t₀) +
        Γ (y t₀) a' (b t₀) + Γ (y t₀) (a t₀) b') t₀ := by
  intro Γ
  let bE := Module.finBasis ℝ E
  let Γ_ij : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → E :=
    fun i j z => Γ z (bE i) (bE j)
  have hfun : (fun t => Γ (y t) (a t) (b t)) =
      fun t => ∑ i, ∑ j, (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t) := by
    funext t; exact connectionSymbol_basis_expand c D (y t) (a t) (b t)
  rw [hfun]
  have hsum_inner : ∀ i, HasDerivAt
      (fun t => ∑ j, (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t))
      (∑ j,
        ((bE.repr (a t₀) i * bE.repr (b t₀) j) • fderiv ℝ (Γ_ij i j) (y t₀) y' +
          (bE.repr a' i * bE.repr (b t₀) j + bE.repr (a t₀) i * bE.repr b' j) •
            Γ_ij i j (y t₀))) t₀ := fun i => by
    have h1 := HasDerivAt.sum (u := Finset.univ) fun j _ => by
      have hci : HasDerivAt (fun t => bE.repr (a t) i) (bE.repr a' i) t₀ :=
        (bE.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ ha
      have hcj : HasDerivAt (fun t => bE.repr (b t) j) (bE.repr b' j) t₀ :=
        (bE.coord j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hb
      have hγ : HasDerivAt (fun t => Γ_ij i j (y t)) (fderiv ℝ (Γ_ij i j) (y t₀) y') t₀ :=
        (((connectionSymbol_entry_smooth (G := G) D hmet htor c hc i j).contDiffAt
          (c.open_target.mem_nhds hy_tgt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t₀ hy
      have hterm : HasDerivAt (fun t => (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t))
          ((bE.repr (a t₀) i * bE.repr (b t₀) j) • fderiv ℝ (Γ_ij i j) (y t₀) y' +
            (bE.repr a' i * bE.repr (b t₀) j + bE.repr (a t₀) i * bE.repr b' j) •
              Γ_ij i j (y t₀)) t₀ := (hci.mul hcj).smul hγ
      exact hterm
    have hfn : (∑ j : Fin (Module.finrank ℝ E),
        fun t => (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t)) =
        fun t => ∑ j, (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t) := by
      ext t; simp
    rwa [hfn] at h1
  have hsum : HasDerivAt
      (fun t => ∑ i, ∑ j, (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t))
      (∑ i, ∑ j,
        ((bE.repr (a t₀) i * bE.repr (b t₀) j) • fderiv ℝ (Γ_ij i j) (y t₀) y' +
          (bE.repr a' i * bE.repr (b t₀) j + bE.repr (a t₀) i * bE.repr b' j) •
            Γ_ij i j (y t₀))) t₀ := by
    have h1 := HasDerivAt.sum (u := Finset.univ) fun i _ => hsum_inner i
    have hfn : (∑ i : Fin (Module.finrank ℝ E),
        fun t => ∑ j, (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t)) =
        fun t => ∑ i, ∑ j, (bE.repr (a t) i * bE.repr (b t) j) • Γ_ij i j (y t) := by
      ext t; simp
    rwa [hfn] at h1
  convert hsum using 1
  calc chartConnectionDeriv c D (y t₀) y' (a t₀) (b t₀) +
        Γ (y t₀) a' (b t₀) + Γ (y t₀) (a t₀) b'
      = (∑ i, ∑ j, (bE.repr (a t₀) i * bE.repr (b t₀) j) • fderiv ℝ (Γ_ij i j) (y t₀) y') +
        (∑ i, ∑ j, (bE.repr a' i * bE.repr (b t₀) j) • Γ_ij i j (y t₀)) +
        (∑ i, ∑ j, (bE.repr (a t₀) i * bE.repr b' j) • Γ_ij i j (y t₀)) := by
          dsimp [chartConnectionDeriv, Γ_ij, Γ, bE]
          rw [← connectionSymbol_basis_expand c D (y t₀) a' (b t₀),
            ← connectionSymbol_basis_expand c D (y t₀) (a t₀) b']
    _ = ∑ i, ∑ j,
        ((bE.repr (a t₀) i * bE.repr (b t₀) j) • fderiv ℝ (Γ_ij i j) (y t₀) y' +
          (bE.repr a' i * bE.repr (b t₀) j + bE.repr (a t₀) i * bE.repr b' j) •
            Γ_ij i j (y t₀)) := by
          simp only [add_smul, Finset.sum_add_distrib, add_assoc]

omit [T2Space M] in
private theorem contDiffAt_connectionSymbol_apply
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {y a b : W → E} {w₀ : W} (hy_tgt : y w₀ ∈ c.target)
    (hy : ContDiffAt ℝ ∞ y w₀) (ha : ContDiffAt ℝ ∞ a w₀) (hb : ContDiffAt ℝ ∞ b w₀) :
    ContDiffAt ℝ ∞
      (fun w => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm (y w)) (a w) (b w))
      w₀ := by
  let bE := Module.finBasis ℝ E
  have hfun : (fun w => AtlasChart.connectionSymbol bE c D (c.symm (y w)) (a w) (b w)) =
      fun w => ∑ i, ∑ j, (bE.repr (a w) i * bE.repr (b w) j) •
        AtlasChart.connectionSymbol bE c D (c.symm (y w)) (bE i) (bE j) := by
    funext w; exact connectionSymbol_basis_expand c D (y w) (a w) (b w)
  rw [hfun]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hci : ContDiffAt ℝ ∞ (fun w => bE.repr (a w) i) w₀ :=
    (bE.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp w₀ ha
  have hcj : ContDiffAt ℝ ∞ (fun w => bE.repr (b w) j) w₀ :=
    (bE.coord j).toContinuousLinearMap.contDiff.contDiffAt.comp w₀ hb
  have hγ : ContDiffAt ℝ ∞
      (fun w => AtlasChart.connectionSymbol bE c D (c.symm (y w)) (bE i) (bE j)) w₀ :=
    ((connectionSymbol_entry_smooth (G := G) D hmet htor c hc i j).contDiffAt
      (c.open_target.mem_nhds hy_tgt)).comp w₀ hy
  exact (hci.mul hcj).smul hγ

omit [T2Space M] in
private theorem contDiffAt_chartConnectionDeriv
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {y s a b : W → E} {w₀ : W} (hy_tgt : y w₀ ∈ c.target)
    (hy : ContDiffAt ℝ ∞ y w₀) (hs : ContDiffAt ℝ ∞ s w₀)
    (ha : ContDiffAt ℝ ∞ a w₀) (hb : ContDiffAt ℝ ∞ b w₀) :
    ContDiffAt ℝ ∞ (fun w => chartConnectionDeriv c D (y w) (s w) (a w) (b w)) w₀ := by
  let bE := Module.finBasis ℝ E
  dsimp only [chartConnectionDeriv]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hci : ContDiffAt ℝ ∞ (fun w => bE.repr (a w) i) w₀ :=
    (bE.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp w₀ ha
  have hcj : ContDiffAt ℝ ∞ (fun w => bE.repr (b w) j) w₀ :=
    (bE.coord j).toContinuousLinearMap.contDiff.contDiffAt.comp w₀ hb
  have hγ' : ContDiffAt ℝ ∞
      (fun w => fderiv ℝ
        (fun z => AtlasChart.connectionSymbol bE c D (c.symm z) (bE i) (bE j)) (y w) (s w)) w₀ :=
    ((((connectionSymbol_entry_smooth (G := G) D hmet htor c hc i j).contDiffAt
      (c.open_target.mem_nhds hy_tgt)).fderiv_right (m := ∞) (by simp)).comp w₀ hy).clm_apply hs
  exact (hci.mul hcj).smul hγ'

omit [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
private theorem hasDerivAt_bilinear_apply
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {y u w : ℝ → E} {t₀ : ℝ} {y' u' w' : E}
    (hB : DifferentiableAt ℝ B (y t₀))
    (hy : HasDerivAt y y' t₀) (hu : HasDerivAt u u' t₀) (hw : HasDerivAt w w' t₀) :
    HasDerivAt (fun t => B (y t) (u t) (w t))
      (fderiv ℝ B (y t₀) y' (u t₀) (w t₀) + B (y t₀) u' (w t₀) + B (y t₀) (u t₀) w') t₀ := by
  have h1 : HasDerivAt (fun t => B (y t)) (fderiv ℝ B (y t₀) y') t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := y) (l := B) t₀ hB.hasFDerivAt hy
  have h2 : HasDerivAt (fun t => B (y t) (u t))
      (fderiv ℝ B (y t₀) y' (u t₀) + B (y t₀) u') t₀ := h1.clm_apply hu
  have h3 := h2.clm_apply hw
  convert h3 using 1

omit [T2Space M] in
private theorem surface_metric_local
    {G : LorentzianMetric I₀ M}
    {α : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (oU : IsOpen U)
    (hα : ContMDiffOn I₂ I₀ ∞ α U)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) :
    let c := chartAt E (α z₀)
    let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
    let x : ℝ × ℝ → E := fun z => c (α z)
    let F : ℝ × ℝ → ℝ := fun z =>
      G.form (α z) (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
        (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
    ContDiffAt ℝ ∞ x z₀ ∧
      F =ᶠ[𝓝 z₀] fun z => B (x z) (fderiv ℝ x z (1, 0)) (fderiv ℝ x z (1, 0)) := by
  intro c B x F
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (α z₀)
  have hsrc₀ : α z₀ ∈ c.source := mem_chart_source E (α z₀)
  let W₁ : Set (ℝ × ℝ) := {z ∈ U | α z ∈ c.source}
  have oW₁ : IsOpen W₁ := hα.continuousOn.isOpen_inter_preimage oU c.open_source
  have hz₀W₁ : z₀ ∈ W₁ := ⟨hz₀, hsrc₀⟩
  have hx_W₁ : ∀ z ∈ W₁, ContDiffAt ℝ ∞ x z := fun z hz =>
    ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
      (hα.contMDiffAt (oU.mem_nhds hz.1))).contDiffAt
  refine ⟨hx_W₁ z₀ hz₀W₁, ?_⟩
  filter_upwards [oW₁.mem_nhds hz₀W₁] with z hz
  have hzU : z ∈ U := hz.1
  have hz_src : α z ∈ c.source := hz.2
  have hα_r : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ (fun r => α (r, z.2)) z.1 :=
    (hα.contMDiffAt (oU.mem_nhds hzU)).comp z.1
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hd1 : HasDerivAt (fun r => x (r, z.2))
      (GeodesicExponential.chartVelocity c (fun r => α (r, z.2)) z.1) z.1 :=
    chart_curve_hasDerivAt
      (contMDiffAt_of_mem_maximalAtlas hc hz_src) hα_r
  have hd2 : HasDerivAt (fun r => x (r, z.2)) (fderiv ℝ x z (1, 0)) z.1 := by
    have hf : HasFDerivAt x (fderiv ℝ x (z.1, z.2)) (z.1, z.2) :=
      ((hx_W₁ z hz).differentiableAt (by simp)).hasFDerivAt
    exact hf.comp_hasDerivAt z.1 (hasDerivAt_fst_line z.1 z.2)
  have hvel : GeodesicExponential.chartVelocity c (fun r => α (r, z.2)) z.1 =
      fderiv ℝ x z (1, 0) := hd1.unique hd2
  have hpair := Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hz_src
    (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
    (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
  change F z = B (x z) (fderiv ℝ x z (1, 0)) (fderiv ℝ x z (1, 0))
  dsimp only [F]
  rw [← hpair]
  change B (x z) (GeodesicExponential.chartVelocity c (fun r => α (r, z.2)) z.1)
    (GeodesicExponential.chartVelocity c (fun r => α (r, z.2)) z.1) = _
  rw [hvel]

omit [T2Space M] in
private theorem surface_metric_smooth
    {G : LorentzianMetric I₀ M}
    {α : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (oU : IsOpen U)
    (hα : ContMDiffOn I₂ I₀ ∞ α U) :
    ContDiffOn ℝ ∞
      (fun z => G.form (α z) (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
        (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)) U := by
  intro z₀ hz₀
  let c := chartAt E (α z₀)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (α z₀)
  have hsrc₀ : α z₀ ∈ c.source := mem_chart_source E (α z₀)
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
  let x : ℝ × ℝ → E := fun z => c (α z)
  obtain ⟨hx_sm, hF_ev⟩ := surface_metric_local (G := G) oU hα hz₀
  have hB_sm : ContDiffAt ℝ ∞ B (x z₀) :=
    (AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source hsrc₀))
  have hxu_sm : ContDiffAt ℝ ∞ (fun z => fderiv ℝ x z (1, 0)) z₀ :=
    (hx_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hloc_sm : ContDiffAt ℝ ∞
      (fun z => B (x z) (fderiv ℝ x z (1, 0)) (fderiv ℝ x z (1, 0))) z₀ :=
    (((hB_sm.comp z₀ hx_sm).clm_apply hxu_sm).clm_apply hxu_sm)
  exact (hloc_sm.congr_of_eventuallyEq hF_ev).contDiffWithinAt

omit [T2Space M] in
private theorem surface_accel_chart_ev
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    {α : ℝ × ℝ → M} {a₁ b₁ ε : ℝ} (hε : 0 < ε)
    (hα : ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε) ε))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo a₁ b₁) :
    let η : ℝ → M := Jacobi.centerCurve α
    let A : (u : ℝ) → TangentSpace I₀ (η u) := fun u =>
      Jacobi.alongRate D (fun v => α (u, v)) (curveVelocity (I := I₀) (fun v => α (u, v))) 0
    let c := chartAt E (α (u₀, 0))
    let x : ℝ × ℝ → E := fun z => c (α z)
    let Xv : ℝ × ℝ → E := fun z => fderiv ℝ x z (0, 1)
    let Γ : E → E →L[ℝ] E →L[ℝ] E :=
      fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
    GeodesicExponential.chartField c η A =ᶠ[𝓝 u₀]
      fun u => fderiv ℝ Xv (u, 0) (0, 1) + Γ (x (u, 0)) (Xv (u, 0)) (Xv (u, 0)) := by
  intro η A c x Xv Γ
  let U := Ioo a₁ b₁ ×ˢ Ioo (-ε) ε
  have oU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have h0_ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (α (u₀, 0))
  let W₁ : Set (ℝ × ℝ) := {z ∈ U | α z ∈ c.source}
  have oW₁ : IsOpen W₁ := hα.continuousOn.isOpen_inter_preimage oU c.open_source
  have h0W₁ : (u₀, (0 : ℝ)) ∈ W₁ := ⟨⟨hu₀, h0_ε⟩, mem_chart_source E (α (u₀, 0))⟩
  have hx_W₁ : ∀ z ∈ W₁, ContDiffAt ℝ ∞ x z := fun z hz =>
    ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
      (hα.contMDiffAt (oU.mem_nhds hz.1))).contDiffAt
  have hline : Continuous (fun u : ℝ => (u, (0 : ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [(oW₁.preimage hline).mem_nhds h0W₁] with u hu
  let σ : ℝ → M := fun v => α (u, v)
  have hu_src : σ 0 ∈ c.source := hu.2
  have hσ_at0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ σ 0 :=
    (hα.contMDiffAt (oU.mem_nhds hu.1)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hσ'_sm : Jacobi.SmoothAt σ (curveVelocity (I := I₀) σ) 0 := by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h := GeodesicFlow.tangentLift_smoothAt hσ_at0
    rw [modelWithCornersSelf_prod] at h
    exact h
  have hrate := Jacobi.alongRate_chart D c hc hu_src hσ_at0 hσ'_sm
  have hvel_ev : GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) =ᶠ[𝓝 (0 : ℝ)]
      fun v => Xv (u, v) := by
    have hv_open : IsOpen ((fun v : ℝ => (u, v)) ⁻¹' W₁) :=
      oW₁.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hv_open.mem_nhds hu] with v hv
    have huv_U : (u, v) ∈ U := hv.1
    have huv_src : σ v ∈ c.source := hv.2
    have hσ_v : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ σ v :=
      (hα.contMDiffAt (oU.mem_nhds huv_U)).comp v
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hd1 : HasDerivAt (fun s => x (u, s)) (GeodesicExponential.chartVelocity c σ v) v :=
      chart_curve_hasDerivAt
        (contMDiffAt_of_mem_maximalAtlas hc huv_src) hσ_v
    have hd2 : HasDerivAt (fun s => x (u, s)) (Xv (u, v)) v := by
      have hf : HasFDerivAt x (fderiv ℝ x (u, v)) (u, v) :=
        ((hx_W₁ (u, v) hv).differentiableAt (by simp)).hasFDerivAt
      exact hf.comp_hasDerivAt v (hasDerivAt_snd_line u v)
    exact hd1.unique hd2
  have hXv_at : ContDiffAt ℝ ∞ Xv (u, 0) :=
    ((hx_W₁ (u, 0) hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hd_Xv : HasDerivAt (fun v => Xv (u, v)) (fderiv ℝ Xv (u, 0) (0, 1)) 0 :=
    (hXv_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_snd_line u 0)
  change GeodesicExponential.chartField c σ
    (Jacobi.alongRate D σ (curveVelocity (I := I₀) σ)) 0 = _
  rw [hrate, hvel_ev.deriv_eq, hd_Xv.deriv]
  have hvel0 : GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) 0 = Xv (u, 0) :=
    hvel_ev.self_of_nhds
  change fderiv ℝ Xv (u, 0) (0, 1) +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (σ 0)
      (GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) 0)
      (GeodesicExponential.chartField c σ (curveVelocity (I := I₀) σ) 0) = _
  rw [hvel0]
  dsimp only [Γ, x, σ]
  rw [c.left_inv hu_src]

omit [T2Space M] in
private theorem surface_accel_smooth
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {α : ℝ × ℝ → M} {a₁ b₁ ε : ℝ} (hε : 0 < ε)
    (hα : ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε) ε)) :
    Jacobi.SmoothOn (Jacobi.centerCurve α)
      (fun u => Jacobi.alongRate D (fun v => α (u, v))
        (curveVelocity (I := I₀) (fun v => α (u, v))) 0)
      (Ioo a₁ b₁) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo (-ε) ε
  have oU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have h0_ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hη_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ (Jacobi.centerCurve α) (Ioo a₁ b₁) := fun u hu =>
    ((hα.contMDiffAt (oU.mem_nhds ⟨hu, h0_ε⟩)).comp u
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).contMDiffWithinAt
  intro u₀ hu₀
  apply ContMDiffAt.contMDiffWithinAt
  let c := chartAt E (α (u₀, 0))
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (α (u₀, 0))
  have hsrc₀ : α (u₀, 0) ∈ c.source := mem_chart_source E (α (u₀, 0))
  obtain ⟨hx_sm, _⟩ := surface_metric_local (G := G) oU hα (z₀ := (u₀, 0)) ⟨hu₀, h0_ε⟩
  let x : ℝ × ℝ → E := fun z => c (α z)
  let Xv : ℝ × ℝ → E := fun z => fderiv ℝ x z (0, 1)
  have hXv_sm : ContDiffAt ℝ ∞ Xv (u₀, 0) :=
    (hx_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdXv_sm : ContDiffAt ℝ ∞ (fun z => fderiv ℝ Xv z (0, 1)) (u₀, 0) :=
    (hXv_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hline : ContDiffAt ℝ ∞ (fun u : ℝ => (u, (0 : ℝ))) u₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have hx_line : ContDiffAt ℝ ∞ (fun u : ℝ => x (u, 0)) u₀ :=
    ContDiffAt.comp (g := x) (f := fun u : ℝ => (u, (0 : ℝ))) u₀ hx_sm hline
  have hXv_line : ContDiffAt ℝ ∞ (fun u : ℝ => Xv (u, 0)) u₀ :=
    ContDiffAt.comp (g := Xv) (f := fun u : ℝ => (u, (0 : ℝ))) u₀ hXv_sm hline
  have hdXv_line : ContDiffAt ℝ ∞ (fun u : ℝ => fderiv ℝ Xv (u, 0) (0, 1)) u₀ :=
    ContDiffAt.comp (g := fun z => fderiv ℝ Xv z (0, 1)) (f := fun u : ℝ => (u, (0 : ℝ)))
      u₀ hdXv_sm hline
  have hy0_tgt_u : (fun u : ℝ => x (u, 0)) u₀ ∈ c.target := c.map_source hsrc₀
  have hΓ_term : ContDiffAt ℝ ∞
      (fun u => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D
        (c.symm (x (u, 0))) (Xv (u, 0)) (Xv (u, 0))) u₀ :=
    contDiffAt_connectionSymbol_apply (W := ℝ) (G := G) D hmet htor c hc
      hy0_tgt_u hx_line hXv_line hXv_line
  have hrhs_sm : ContDiffAt ℝ ∞
      (fun u => fderiv ℝ Xv (u, 0) (0, 1) +
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D
          (c.symm (x (u, 0))) (Xv (u, 0)) (Xv (u, 0))) u₀ :=
    hdXv_line.add hΓ_term
  exact Jacobi.smoothAt_of_chartField (hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₀))
    (hrhs_sm.congr_of_eventuallyEq (surface_accel_chart_ev D hε hα hu₀))

omit [T2Space M] in
/-- Exact first and second `v`-derivatives at `v = 0` of the longitudinal energy
`F (u, v) = G(∂_u α(u, v), ∂_u α(u, v))` for any smooth 2-parameter map `α : ℝ × ℝ → M`:
- `(∂_v F)(u₀, 0) = 2 G(D_u V (u₀), k u₀)`
- `(∂²_v F)(u₀, 0) = 2 (G(D_u A (u₀), k u₀) + G(R(V u₀, k u₀)(V u₀), k u₀) + G(D_u V (u₀), D_u V (u₀)))`
where `η u = α(u, 0)`, `k = η'`, `V u = ∂_v α(u, 0)`, and `A u = (D_v ∂_v α)(u, 0)`. -/
private theorem surface_metric_first_second_deriv
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {α : ℝ × ℝ → M} {a₁ b₁ ε : ℝ} (hε : 0 < ε)
    (hα : ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε) ε)) :
    let U := Ioo a₁ b₁ ×ˢ Ioo (-ε) ε
    let η : ℝ → M := Jacobi.centerCurve α
    let k : (u : ℝ) → TangentSpace I₀ (η u) := curveVelocity (I := I₀) η
    let V : (u : ℝ) → TangentSpace I₀ (η u) := Jacobi.variationField (E := E) α
    let A : (u : ℝ) → TangentSpace I₀ (η u) := fun u =>
      Jacobi.alongRate D (fun v => α (u, v)) (curveVelocity (I := I₀) (fun v => α (u, v))) 0
    let F : ℝ × ℝ → ℝ := fun z =>
      G.form (α z) (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
        (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
    ContDiffOn ℝ ∞ F U ∧
      Jacobi.SmoothOn η V (Ioo a₁ b₁) ∧
      Jacobi.SmoothOn η A (Ioo a₁ b₁) ∧
      (∀ u₀ ∈ Ioo a₁ b₁,
        deriv (fun v => F (u₀, v)) 0 =
          2 * G.form (η u₀) (Jacobi.alongRate D η V u₀) (k u₀)) ∧
      (∀ u₀ ∈ Ioo a₁ b₁,
        deriv (fun v => deriv (fun s => F (u₀, s)) v) 0 =
          2 * (G.form (η u₀) (Jacobi.alongRate D η A u₀) (k u₀) +
            G.form (η u₀)
              (CurvatureOperator.curvatureTensor D hreg htor (η u₀) (V u₀) (k u₀) (V u₀)) (k u₀) +
            G.form (η u₀) (Jacobi.alongRate D η V u₀) (Jacobi.alongRate D η V u₀))) := by
  intro U η k V A F
  have oU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have h0_ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hF_sm : ContDiffOn ℝ ∞ F U := surface_metric_smooth (G := G) oU hα
  have hV_sm : Jacobi.SmoothOn η V (Ioo a₁ b₁) := fun u hu =>
    (Jacobi.variationField_smoothAt α u (hα.contMDiffAt (oU.mem_nhds ⟨hu, h0_ε⟩))).contMDiffWithinAt
  have hA_sm : Jacobi.SmoothOn η A (Ioo a₁ b₁) := surface_accel_smooth D hmet htor hε hα
  have hη_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η (Ioo a₁ b₁) := fun u hu =>
    ((hα.contMDiffAt (oU.mem_nhds ⟨hu, h0_ε⟩)).comp u
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).contMDiffWithinAt
  have hboth : ∀ u₀ ∈ Ioo a₁ b₁,
      deriv (fun v => F (u₀, v)) 0 =
        2 * G.form (η u₀) (Jacobi.alongRate D η V u₀) (k u₀) ∧
      deriv (fun v => deriv (fun s => F (u₀, s)) v) 0 =
        2 * (G.form (η u₀) (Jacobi.alongRate D η A u₀) (k u₀) +
          G.form (η u₀)
            (CurvatureOperator.curvatureTensor D hreg htor (η u₀) (V u₀) (k u₀) (V u₀)) (k u₀) +
          G.form (η u₀) (Jacobi.alongRate D η V u₀) (Jacobi.alongRate D η V u₀)) := by
    intro u₀ hu₀
    let z₀ : ℝ × ℝ := (u₀, 0)
    have hz₀U : z₀ ∈ U := ⟨hu₀, h0_ε⟩
    let c := chartAt E (α z₀)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (α z₀)
    have hsrc₀ : η u₀ ∈ c.source := mem_chart_source E (α z₀)
    let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
    let Γ : E → E →L[ℝ] E →L[ℝ] E :=
      fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
    let x : ℝ × ℝ → E := fun z => c (α z)
    let Xu : ℝ × ℝ → E := fun z => fderiv ℝ x z (1, 0)
    let Xv : ℝ × ℝ → E := fun z => fderiv ℝ x z (0, 1)
    obtain ⟨hx_sm, hF_ev⟩ := surface_metric_local (G := G) oU hα hz₀U
    have hXu_sm : ContDiffAt ℝ ∞ Xu z₀ :=
      (hx_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hXv_sm : ContDiffAt ℝ ∞ Xv z₀ :=
      (hx_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hB_sm : ContDiffOn ℝ ∞ B c.target :=
      AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c hc
    let y : ℝ → E := fun v => x (u₀, v)
    let w : ℝ → E := fun v => Xu (u₀, v)
    let g : ℝ → ℝ := fun v => F (u₀, v)
    have hv_line : ContDiff ℝ ∞ (fun v : ℝ => (u₀, v)) := contDiff_const.prodMk contDiff_id
    have hg_ev : g =ᶠ[𝓝 (0 : ℝ)] fun v => B (y v) (w v) (w v) :=
      hv_line.continuous.continuousAt.eventually hF_ev
    let W : Set (ℝ × ℝ) := {z ∈ U | α z ∈ c.source}
    have oW : IsOpen W := hα.continuousOn.isOpen_inter_preimage oU c.open_source
    have hz₀W : z₀ ∈ W := ⟨hz₀U, hsrc₀⟩
    have hx_W : ∀ z ∈ W, ContDiffAt ℝ ∞ x z := fun z hz =>
      ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
        (hα.contMDiffAt (oU.mem_nhds hz.1))).contDiffAt
    have hmixed : ∀ z ∈ W, fderiv ℝ Xu z (0, 1) = fderiv ℝ Xv z (1, 0) := by
      intro z hz
      have hxz : ContDiffAt ℝ ∞ x z := hx_W z hz
      have hfx : DifferentiableAt ℝ (fderiv ℝ x) z :=
        (hxz.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hev1 : HasFDerivAt Xu
          ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ x) z)) z :=
        (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp z hfx.hasFDerivAt
      have hev2 : HasFDerivAt Xv
          ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ x) z)) z :=
        (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp z hfx.hasFDerivAt
      rw [hev1.fderiv, hev2.fderiv]
      change fderiv ℝ (fderiv ℝ x) z (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ x) z (1, 0) (0, 1)
      exact (hxz.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    let Ov : Set ℝ := (fun v : ℝ => (u₀, v)) ⁻¹' W
    have oOv : IsOpen Ov := oW.preimage hv_line.continuous
    have h0Ov : (0 : ℝ) ∈ Ov := hz₀W
    let ξ : ℝ → E := fun v => deriv w v + Γ (y v) (deriv y v) (w v)
    have hdy_on : ∀ v ∈ Ov, HasDerivAt y (Xv (u₀, v)) v := fun v hv => by
      have hf : HasFDerivAt x (fderiv ℝ x (u₀, v)) (u₀, v) :=
        ((hx_W (u₀, v) hv).differentiableAt (by simp)).hasFDerivAt
      exact hf.comp_hasDerivAt v (hasDerivAt_snd_line u₀ v)
    have hderiv_y_ev : ∀ v ∈ Ov, deriv y v = Xv (u₀, v) := fun v hv => (hdy_on v hv).deriv
    have hdw_on : ∀ v ∈ Ov, HasDerivAt w (fderiv ℝ Xv (u₀, v) (1, 0)) v := by
      intro v hv
      have hXuz : ContDiffAt ℝ ∞ Xu (u₀, v) :=
        ((hx_W (u₀, v) hv).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      rw [← hmixed (u₀, v) hv]
      have hf : HasFDerivAt Xu (fderiv ℝ Xu (u₀, v)) (u₀, v) :=
        (hXuz.differentiableAt (by simp)).hasFDerivAt
      exact hf.comp_hasDerivAt v (hasDerivAt_snd_line u₀ v)
    have hderiv_w_ev : ∀ v ∈ Ov, deriv w v = fderiv ℝ Xv (u₀, v) (1, 0) :=
      fun v hv => (hdw_on v hv).deriv
    obtain ⟨Ov₁, hOv₁_sub, oOv₁, h0Ov₁⟩ := _root_.mem_nhds_iff.mp hg_ev
    let Ov' := Ov ∩ Ov₁
    have oOv' : IsOpen Ov' := oOv.inter oOv₁
    have h0Ov' : (0 : ℝ) ∈ Ov' := ⟨h0Ov, h0Ov₁⟩
    have hg'_on : ∀ v ∈ Ov', HasDerivAt g (2 * B (y v) (ξ v) (w v)) v := by
      intro v hv
      have hgev_v : g =ᶠ[𝓝 v] fun s => B (y s) (w s) (w s) :=
        Filter.mem_of_superset (oOv₁.mem_nhds hv.2) hOv₁_sub
      have hy_tgt : y v ∈ c.target := c.map_source hv.1.2
      have hBd : DifferentiableAt ℝ B (y v) :=
        (hB_sm.contDiffAt (c.open_target.mem_nhds hy_tgt)).differentiableAt (by simp)
      have hdy : HasDerivAt y (deriv y v) v := by
        rw [hderiv_y_ev v hv.1]; exact hdy_on v hv.1
      have hdw : HasDerivAt w (deriv w v) v := by
        rw [hderiv_w_ev v hv.1]; exact hdw_on v hv.1
      have hd_prod := hasDerivAt_bilinear_apply hBd hdy hdw hdw
      have hrate := AtlasChart.metricInChart_compatible_rate
        G.toPseudoRiemannianMetric D hmet c hc hy_tgt (deriv y v) (w v) (w v)
      have hsymΓ : Γ (y v) (w v) (deriv y v) = Γ (y v) (deriv y v) (w v) :=
        AtlasChart.connectionSymbol_symmetric D htor c hc (c.map_target hy_tgt) (w v) (deriv y v)
      have hsymB : B (y v) (w v) (deriv w v) = B (y v) (deriv w v) (w v) :=
        G.symmetric _ _ _
      have heq_val : fderiv ℝ B (y v) (deriv y v) (w v) (w v) + B (y v) (deriv w v) (w v) +
          B (y v) (w v) (deriv w v) = 2 * B (y v) (ξ v) (w v) := by
        rw [hrate, hsymB, hsymΓ]
        dsimp only [ξ]
        simp only [map_add, add_apply]
        ring
      rw [heq_val] at hd_prod
      exact hd_prod.congr_of_eventuallyEq hgev_v
    let kc : E := GeodesicExponential.chartVelocity c η u₀
    let vc : E := GeodesicExponential.chartField c η V u₀
    let dVc : E := GeodesicExponential.chartField c η (Jacobi.alongRate D η V) u₀
    let dAc : E := GeodesicExponential.chartField c η (Jacobi.alongRate D η A) u₀
    have hη_u₀ : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ η u₀ := hη_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₀)
    have hw0_eq : w 0 = kc := by
      have hd1 : HasDerivAt (fun u => x (u, 0)) kc u₀ :=
        chart_curve_hasDerivAt
          (contMDiffAt_of_mem_maximalAtlas hc hsrc₀) hη_u₀
      have hd2 : HasDerivAt (fun u => x (u, 0)) (Xu (u₀, 0)) u₀ := by
        have hf : HasFDerivAt x (fderiv ℝ x (u₀, 0)) (u₀, 0) :=
          (hx_sm.differentiableAt (by simp)).hasFDerivAt
        exact hf.comp_hasDerivAt u₀ (hasDerivAt_fst_line u₀ 0)
      exact (hd1.unique hd2).symm
    have hVc_ev : GeodesicExponential.chartField c η V =ᶠ[𝓝 u₀] fun u => Xv (u, 0) := by
      have hu_open : IsOpen ((fun u : ℝ => (u, (0 : ℝ))) ⁻¹' W) :=
        oW.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hu_open.mem_nhds hz₀W] with u hu
      exact (Jacobi.chart_variationField c hc α u
        (hα.contMDiffAt (oU.mem_nhds hu.1)) hu.2).symm
    have hvc_eq : vc = Xv (u₀, 0) := hVc_ev.self_of_nhds
    have hy'0_eq : deriv y 0 = vc := (hderiv_y_ev 0 h0Ov).trans hvc_eq.symm
    have hdVc_eq : dVc = fderiv ℝ Xv (u₀, 0) (1, 0) + Γ (y 0) vc kc := by
      have hr := Jacobi.alongRate_chart D c hc hsrc₀ hη_u₀
        (hV_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₀))
      have hd_Xv_u : HasDerivAt (fun u => Xv (u, 0)) (fderiv ℝ Xv (u₀, 0) (1, 0)) u₀ := by
        have hf : HasFDerivAt Xv (fderiv ℝ Xv (u₀, 0)) (u₀, 0) :=
          (hXv_sm.differentiableAt (by simp)).hasFDerivAt
        exact hf.comp_hasDerivAt u₀ (hasDerivAt_fst_line u₀ 0)
      dsimp only [dVc]
      rw [hr, hVc_ev.deriv_eq, hd_Xv_u.deriv]
      have hΓ_pt : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀) = Γ (y 0) :=
        (congrArg (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D) (c.left_inv hsrc₀)).symm
      change fderiv ℝ Xv (u₀, 0) (1, 0) +
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀) vc kc = _
      rw [hΓ_pt]
    have hξ0_eq : ξ 0 = dVc := by
      dsimp only [ξ]
      rw [hderiv_w_ev 0 h0Ov, hy'0_eq, hw0_eq, hdVc_eq]
    have hg'0 : deriv g 0 = 2 * G.form (η u₀) (Jacobi.alongRate D η V u₀) (k u₀) := by
      rw [(hg'_on 0 h0Ov').deriv, hξ0_eq, hw0_eq]
      congr 1
      exact Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hsrc₀
        (Jacobi.alongRate D η V u₀) (k u₀)
    have hg'_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun v => 2 * B (y v) (ξ v) (w v) :=
      Filter.mem_of_superset (oOv'.mem_nhds h0Ov') fun v hv => (hg'_on v hv).deriv
    have hξ_ev : ξ =ᶠ[𝓝 (0 : ℝ)]
        fun v => fderiv ℝ Xv (u₀, v) (1, 0) + Γ (y v) (Xv (u₀, v)) (w v) :=
      Filter.mem_of_superset (oOv.mem_nhds h0Ov) fun v hv => by
        change ξ v = _
        dsimp only [ξ]
        rw [hderiv_w_ev v hv, hderiv_y_ev v hv]
    let ac : E := fderiv ℝ Xv (u₀, 0) (0, 1)
    let ac' : E := fderiv ℝ (fun z => fderiv ℝ Xv z (0, 1)) (u₀, 0) (1, 0)
    have hsym_Xv : fderiv ℝ (fun z => fderiv ℝ Xv z (1, 0)) (u₀, 0) (0, 1) = ac' := by
      have hfXv : DifferentiableAt ℝ (fderiv ℝ Xv) (u₀, 0) :=
        (hXv_sm.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hev1 : HasFDerivAt (fun z => fderiv ℝ Xv z (1, 0))
          ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ Xv) (u₀, 0)))
          (u₀, 0) :=
        (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (u₀, 0) hfXv.hasFDerivAt
      have hev2 : HasFDerivAt (fun z => fderiv ℝ Xv z (0, 1))
          ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ Xv) (u₀, 0)))
          (u₀, 0) :=
        (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (u₀, 0) hfXv.hasFDerivAt
      change fderiv ℝ (fun z => fderiv ℝ Xv z (1, 0)) (u₀, 0) (0, 1) =
        fderiv ℝ (fun z => fderiv ℝ Xv z (0, 1)) (u₀, 0) (1, 0)
      rw [hev1.fderiv, hev2.fderiv]
      change fderiv ℝ (fderiv ℝ Xv) (u₀, 0) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ Xv) (u₀, 0) (1, 0) (0, 1)
      exact (hXv_sm.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hy0_tgt : y 0 ∈ c.target := c.map_source hsrc₀
    have hd_term1 : HasDerivAt (fun v => fderiv ℝ Xv (u₀, v) (1, 0)) ac' 0 := by
      have hsm1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ Xv z (1, 0)) (u₀, 0) :=
        (hXv_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      rw [← hsym_Xv]
      exact (hsm1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_snd_line u₀ 0)
    have hdy0 : HasDerivAt y vc 0 := by
      rw [hvc_eq]; exact hdy_on 0 h0Ov
    have hd_Xvv : HasDerivAt (fun v => Xv (u₀, v)) ac 0 := by
      have hf : HasFDerivAt Xv (fderiv ℝ Xv (u₀, 0)) (u₀, 0) :=
        (hXv_sm.differentiableAt (by simp)).hasFDerivAt
      exact hf.comp_hasDerivAt 0 (hasDerivAt_snd_line u₀ 0)
    let vc' : E := fderiv ℝ Xv (u₀, 0) (1, 0)
    have hd_wv : HasDerivAt w vc' 0 := hdw_on 0 h0Ov
    have hXv0_eq : Xv (u₀, 0) = vc := hvc_eq.symm
    have hd_ξ_rhs : HasDerivAt
        (fun v => fderiv ℝ Xv (u₀, v) (1, 0) + Γ (y v) (Xv (u₀, v)) (w v))
        (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) 0 := by
      have h2 := hasDerivAt_connectionSymbol_apply (G := G) D hmet htor c hc hy0_tgt
        hdy0 hd_Xvv hd_wv
      rw [hXv0_eq, hw0_eq] at h2
      exact hd_term1.add h2
    have hd_ξ : HasDerivAt ξ
        (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) 0 :=
      hd_ξ_rhs.congr_of_eventuallyEq hξ_ev
    have hBd0 : DifferentiableAt ℝ B (y 0) :=
      (hB_sm.contDiffAt (c.open_target.mem_nhds hy0_tgt)).differentiableAt (by simp)
    have hd_Byξw := hasDerivAt_bilinear_apply hBd0 hdy0 hd_ξ hd_wv
    rw [hξ0_eq, hw0_eq] at hd_Byξw
    have hA_ev := surface_accel_chart_ev D hε hα hu₀
    have hΓ_pt : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀) = Γ (y 0) :=
      (congrArg (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D) (c.left_inv hsrc₀)).symm
    have hdAc_eq : dAc =
        ac' + chartConnectionDeriv c D (y 0) kc vc vc + Γ (y 0) vc' vc + Γ (y 0) vc vc' +
          Γ (y 0) ac kc + Γ (y 0) (Γ (y 0) vc vc) kc := by
      have hr := Jacobi.alongRate_chart D c hc hsrc₀ hη_u₀
        (hA_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₀))
      have hd_xu : HasDerivAt (fun u => x (u, 0)) kc u₀ := by
        rw [← hw0_eq]
        have hf : HasFDerivAt x (fderiv ℝ x (u₀, 0)) (u₀, 0) :=
          (hx_sm.differentiableAt (by simp)).hasFDerivAt
        exact hf.comp_hasDerivAt u₀ (hasDerivAt_fst_line u₀ 0)
      have hd_Xvu : HasDerivAt (fun u => Xv (u, 0)) vc' u₀ := by
        have hf : HasFDerivAt Xv (fderiv ℝ Xv (u₀, 0)) (u₀, 0) :=
          (hXv_sm.differentiableAt (by simp)).hasFDerivAt
        exact hf.comp_hasDerivAt u₀ (hasDerivAt_fst_line u₀ 0)
      have hd_acu : HasDerivAt (fun u => fderiv ℝ Xv (u, 0) (0, 1)) ac' u₀ := by
        have hsm2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ Xv z (0, 1)) (u₀, 0) :=
          (hXv_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        exact (hsm2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u₀
          (hasDerivAt_fst_line u₀ 0)
      have hy0_tgt_u : (fun u : ℝ => x (u, 0)) u₀ ∈ c.target := hy0_tgt
      have hd_Γu_app := hasDerivAt_connectionSymbol_apply (G := G) D hmet htor c hc
        (y := fun u => x (u, 0)) (t₀ := u₀) hy0_tgt_u hd_xu hd_Xvu hd_Xvu
      rw [hXv0_eq] at hd_Γu_app
      have hd_A_rhs : HasDerivAt
          (fun u => fderiv ℝ Xv (u, 0) (0, 1) + Γ (x (u, 0)) (Xv (u, 0)) (Xv (u, 0)))
          (ac' + (chartConnectionDeriv c D (x (u₀, 0)) kc vc vc +
            Γ (x (u₀, 0)) vc' vc + Γ (x (u₀, 0)) vc vc')) u₀ :=
        hd_acu.add hd_Γu_app
      have hAc0 : GeodesicExponential.chartField c η A u₀ = ac + Γ (y 0) vc vc := by
        have hs : GeodesicExponential.chartField c η A u₀ =
            fderiv ℝ Xv (u₀, 0) (0, 1) + Γ (x (u₀, 0)) (Xv (u₀, 0)) (Xv (u₀, 0)) :=
          hA_ev.self_of_nhds
        rw [hs, hXv0_eq]
      have hA_ev' : GeodesicExponential.chartField c η A =ᶠ[𝓝 u₀]
          fun u => fderiv ℝ Xv (u, 0) (0, 1) + Γ (x (u, 0)) (Xv (u, 0)) (Xv (u, 0)) := hA_ev
      dsimp only [dAc]
      rw [hr, hA_ev'.deriv_eq, hd_A_rhs.deriv, hAc0]
      change (ac' + (chartConnectionDeriv c D (y 0) kc vc vc + Γ (y 0) vc' vc + Γ (y 0) vc vc')) +
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀) (ac + Γ (y 0) vc vc) kc = _
      rw [hΓ_pt]
      simp only [map_add, add_apply]
      abel
    let Rc : E := mvfderiv I₀ c (η u₀)
      (CurvatureOperator.curvatureTensor D hreg htor (η u₀) (V u₀) (k u₀) (V u₀))
    have hRc_eq : Rc =
        chartConnectionDeriv c D (y 0) vc vc kc - chartConnectionDeriv c D (y 0) kc vc vc +
          Γ (y 0) (Γ (y 0) vc kc) vc - Γ (y 0) (Γ (y 0) vc vc) kc := by
      have hrev_V : AtlasChart.field c vc (η u₀) = V u₀ :=
        (AtlasChart.deriv_invertible c hc hsrc₀).inverse_apply_self (V u₀)
      have hrev_k : AtlasChart.field c kc (η u₀) = k u₀ :=
        (AtlasChart.deriv_invertible c hc hsrc₀).inverse_apply_self (k u₀)
      have hcurv := AtlasChart.curvatureTensor_chart (Module.finBasis ℝ E) c hc D hreg htor
        hsrc₀ vc kc vc
      rw [hrev_V, hrev_k] at hcurv
      have hf1 : fderiv ℝ (fun z => Γ z vc kc) (y 0) vc =
          chartConnectionDeriv c D (y 0) vc vc kc :=
        fderiv_connectionSymbol_const (G := G) D hmet htor c hc hy0_tgt vc vc kc
      have hf2 : fderiv ℝ (fun z => Γ z vc vc) (y 0) kc =
          chartConnectionDeriv c D (y 0) kc vc vc :=
        fderiv_connectionSymbol_const (G := G) D hmet htor c hc hy0_tgt kc vc vc
      change Rc = _ at hcurv
      rw [hcurv]
      change fderiv ℝ (fun z => Γ z vc kc) (y 0) vc -
        fderiv ℝ (fun z => Γ z vc vc) (y 0) kc +
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀)
          (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀) vc kc) vc -
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀)
          (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u₀) vc vc) kc = _
      rw [hf1, hf2, hΓ_pt]
    have hvec_id :
        (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) +
          Γ (y 0) dVc vc = dAc + Rc := by
      rw [hdVc_eq, hdAc_eq, hRc_eq]
      simp only [map_add, add_apply]
      abel
    have hrate2 := AtlasChart.metricInChart_compatible_rate
      G.toPseudoRiemannianMetric D hmet c hc hy0_tgt vc dVc kc
    have hsymΓ_kv : Γ (y 0) kc vc = Γ (y 0) vc kc :=
      AtlasChart.connectionSymbol_symmetric D htor c hc (c.map_target hy0_tgt) kc vc
    have hd_g' : HasDerivAt (deriv g)
        (2 * (B (y 0) dAc kc + B (y 0) Rc kc + B (y 0) dVc dVc)) 0 := by
      have heq_val2 :
          fderiv ℝ B (y 0) vc dVc kc +
            B (y 0) (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) kc +
            B (y 0) dVc vc' =
          B (y 0) dAc kc + B (y 0) Rc kc + B (y 0) dVc dVc := by
        rw [hrate2, hsymΓ_kv]
        have h1 : B (y 0) (Γ (y 0) dVc vc) kc +
            B (y 0) (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) kc =
            B (y 0) dAc kc + B (y 0) Rc kc := by
          have hcomm : Γ (y 0) dVc vc +
              (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) =
              dAc + Rc := by rw [add_comm]; exact hvec_id
          calc B (y 0) (Γ (y 0) dVc vc) kc +
                B (y 0) (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc')) kc
              = B (y 0) (Γ (y 0) dVc vc +
                  (ac' + (chartConnectionDeriv c D (y 0) vc vc kc + Γ (y 0) ac kc + Γ (y 0) vc vc'))) kc := by
                  rw [← add_apply, ← map_add]
            _ = B (y 0) (dAc + Rc) kc := by rw [hcomm]
            _ = B (y 0) dAc kc + B (y 0) Rc kc := by rw [map_add, add_apply]
        have h2 : B (y 0) (Γ (y 0) vc kc) dVc + B (y 0) dVc vc' = B (y 0) dVc dVc := by
          have hsymB2 : B (y 0) (Γ (y 0) vc kc) dVc = B (y 0) dVc (Γ (y 0) vc kc) :=
            G.symmetric _ _ _
          rw [hsymB2]
          calc B (y 0) dVc (Γ (y 0) vc kc) + B (y 0) dVc vc'
              = B (y 0) dVc (vc' + Γ (y 0) vc kc) := by
                  rw [← map_add, add_comm]
            _ = B (y 0) dVc dVc := by rw [← hdVc_eq]
        linarith [h1, h2]
      rw [heq_val2] at hd_Byξw
      exact (hd_Byξw.const_mul 2).congr_of_eventuallyEq hg'_ev
    have hg''0 : deriv (deriv g) 0 =
        2 * (G.form (η u₀) (Jacobi.alongRate D η A u₀) (k u₀) +
          G.form (η u₀)
            (CurvatureOperator.curvatureTensor D hreg htor (η u₀) (V u₀) (k u₀) (V u₀)) (k u₀) +
          G.form (η u₀) (Jacobi.alongRate D η V u₀) (Jacobi.alongRate D η V u₀)) := by
      rw [hd_g'.deriv]
      congr 1
      have hp1 := Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hsrc₀
        (Jacobi.alongRate D η A u₀) (k u₀)
      have hp2 := Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hsrc₀
        (CurvatureOperator.curvatureTensor D hreg htor (η u₀) (V u₀) (k u₀) (V u₀)) (k u₀)
      have hp3 := Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hsrc₀
        (Jacobi.alongRate D η V u₀) (Jacobi.alongRate D η V u₀)
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hp1 hp2) hp3
    exact ⟨hg'0, hg''0⟩
  exact ⟨hF_sm, hV_sm, hA_sm, fun u₀ hu₀ => (hboth u₀ hu₀).1, fun u₀ hu₀ => (hboth u₀ hu₀).2⟩

/-! ## Section 5: 2-Parameter Exponential Family, First Variation & 5D Vacuum Second Variation -/

omit [T2Space M] in
/-- Smoothness of `(u, v) ↦ TotalSpace.mk' E (η u) (f (u, v) • V u)` when `V` is smooth along `η`
and `f` is a smooth scalar function. -/
private theorem smoothOn_smul_pullback_section
    {η : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η J)
    {V : (u : ℝ) → TangentSpace I₀ (η u)} (hV : Jacobi.SmoothOn η V J)
    {W : Set (ℝ × ℝ)} (oW : IsOpen W) (hWJ : ∀ z ∈ W, z.1 ∈ J)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f W) :
    ContMDiffOn I₂ I₁ ∞ (fun z : ℝ × ℝ => TotalSpace.mk' E (η z.1) (f z • V z.1)) W := by
  intro z₀ hz₀
  apply ContMDiffAt.contMDiffWithinAt
  have hres : ContMDiffAt I₂ (𝓘(ℝ, E)).tangent ∞
      (fun z : ℝ × ℝ => TotalSpace.mk' E (η z.1) (f z • V z.1)) z₀ := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    have hu₀ : z₀.1 ∈ J := hWJ z₀ hz₀
    have hη_z₀ : ContMDiffAt I₂ I₀ ∞ (fun z : ℝ × ℝ => η z.1) z₀ :=
      (hη.contMDiffAt (oJ.mem_nhds hu₀)).comp z₀ contDiff_fst.contDiffAt.contMDiffAt
    refine ⟨hη_z₀, ?_⟩
    let c := chartAt E (η z₀.1)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (η z₀.1)
    have hsrc₀ : η z₀.1 ∈ c.source := mem_chart_source E (η z₀.1)
    have hVc : ContDiffAt ℝ ∞ (GeodesicExponential.chartField c η V) z₀.1 :=
      Jacobi.chartField_smoothAt c hc hsrc₀ (hV.contMDiffAt (oJ.mem_nhds hu₀))
    have hcf_z₀ : ContDiffAt ℝ ∞
        (fun z : ℝ × ℝ => f z • GeodesicExponential.chartField c η V z.1) z₀ :=
      (hf.contDiffAt (oW.mem_nhds hz₀)).smul (hVc.comp z₀ contDiff_fst.contDiffAt)
    apply hcf_z₀.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hη_z₀.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsrc₀)] with z hz
    have e := AtlasConnection.mvfderiv_chart_trivialization (η z₀.1) (η z.1) hz
    change (trivializationAt E (TangentSpace I₀) (η z₀.1)
      (TotalSpace.mk' E (η z.1) (f z • V z.1))).2 =
      f z • mvfderiv I₀ c (η z.1) (V z.1)
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt E (TangentSpace I₀) (η z₀.1)) hz (f z • V z.1), e, map_smul]
  rwa [modelWithCornersSelf_prod] at hres

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Smoothness of fiberwise addition of two smooth `TM`-valued maps over `(u, v) ↦ η u`. -/
private theorem smoothOn_add_pullback_section
    {η : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η J)
    {W : Set (ℝ × ℝ)} (oW : IsOpen W) (hWJ : ∀ z ∈ W, z.1 ∈ J)
    {X Y : (z : ℝ × ℝ) → TangentSpace I₀ (η z.1)}
    (hX : ContMDiffOn I₂ I₁ ∞ (fun z => TotalSpace.mk' E (η z.1) (X z)) W)
    (hY : ContMDiffOn I₂ I₁ ∞ (fun z => TotalSpace.mk' E (η z.1) (Y z)) W) :
    ContMDiffOn I₂ I₁ ∞ (fun z => TotalSpace.mk' E (η z.1) (X z + Y z)) W := by
  intro z₀ hz₀
  apply ContMDiffAt.contMDiffWithinAt
  have hXz : ContMDiffAt I₂ (𝓘(ℝ, E)).tangent ∞ (fun z => TotalSpace.mk' E (η z.1) (X z)) z₀ := by
    rw [modelWithCornersSelf_prod]; exact hX.contMDiffAt (oW.mem_nhds hz₀)
  have hYz : ContMDiffAt I₂ (𝓘(ℝ, E)).tangent ∞ (fun z => TotalSpace.mk' E (η z.1) (Y z)) z₀ := by
    rw [modelWithCornersSelf_prod]; exact hY.contMDiffAt (oW.mem_nhds hz₀)
  have hres : ContMDiffAt I₂ (𝓘(ℝ, E)).tangent ∞
      (fun z => TotalSpace.mk' E (η z.1) (X z + Y z)) z₀ := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    have hu₀ : z₀.1 ∈ J := hWJ z₀ hz₀
    have hη_z₀ : ContMDiffAt I₂ I₀ ∞ (fun z : ℝ × ℝ => η z.1) z₀ :=
      (hη.contMDiffAt (oJ.mem_nhds hu₀)).comp z₀ contDiff_fst.contDiffAt.contMDiffAt
    refine ⟨hη_z₀, ?_⟩
    exact ((Bundle.contMDiffAt_totalSpace.mp hXz).2.contDiffAt.add
      (Bundle.contMDiffAt_totalSpace.mp hYz).2.contDiffAt).contMDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset
        (hη_z₀.continuousAt.preimage_mem_nhds
          ((chartAt E (η z₀.1)).open_source.mem_nhds (mem_chart_source E (η z₀.1))))
        fun z hz => by
          let tr := trivializationAt E (TangentSpace I₀) (η z₀.1)
          change (tr (TotalSpace.mk' E (η z.1) (X z + Y z))).2 =
            (tr (TotalSpace.mk' E (η z.1) (X z))).2 + (tr (TotalSpace.mk' E (η z.1) (Y z))).2
          rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ tr hz (X z + Y z),
            ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ tr hz (X z),
            ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ tr hz (Y z), map_add])
  rwa [modelWithCornersSelf_prod] at hres

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Finite sum version of `smoothOn_add_pullback_section`. -/
private theorem smoothOn_sum_pullback_section
    {ι : Type*} (s : Finset ι)
    {η : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η J)
    {W : Set (ℝ × ℝ)} (oW : IsOpen W) (hWJ : ∀ z ∈ W, z.1 ∈ J)
    {X : ι → (z : ℝ × ℝ) → TangentSpace I₀ (η z.1)}
    (hX : ∀ i ∈ s, ContMDiffOn I₂ I₁ ∞ (fun z => TotalSpace.mk' E (η z.1) (X i z)) W) :
    ContMDiffOn I₂ I₁ ∞ (fun z => TotalSpace.mk' E (η z.1) (∑ i ∈ s, X i z)) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z₀ hz₀
    apply ContMDiffAt.contMDiffWithinAt
    have hres : ContMDiffAt I₂ (𝓘(ℝ, E)).tangent ∞
        (fun z => TotalSpace.mk' E (η z.1) (∑ i ∈ (∅ : Finset ι), X i z)) z₀ := by
      apply Bundle.contMDiffAt_totalSpace.mpr
      have hu₀ : z₀.1 ∈ J := hWJ z₀ hz₀
      have hη_z₀ : ContMDiffAt I₂ I₀ ∞ (fun z : ℝ × ℝ => η z.1) z₀ :=
        (hη.contMDiffAt (oJ.mem_nhds hu₀)).comp z₀ contDiff_fst.contDiffAt.contMDiffAt
      refine ⟨hη_z₀, ?_⟩
      apply (contDiffAt_const (c := (0 : E))).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hη_z₀.continuousAt.preimage_mem_nhds
        ((chartAt E (η z₀.1)).open_source.mem_nhds (mem_chart_source E (η z₀.1)))] with z hz
      simp only [Finset.sum_empty]
      let tr := trivializationAt E (TangentSpace I₀) (η z₀.1)
      change (tr (TotalSpace.mk' E (η z.1) 0)).2 = 0
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ tr hz (0 : TangentSpace I₀ (η z.1)),
        map_zero]
    rwa [modelWithCornersSelf_prod] at hres
  | @insert a s' ha ih =>
    have h1 := hX a (Finset.mem_insert_self a s')
    have h2 := ih (fun i hi => hX i (Finset.mem_insert_of_mem hi))
    have hsum := smoothOn_add_pullback_section oJ hη oW hWJ h1 h2
    simpa only [Finset.sum_insert ha] using hsum

/-- Construction of the smooth 2-parameter exponential variation between endpoint curves `γ₀, γ₁`
along an affine geodesic `η` on `[0, 1] ⊂ (a, b)` with prescribed second-order tangential profile
`(v² / 2) • h u • P₀ u L₀`. -/
private theorem exists_exp_endpoint_variation
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {η : ℝ → M} (geo : GeodesicExponential.IsGeodesicOn D η (Ioo a b))
    {γ₀ γ₁ : ℝ → M} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₀ (Ioo (-ε₀) ε₀)) (hγ₀_0 : γ₀ 0 = η 0)
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₁ (Ioo (-ε₀) ε₀)) (hγ₁_0 : γ₁ 0 = η 1)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo a b)) (hh0 : h 0 = 0) (hh1 : h 1 = 0)
    (L₀ : TangentSpace I₀ (η 0)) :
    let h0J : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
    let h1J : (1 : ℝ) ∈ Ioo a b := ⟨ha.trans zero_lt_one, hb⟩
    ∃ (a₁ b₁ ε₁ : ℝ) (α : ℝ × ℝ → M),
      a < a₁ ∧ a₁ < 0 ∧ 1 < b₁ ∧ b₁ < b ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁) ∧
      (∀ u ∈ Ioo a₁ b₁, α (u, 0) = η u) ∧
      (∀ v ∈ Ioo (-ε₁) ε₁, α (0, v) = γ₀ v ∧ α (1, v) = γ₁ v) ∧
      (∀ u ∈ Ioo a₁ b₁,
        (Jacobi.variationField (E := E) α u : E) =
          (1 - u) •
            (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := u)
              (hγ₀_0 ▸ curveVelocity (I := I₀) γ₀ 0) : E) +
          u •
            (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (t₁ := u)
              (hγ₁_0 ▸ curveVelocity (I := I₀) γ₁ 0) : E)) ∧
      (∀ u ∈ Ioo a₁ b₁,
        (Jacobi.alongRate D (fun v => α (u, v)) (curveVelocity (I := I₀) (fun v => α (u, v))) 0 : E) =
          (1 - u) •
            (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := u)
              (hγ₀_0 ▸ Jacobi.alongRate D γ₀ (curveVelocity (I := I₀) γ₀) 0) : E) +
          u •
            (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (t₁ := u)
              (hγ₁_0 ▸ Jacobi.alongRate D γ₁ (curveVelocity (I := I₀) γ₁) 0) : E) +
          h u •
            (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := u)
              L₀ : E)) := by
  intro h0J h1J
  obtain ⟨ε₀', w₀, hε₀'_pos, hε₀'_le, hw₀_sm, hw₀_0, hw₀_d1, hw₀_d2, hw₀_exp⟩ :=
    normal_chart_coords_of_curve (G := G) D hmet htor hreg hε₀ hγ₀ hγ₀_0
  obtain ⟨ε₁', w₁, hε₁'_pos, hε₁'_le, hw₁_sm, hw₁_0, hw₁_d1, hw₁_d2, hw₁_exp⟩ :=
    normal_chart_coords_of_curve (G := G) D hmet htor hreg hε₀ hγ₁ hγ₁_0
  let ε₂ := min ε₀' ε₁'
  have hε₂_pos : 0 < ε₂ := lt_min hε₀'_pos hε₁'_pos
  have hε₂_le₀ : ε₂ ≤ ε₀ := (min_le_left _ _).trans hε₀'_le
  let P₀ : (u : ℝ) → TangentSpace I₀ (η 0) → TangentSpace I₀ (η u) :=
    fun u => MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := u)
  let P₁ : (u : ℝ) → TangentSpace I₀ (η 1) → TangentSpace I₀ (η u) :=
    fun u => MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (t₁ := u)
  let vP₀ : ℝ → E → E := fun u x => P₀ u x
  let vP₁ : ℝ → E → E := fun u x => P₁ u x
  let vL : ℝ → E := fun u => P₀ u L₀
  let wVec : ℝ → ℝ → E := fun u v =>
    (1 - u) • vP₀ u (w₀ v) + u • vP₁ u (w₁ v) + (v ^ 2 / 2 * h u) • vL u
  let W_big : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (-ε₂) ε₂
  have oW_big : IsOpen W_big := isOpen_Ioo.prod isOpen_Ioo
  let Lift : ℝ × ℝ → TM :=
    fun z => TotalSpace.mk' E (η z.1) (show TangentSpace I₀ (η z.1) from wVec z.1 z.2)
  -- Prove `ContMDiffOn I₂ I₁ ∞ Lift W_big` by expanding `w₀, w₁` in `Module.finBasis ℝ E`
  have hLift_sm : ContMDiffOn I₂ I₁ ∞ Lift W_big := by
    let bE := Module.finBasis ℝ E
    have hP₀_lin : ∀ u ∈ Ioo a b, ∀ x : E,
        (P₀ u x : E) = ∑ i, (bE.repr x i) • (P₀ u (bE i) : E) := by
      intro u hu x
      let eqv := MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J hu
      have hx : (x : TangentSpace I₀ (η 0)) = ∑ i, (bE.repr x i) • (bE i : TangentSpace I₀ (η 0)) :=
        (bE.sum_repr x).symm
      have h1 : eqv x = ∑ i, (bE.repr x i) • eqv (bE i) := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul eqv _ _
      exact congrArg (fun v : TangentSpace I₀ (η u) => (v : E)) h1
    have hP₁_lin : ∀ u ∈ Ioo a b, ∀ x : E,
        (P₁ u x : E) = ∑ i, (bE.repr x i) • (P₁ u (bE i) : E) := by
      intro u hu x
      let eqv := MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J hu
      have hx : (x : TangentSpace I₀ (η 1)) = ∑ i, (bE.repr x i) • (bE i : TangentSpace I₀ (η 1)) :=
        (bE.sum_repr x).symm
      have h1 : eqv x = ∑ i, (bE.repr x i) • eqv (bE i) := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul eqv _ _
      exact congrArg (fun v : TangentSpace I₀ (η u) => (v : E)) h1
    have hw₀_W : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => w₀ z.2) W_big :=
      hw₀_sm.comp contDiff_snd.contDiffOn fun z hz =>
        ⟨by linarith [hz.2.1, min_le_left ε₀' ε₁'], by linarith [hz.2.2, min_le_left ε₀' ε₁']⟩
    have hw₁_W : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => w₁ z.2) W_big :=
      hw₁_sm.comp contDiff_snd.contDiffOn fun z hz =>
        ⟨by linarith [hz.2.1, min_le_right ε₀' ε₁'], by linarith [hz.2.2, min_le_right ε₀' ε₁']⟩
    have hterm0 : ContMDiffOn I₂ I₁ ∞
        (fun z : ℝ × ℝ => TotalSpace.mk' E (η z.1)
          (∑ i, ((1 - z.1) * bE.repr (w₀ z.2) i) • P₀ z.1 (bE i))) W_big := by
      refine smoothOn_sum_pullback_section Finset.univ isOpen_Ioo geo.1 oW_big (fun z hz => hz.1) ?_
      intro i _
      have hcoef : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (1 - z.1) * bE.repr (w₀ z.2) i) W_big :=
        (contDiffOn_const.sub contDiff_fst.contDiffOn).mul
          ((bE.coord i).toContinuousLinearMap.contDiff.contDiffOn.comp hw₀_W (mapsTo_univ _ _))
      exact smoothOn_smul_pullback_section isOpen_Ioo geo.1
        (MGHD.parallelTransport_isParallel D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (bE i)).1
        oW_big (fun z hz => hz.1) hcoef
    have hterm1 : ContMDiffOn I₂ I₁ ∞
        (fun z : ℝ × ℝ => TotalSpace.mk' E (η z.1)
          (∑ i, (z.1 * bE.repr (w₁ z.2) i) • P₁ z.1 (bE i))) W_big := by
      refine smoothOn_sum_pullback_section Finset.univ isOpen_Ioo geo.1 oW_big (fun z hz => hz.1) ?_
      intro i _
      have hcoef : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 * bE.repr (w₁ z.2) i) W_big :=
        contDiff_fst.contDiffOn.mul
          ((bE.coord i).toContinuousLinearMap.contDiff.contDiffOn.comp hw₁_W (mapsTo_univ _ _))
      exact smoothOn_smul_pullback_section isOpen_Ioo geo.1
        (MGHD.parallelTransport_isParallel D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (bE i)).1
        oW_big (fun z hz => hz.1) hcoef
    have hterm2 : ContMDiffOn I₂ I₁ ∞
        (fun z : ℝ × ℝ => TotalSpace.mk' E (η z.1) ((z.2 ^ 2 / 2 * h z.1) • P₀ z.1 L₀)) W_big := by
      have hcoef : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.2 ^ 2 / 2 * h z.1) W_big :=
        ((contDiff_snd.pow 2).div_const 2).contDiffOn.mul
          (hh.comp contDiff_fst.contDiffOn fun z hz => hz.1)
      exact smoothOn_smul_pullback_section isOpen_Ioo geo.1
        (MGHD.parallelTransport_isParallel D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J L₀).1
        oW_big (fun z hz => hz.1) hcoef
    have hsum := smoothOn_add_pullback_section isOpen_Ioo geo.1 oW_big (fun z hz => hz.1)
      (smoothOn_add_pullback_section isOpen_Ioo geo.1 oW_big (fun z hz => hz.1) hterm0 hterm1)
      hterm2
    refine hsum.congr fun z hz => ?_
    dsimp only [Lift]
    congr 1
    change wVec z.1 z.2 = _
    dsimp only [wVec, vP₀, vP₁, vL]
    rw [hP₀_lin z.1 hz.1 (w₀ z.2), hP₁_lin z.1 hz.1 (w₁ z.2), Finset.smul_sum, Finset.smul_sum]
    simp only [smul_smul]
  -- Find a sub-rectangle `Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁ ⊆ W_big` mapped into `exponentialDomain D hreg`
  have hwVec_zero : ∀ u ∈ Ioo a b, wVec u 0 = 0 := by
    intro u hu
    let eqv₀ := MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J hu
    let eqv₁ := MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J hu
    have h0₀ : vP₀ u (w₀ 0) = 0 := by
      change (eqv₀ (w₀ 0) : E) = 0; rw [hw₀_0, map_zero]
    have h0₁ : vP₁ u (w₁ 0) = 0 := by
      change (eqv₁ (w₁ 0) : E) = 0; rw [hw₁_0, map_zero]
    dsimp only [wVec]
    rw [h0₀, h0₁]
    simp
  let Ω : Set (ℝ × ℝ) :=
    {z ∈ W_big | Lift z ∈ GeodesicFlow.exponentialDomain D hreg}
  have oΩ : IsOpen Ω :=
    hLift_sm.continuousOn.isOpen_inter_preimage oW_big (GeodesicFlow.exponentialDomain_open D hreg)
  have hIcc_Ω : ∀ u ∈ Icc (0 : ℝ) 1, (u, (0 : ℝ)) ∈ Ω := by
    intro u hu
    have huJ : u ∈ Ioo a b := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
    refine ⟨⟨huJ, by linarith, by linarith⟩, ?_⟩
    change TotalSpace.mk' E (η u) (show TangentSpace I₀ (η u) from wVec u 0) ∈
      GeodesicFlow.exponentialDomain D hreg
    rw [hwVec_zero u huJ]
    exact GeodesicFlow.exponential_zero_mem D hreg (η u)
  -- Also find small open neighborhoods of `(0, 0)` and `(1, 0)` inside `Ω` to get `a₁ < 0` and `1 < b₁`
  obtain ⟨δ_tube, hδ_tube, htube⟩ := exists_pos_forall_Icc_of_isOpen oΩ hIcc_Ω
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp oΩ (0, 0) (hIcc_Ω 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp oΩ (1, 0) (hIcc_Ω 1 ⟨zero_le_one, le_rfl⟩)
  let δ_end := min (min (-a / 2) ((b - 1) / 2)) (min (r₀ / 2) (r₁ / 2))
  have hδ_end_pos : 0 < δ_end :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (half_pos hr₀) (half_pos hr₁))
  let a₁ := -δ_end
  let b₁ := 1 + δ_end
  let ε₁ := min ε₂ (min δ_tube δ_end)
  have hε₁_pos : 0 < ε₁ := lt_min hε₂_pos (lt_min hδ_tube hδ_end_pos)
  have ha_lt_a₁ : a < a₁ := by
    have : δ_end ≤ -a / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [a₁]; linarith
  have ha₁_lt_0 : a₁ < 0 := by dsimp [a₁]; linarith
  have h1_lt_b₁ : 1 < b₁ := by dsimp [b₁]; linarith
  have hb₁_lt_b : b₁ < b := by
    have : δ_end ≤ (b - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [b₁]; linarith
  have hU_sub_Ω : Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁ ⊆ Ω := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    by_cases hu0 : u < 0
    · apply hball₀
      rw [Metric.mem_ball, Prod.dist_eq]
      have h1 : δ_end ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε₁ ≤ δ_end := (min_le_right _ _).trans (min_le_right _ _)
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, sub_zero, abs_lt]; dsimp [a₁] at hu; exact ⟨by linarith [hu.1], by linarith⟩
      · rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · by_cases hu1 : 1 < u
      · apply hball₁
        rw [Metric.mem_ball, Prod.dist_eq]
        have h1 : δ_end ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : ε₁ ≤ δ_end := (min_le_right _ _).trans (min_le_right _ _)
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, abs_lt]; dsimp [b₁] at hu; exact ⟨by linarith, by linarith [hu.2]⟩
        · rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · have h2 : ε₁ ≤ δ_tube := (min_le_right _ _).trans (min_le_left _ _)
        exact htube u ⟨by linarith, by linarith⟩ v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  let α : ℝ × ℝ → M := fun z => GeodesicFlow.exponential D hreg (Lift z)
  have hα_sm : ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁) :=
    (GeodesicFlow.exponential_smooth D hreg).comp
      (hLift_sm.mono fun z hz => (hU_sub_Ω hz).1) fun z hz => (hU_sub_Ω hz).2
  have hα_center : ∀ u ∈ Ioo a₁ b₁, α (u, 0) = η u := by
    intro u hu
    have huJ : u ∈ Ioo a b := ⟨ha_lt_a₁.trans hu.1, hu.2.trans hb₁_lt_b⟩
    change GeodesicFlow.exponential D hreg
      (TotalSpace.mk' E (η u) (show TangentSpace I₀ (η u) from wVec u 0)) = η u
    rw [hwVec_zero u huJ]
    exact (GeodesicFlow.exponential_zero_and_derivative D hreg (η u)).1
  have hα_ends : ∀ v ∈ Ioo (-ε₁) ε₁, α (0, v) = γ₀ v ∧ α (1, v) = γ₁ v := by
    intro v hv
    have hv₀ : v ∈ Ioo (-ε₀') ε₀' := by
      have : ε₁ ≤ ε₀' := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hv₁ : v ∈ Ioo (-ε₁') ε₁' := by
      have : ε₁ ≤ ε₁' := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    constructor
    · change GeodesicFlow.exponential D hreg
        (TotalSpace.mk' E (η 0) (show TangentSpace I₀ (η 0) from wVec 0 v)) = γ₀ v
      have hw0v : wVec 0 v = w₀ v := by
        have hid : vP₀ 0 (w₀ v) = w₀ v := by
          change (P₀ 0 (w₀ v) : E) = w₀ v
          dsimp only [P₀]
          rw [MGHD.parallelTransport_self]
        dsimp only [wVec]
        rw [hh0, hid]
        simp
      rw [hw0v]
      exact (hw₀_exp v hv₀).2
    · change GeodesicFlow.exponential D hreg
        (TotalSpace.mk' E (η 1) (show TangentSpace I₀ (η 1) from wVec 1 v)) = γ₁ v
      have hw1v : wVec 1 v = w₁ v := by
        have hid : vP₁ 1 (w₁ v) = w₁ v := by
          change (P₁ 1 (w₁ v) : E) = w₁ v
          dsimp only [P₁]
          rw [MGHD.parallelTransport_self]
        dsimp only [wVec]
        rw [hh1, hid]
        simp
      rw [hw1v]
      exact (hw₁_exp v hv₁).2
  -- Compute `V u` and `A u` at each `u ∈ Ioo a₁ b₁` using `exp_curve_velocity_and_alongRate_zero`
  have hVA : ∀ u ∈ Ioo a₁ b₁,
      (Jacobi.variationField (E := E) α u : E) =
        (1 - u) • (P₀ u (hγ₀_0 ▸ curveVelocity (I := I₀) γ₀ 0) : E) +
        u • (P₁ u (hγ₁_0 ▸ curveVelocity (I := I₀) γ₁ 0) : E) ∧
      (Jacobi.alongRate D (fun v => α (u, v)) (curveVelocity (I := I₀) (fun v => α (u, v))) 0 : E) =
        (1 - u) • (P₀ u (hγ₀_0 ▸ Jacobi.alongRate D γ₀ (curveVelocity (I := I₀) γ₀) 0) : E) +
        u • (P₁ u (hγ₁_0 ▸ Jacobi.alongRate D γ₁ (curveVelocity (I := I₀) γ₁) 0) : E) +
        h u • (P₀ u L₀ : E) := by
    intro u hu
    have huJ : u ∈ Ioo a b := ⟨ha_lt_a₁.trans hu.1, hu.2.trans hb₁_lt_b⟩
    let L_P₀ : E →L[ℝ] E :=
      (MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J huJ).toLinearMap.toContinuousLinearMap
    let L_P₁ : E →L[ℝ] E :=
      (MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J huJ).toLinearMap.toContinuousLinearMap
    have hw_eq : wVec u =
        fun v => (1 - u) • L_P₀ (w₀ v) + u • L_P₁ (w₁ v) + (v ^ 2 / 2 * h u) • vL u := rfl
    have h0_ε₀' : (0 : ℝ) ∈ Ioo (-ε₀') ε₀' := ⟨by linarith, by linarith⟩
    have h0_ε₁' : (0 : ℝ) ∈ Ioo (-ε₁') ε₁' := ⟨by linarith, by linarith⟩
    have hw₀_on₂ : ContDiffOn ℝ ∞ w₀ (Ioo (-ε₂) ε₂) :=
      hw₀_sm.mono fun v hv =>
        ⟨by linarith [hv.1, min_le_left ε₀' ε₁'], by linarith [hv.2, min_le_left ε₀' ε₁']⟩
    have hw₁_on₂ : ContDiffOn ℝ ∞ w₁ (Ioo (-ε₂) ε₂) :=
      hw₁_sm.mono fun v hv =>
        ⟨by linarith [hv.1, min_le_right ε₀' ε₁'], by linarith [hv.2, min_le_right ε₀' ε₁']⟩
    have hw_u_sm : ContDiffOn ℝ ∞ (wVec u) (Ioo (-ε₂) ε₂) := by
      rw [hw_eq]
      refine (((L_P₀.contDiff.comp_contDiffOn hw₀_on₂).const_smul (1 - u)).add
        ((L_P₁.contDiff.comp_contDiffOn hw₁_on₂).const_smul u)).add
        ((((contDiff_id.pow 2).div_const 2).contDiffOn.mul contDiffOn_const).smul contDiffOn_const)
    obtain ⟨_, _, hσ_vel, hσ_acc⟩ :=
      exp_curve_velocity_and_alongRate_zero (G := G) D hmet htor hreg (η u) hε₂_pos hw_u_sm
        (hwVec_zero u huJ)
    -- Relate `variationField α u` to `curveVelocity (fun v => α (u, v)) 0`
    have hvar_eq_vel : (Jacobi.variationField (E := E) α u : E) =
        (curveVelocity (I := I₀) (fun v => α (u, v)) 0 : E) := by
      have hα_at : ContMDiffAt I₂ I₀ ∞ α (u, 0) :=
        hα_sm.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu, by linarith, by linarith⟩)
      have hline : HasDerivAt (fun v : ℝ => (u, v)) ((0 : ℝ), (1 : ℝ)) 0 :=
        hasDerivAt_snd_line u 0
      unfold curveVelocity Jacobi.variationField
      have e := mfderiv_comp (0 : ℝ) (hα_at.mdifferentiableAt (by simp))
        hline.differentiableAt.mdifferentiableAt
      change _ = (mfderiv 𝓘(ℝ, ℝ) I₀ (α ∘ fun v => (u, v)) 0 (1 : ℝ) : E)
      rw [e, mfderiv_eq_fderiv, hline.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      rfl
    -- Compute `deriv (wVec u)` on `Ioo (-ε₂) ε₂`
    have hquad_d1 : ∀ v : ℝ, HasDerivAt (fun s : ℝ => (s ^ 2 / 2 * h u) • vL u)
        ((v * h u) • vL u) v := by
      intro v
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * h u) (v * h u) v := by
        convert (((hasDerivAt_pow 2 v).div_const 2).mul_const (h u)) using 1
        ring
      simpa using h1.smul_const (vL u)
    have hdw_ev : deriv (wVec u) =ᶠ[𝓝 (0 : ℝ)]
        fun v => (1 - u) • L_P₀ (deriv w₀ v) + u • L_P₁ (deriv w₁ v) +
          (v * h u) • vL u := by
      have h0_ε₂ : (0 : ℝ) ∈ Ioo (-ε₂) ε₂ := ⟨by linarith, by linarith⟩
      filter_upwards [isOpen_Ioo.mem_nhds h0_ε₂] with v hv
      have hv₀ : v ∈ Ioo (-ε₀') ε₀' :=
        ⟨by linarith [hv.1, min_le_left ε₀' ε₁'], by linarith [hv.2, min_le_left ε₀' ε₁']⟩
      have hv₁ : v ∈ Ioo (-ε₁') ε₁' :=
        ⟨by linarith [hv.1, min_le_right ε₀' ε₁'], by linarith [hv.2, min_le_right ε₀' ε₁']⟩
      have hd₀ : HasDerivAt w₀ (deriv w₀ v) v :=
        ((hw₀_sm.contDiffAt (isOpen_Ioo.mem_nhds hv₀)).differentiableAt (by simp)).hasDerivAt
      have hd₁ : HasDerivAt w₁ (deriv w₁ v) v :=
        ((hw₁_sm.contDiffAt (isOpen_Ioo.mem_nhds hv₁)).differentiableAt (by simp)).hasDerivAt
      have htot := (((L_P₀.hasFDerivAt.comp_hasDerivAt v hd₀).const_smul (1 - u)).add
        ((L_P₁.hasFDerivAt.comp_hasDerivAt v hd₁).const_smul u)).add (hquad_d1 v)
      exact htot.deriv
    have hdw_0 : deriv (wVec u) 0 =
        (1 - u) • L_P₀ (deriv w₀ 0) + u • L_P₁ (deriv w₁ 0) := by
      have h0 := hdw_ev.self_of_nhds
      simpa using h0
    have hddw_0 : deriv (deriv (wVec u)) 0 =
        (1 - u) • L_P₀ (deriv (deriv w₀) 0) + u • L_P₁ (deriv (deriv w₁) 0) +
          h u • vL u := by
      rw [hdw_ev.deriv_eq]
      have hd₀' : HasDerivAt (deriv w₀) (deriv (deriv w₀) 0) 0 :=
        (((hw₀_sm.deriv_of_isOpen isOpen_Ioo (m := (1 : WithTop ℕ∞)) (by simp)).contDiffAt
          (isOpen_Ioo.mem_nhds h0_ε₀')).differentiableAt (by simp)).hasDerivAt
      have hd₁' : HasDerivAt (deriv w₁) (deriv (deriv w₁) 0) 0 :=
        (((hw₁_sm.deriv_of_isOpen isOpen_Ioo (m := (1 : WithTop ℕ∞)) (by simp)).contDiffAt
          (isOpen_Ioo.mem_nhds h0_ε₁')).differentiableAt (by simp)).hasDerivAt
      have hlin_d : HasDerivAt (fun v : ℝ => (v * h u) • vL u) (h u • vL u) 0 := by
        have h1 : HasDerivAt (fun v : ℝ => v * h u) (h u) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (h u)
        simpa using h1.smul_const (vL u)
      have htot := (((L_P₀.hasFDerivAt.comp_hasDerivAt 0 hd₀').const_smul (1 - u)).add
        ((L_P₁.hasFDerivAt.comp_hasDerivAt 0 hd₁').const_smul u)).add hlin_d
      exact htot.deriv
    have hcast0 : ∀ {x : M} (hx : γ₀ 0 = x) (v : TangentSpace I₀ (γ₀ 0)),
        ((hx ▸ v : TangentSpace I₀ x) : E) = (v : E) := by
      rintro _ rfl v; rfl
    have hcast1 : ∀ {x : M} (hx : γ₁ 0 = x) (v : TangentSpace I₀ (γ₁ 0)),
        ((hx ▸ v : TangentSpace I₀ x) : E) = (v : E) := by
      rintro _ rfl v; rfl
    refine ⟨?_, ?_⟩
    · rw [hvar_eq_vel]
      change (curveVelocity (I := I₀)
        (fun v => GeodesicFlow.exponential D hreg
          (TotalSpace.mk' E (η u) (show TangentSpace I₀ (η u) from wVec u v))) 0 : E) = _
      rw [hσ_vel, hdw_0, hw₀_d1, hw₁_d1]
      have he0 : L_P₀ (curveVelocity (I := I₀) γ₀ 0 : E) =
          (P₀ u (hγ₀_0 ▸ curveVelocity (I := I₀) γ₀ 0) : E) :=
        congrArg L_P₀ (hcast0 hγ₀_0 _).symm
      have he1 : L_P₁ (curveVelocity (I := I₀) γ₁ 0 : E) =
          (P₁ u (hγ₁_0 ▸ curveVelocity (I := I₀) γ₁ 0) : E) :=
        congrArg L_P₁ (hcast1 hγ₁_0 _).symm
      rw [he0, he1]
    · change (Jacobi.alongRate D
        (fun v => GeodesicFlow.exponential D hreg
          (TotalSpace.mk' E (η u) (show TangentSpace I₀ (η u) from wVec u v))) _ 0 : E) = _
      rw [hσ_acc, hddw_0, hw₀_d2, hw₁_d2]
      have he0 : L_P₀ (Jacobi.alongRate D γ₀ (curveVelocity (I := I₀) γ₀) 0 : E) =
          (P₀ u (hγ₀_0 ▸ Jacobi.alongRate D γ₀ (curveVelocity (I := I₀) γ₀) 0) : E) :=
        congrArg L_P₀ (hcast0 hγ₀_0 _).symm
      have he1 : L_P₁ (Jacobi.alongRate D γ₁ (curveVelocity (I := I₀) γ₁) 0 : E) =
          (P₁ u (hγ₁_0 ▸ Jacobi.alongRate D γ₁ (curveVelocity (I := I₀) γ₁) 0) : E) :=
        congrArg L_P₁ (hcast1 hγ₁_0 _).symm
      rw [he0, he1]
  exact ⟨a₁, b₁, ε₁, α, ha_lt_a₁, ha₁_lt_0, h1_lt_b₁, hb₁_lt_b, hε₁_pos,
    (min_le_left _ _).trans hε₂_le₀, hα_sm, hα_center, hα_ends,
    fun u hu => (hVA u hu).1, fun u hu => (hVA u hu).2⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Continuity of `(u, v) ↦ G.form (α (u, v)) (T.field (α (u, v))) (∂_u α (u, v))` on `U`. -/
private theorem continuousOn_timeOrient_pairing
    {G : LorentzianMetric I₀ M} (T : TimeOrientation G)
    {α : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (oU : IsOpen U)
    (hα : ContMDiffOn I₂ I₀ ∞ α U) :
    ContinuousOn
      (fun z : ℝ × ℝ =>
        G.form (α z) (T.field (α z)) (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hα_c : Continuous (fun z : U => α z.1) :=
    continuousOn_iff_continuous_domRestrict.mp hα.continuousOn
  have hT_c : Continuous (fun z : U => TotalSpace.mk' E (α z.1) (T.field (α z.1))) :=
    T.continuous.comp hα_c
  have hV_sm : ContMDiffOn I₂ I₁ ∞ (Jacobi.timeLift (E := E) α) U := fun z hz =>
    (Jacobi.timeLift_smoothAt α z (hα.contMDiffAt (oU.mem_nhds hz))).contMDiffWithinAt
  have hV_c : Continuous (fun z : U =>
      TotalSpace.mk' E (α z.1) (curveVelocity (I := I₀) (fun r => α (r, z.1.2)) z.1.1)) := by
    have hc1 : Continuous (fun z : U => Jacobi.timeLift (E := E) α z.1) :=
      continuousOn_iff_continuous_domRestrict.mp hV_sm.continuousOn
    have heq : (fun z : U =>
        TotalSpace.mk' E (α z.1) (curveVelocity (I := I₀) (fun r => α (r, z.1.2)) z.1.1)) =
        fun z : U => Jacobi.timeLift (E := E) α z.1 := by
      funext z
      exact (Jacobi.timeLift_eq α z.1.1 z.1.2 (hα.contMDiffAt (oU.mem_nhds z.2))).symm
    rw [heq]
    have htop_eq :
        (by infer_instance : TopologicalSpace TM) =
        (by infer_instance : TopologicalSpace (TotalSpace E (TangentSpace I₀ : M → Type _))) := rfl
    exact hc1
  exact G.toPseudoRiemannianMetric.continuous_pair hα_c hT_c hV_c

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Given a smooth 2-parameter family `α` on `Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁` (`a₁ < 0`, `1 < b₁`,
`0 < ε₁`) whose `v = 0` slice is null (`F (u, 0) = 0`) and future-directed (`G(T, ∂_u α) < 0` on
`Icc 0 1`), if `(∂_v F)(u, 0) < 0` for all `u ∈ Icc 0 1`, then for small `v > 0` the slice
`u ↦ α (u, v)` is future timelike, yielding `T.Chronological (α (0, v)) (α (1, v))`. -/
private theorem exists_chronological_of_neg_first_deriv
    {G : LorentzianMetric I₀ M} (T : TimeOrientation G)
    {α : ℝ × ℝ → M} {a₁ b₁ ε₁ : ℝ}
    (ha₁ : a₁ < 0) (hb₁ : 1 < b₁) (hε₁ : 0 < ε₁)
    (hα : ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁))
    {F : ℝ × ℝ → ℝ}
    (hF_def : ∀ z, F z = G.form (α z)
      (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
      (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1))
    (hF_sm : ContDiffOn ℝ ∞ F (Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁))
    (hF0 : ∀ u ∈ Icc (0 : ℝ) 1, F (u, 0) = 0)
    (hT0 : ∀ u ∈ Icc (0 : ℝ) 1,
      G.form (α (u, 0)) (T.field (α (u, 0)))
        (curveVelocity (I := I₀) (fun r => α (r, 0)) u) < 0)
    (hdF0 : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun v => F (u, v)) 0 < 0) :
    ∃ v ∈ Ioo (0 : ℝ) ε₁, T.Chronological (α (0, v)) (α (1, v)) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁
  have oU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let Fv : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (0, 1)
  have hFv_sm : ContDiffOn ℝ ∞ Fv U :=
    (hF_sm.fderiv_of_isOpen oU (by simp)).clm_apply contDiffOn_const
  have hFv_eq_deriv : ∀ z ∈ U, deriv (fun v => F (z.1, v)) z.2 = Fv z := by
    intro z hz
    have hd : HasDerivAt (fun v => F (z.1, v)) (Fv z) z.2 :=
      ((hF_sm.contDiffAt (oU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    exact hd.deriv
  let Tf : ℝ × ℝ → ℝ := fun z =>
    G.form (α z) (T.field (α z)) (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
  have hTf_cont : ContinuousOn Tf U := continuousOn_timeOrient_pairing T oU hα
  let W : Set (ℝ × ℝ) := {z ∈ U | Fv z < 0} ∩ {z ∈ U | Tf z < 0}
  have oW : IsOpen W :=
    (hFv_sm.continuousOn.isOpen_inter_preimage oU isOpen_Iio).inter
      (hTf_cont.isOpen_inter_preimage oU isOpen_Iio)
  have hIcc_W : ∀ u ∈ Icc (0 : ℝ) 1, (u, (0 : ℝ)) ∈ W := by
    intro u hu
    have huU : (u, (0 : ℝ)) ∈ U :=
      ⟨⟨ha₁.trans_le hu.1, hu.2.trans_lt hb₁⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨⟨huU, ?_⟩, ⟨huU, hT0 u hu⟩⟩
    rw [← hFv_eq_deriv (u, 0) huU]
    exact hdF0 u hu
  obtain ⟨δ, hδ, htube⟩ := exists_pos_forall_Icc_of_isOpen oW hIcc_W
  let v := min (ε₁ / 2) (δ / 2)
  have hv_pos : 0 < v := lt_min (half_pos hε₁) (half_pos hδ)
  have hv_lt : v < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  refine ⟨v, ⟨hv_pos, hv_lt⟩, ?_⟩
  let c : SmoothCurvePiece I₀ (α (0, v)) (α (1, v)) :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := fun u => α (u, v)
      start_eq := rfl
      finish_eq := rfl
      smooth := fun u hu => by
        have huvU : (u, v) ∈ U :=
          ⟨⟨ha₁.trans_le hu.1, hu.2.trans_lt hb₁⟩, ⟨by linarith, hv_lt⟩⟩
        exact (hα.contMDiffAt (oU.mem_nhds huvU)).comp u
          (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt }
  have htl : c.IsFutureTimelike T := by
    refine ⟨fun u hu => (c.smooth u hu).contMDiffWithinAt, fun u hu => ?_⟩
    have hv_δ : v < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have huvW : (u, v) ∈ W := htube u hu v ⟨by linarith, hv_δ⟩
    refine ⟨?_, huvW.2.2⟩
    change G.form (α (u, v)) (curveVelocity (I := I₀) (fun r => α (r, v)) u)
      (curveVelocity (I := I₀) (fun r => α (r, v)) u) < 0
    rw [← hF_def (u, v)]
    have hsub : ∀ s ∈ Icc (0 : ℝ) v, (u, s) ∈ W := fun s hs =>
      htube u hu s ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv_δ⟩
    have hdiff : ∀ s ∈ Icc (0 : ℝ) v, HasDerivAt (fun t => F (u, t)) (Fv (u, s)) s := fun s hs =>
      ((hF_sm.contDiffAt (oU.mem_nhds (hsub s hs).1.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => F (u, t)) (fun t => Fv (u, t))
      hv_pos (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => hdiff t (Ioo_subset_Icc_self ht))
    rw [hF0 u hu, sub_zero, sub_zero, eq_div_iff hv_pos.ne'] at hslope
    have hFv_neg : Fv (u, s) < 0 := (hsub s (Ioo_subset_Icc_self hs)).1.2
    nlinarith
  exact TimeOrientation.TimelikePiece.chronological ⟨c, htl⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Second-order analog of `exists_chronological_of_neg_first_deriv`: when `F (u, 0) = 0`,
`(∂_v F)(u, 0) = 0`, and `(∂²_v F)(u, 0) < 0` on `Icc 0 1`, small `v > 0` yields a future
timelike curve from `α (0, v)` to `α (1, v)`. -/
private theorem exists_chronological_of_neg_second_deriv
    {G : LorentzianMetric I₀ M} (T : TimeOrientation G)
    {α : ℝ × ℝ → M} {a₁ b₁ ε₁ : ℝ}
    (ha₁ : a₁ < 0) (hb₁ : 1 < b₁) (hε₁ : 0 < ε₁)
    (hα : ContMDiffOn I₂ I₀ ∞ α (Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁))
    {F : ℝ × ℝ → ℝ}
    (hF_def : ∀ z, F z = G.form (α z)
      (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
      (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1))
    (hF_sm : ContDiffOn ℝ ∞ F (Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁))
    (hF0 : ∀ u ∈ Icc (0 : ℝ) 1, F (u, 0) = 0)
    (hT0 : ∀ u ∈ Icc (0 : ℝ) 1,
      G.form (α (u, 0)) (T.field (α (u, 0)))
        (curveVelocity (I := I₀) (fun r => α (r, 0)) u) < 0)
    (hdF0 : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun v => F (u, v)) 0 = 0)
    (hddF0 : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun v => deriv (fun s => F (u, s)) v) 0 < 0) :
    ∃ v ∈ Ioo (0 : ℝ) ε₁, T.Chronological (α (0, v)) (α (1, v)) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo (-ε₁) ε₁
  have oU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let Fv : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (0, 1)
  have hFv_sm : ContDiffOn ℝ ∞ Fv U :=
    (hF_sm.fderiv_of_isOpen oU (by simp)).clm_apply contDiffOn_const
  let Fvv : ℝ × ℝ → ℝ := fun z => fderiv ℝ Fv z (0, 1)
  have hFvv_sm : ContDiffOn ℝ ∞ Fvv U :=
    (hFv_sm.fderiv_of_isOpen oU (by simp)).clm_apply contDiffOn_const
  have hFv_has : ∀ z ∈ U, HasDerivAt (fun v => F (z.1, v)) (Fv z) z.2 := fun z hz => by
    have hline : HasDerivAt (fun v : ℝ => (z.1, v)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have hf : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hF_sm.contDiffAt (oU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact hf.comp_hasDerivAt z.2 hline
  have hFvv_has : ∀ z ∈ U, HasDerivAt (fun v => Fv (z.1, v)) (Fvv z) z.2 := fun z hz => by
    have hline : HasDerivAt (fun v : ℝ => (z.1, v)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have hf : HasFDerivAt Fv (fderiv ℝ Fv z) z :=
      ((hFv_sm.contDiffAt (oU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact hf.comp_hasDerivAt z.2 hline
  let Tf : ℝ × ℝ → ℝ := fun z =>
    G.form (α z) (T.field (α z)) (curveVelocity (I := I₀) (fun r => α (r, z.2)) z.1)
  have hTf_cont : ContinuousOn Tf U := continuousOn_timeOrient_pairing T oU hα
  let W : Set (ℝ × ℝ) := {z ∈ U | Fvv z < 0} ∩ {z ∈ U | Tf z < 0}
  have oW : IsOpen W :=
    (hFvv_sm.continuousOn.isOpen_inter_preimage oU isOpen_Iio).inter
      (hTf_cont.isOpen_inter_preimage oU isOpen_Iio)
  have hIcc_W : ∀ u ∈ Icc (0 : ℝ) 1, (u, (0 : ℝ)) ∈ W := by
    intro u hu
    have huU : (u, (0 : ℝ)) ∈ U :=
      ⟨⟨ha₁.trans_le hu.1, hu.2.trans_lt hb₁⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨⟨huU, ?_⟩, ⟨huU, hT0 u hu⟩⟩
    have hev : (fun v => deriv (fun s => F (u, s)) v) =ᶠ[𝓝 (0 : ℝ)] fun v => Fv (u, v) := by
      have ho : IsOpen {v : ℝ | (u, v) ∈ U} := oU.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [ho.mem_nhds huU] with v hv
      exact (hFv_has (u, v) hv).deriv
    have hd2 : deriv (fun v => deriv (fun s => F (u, s)) v) 0 = Fvv (u, 0) := by
      rw [hev.deriv_eq]
      exact (hFvv_has (u, 0) huU).deriv
    rw [← hd2]
    exact hddF0 u hu
  obtain ⟨δ, hδ, htube⟩ := exists_pos_forall_Icc_of_isOpen oW hIcc_W
  let v := min (ε₁ / 2) (δ / 2)
  have hv_pos : 0 < v := lt_min (half_pos hε₁) (half_pos hδ)
  have hv_lt : v < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  refine ⟨v, ⟨hv_pos, hv_lt⟩, ?_⟩
  let c : SmoothCurvePiece I₀ (α (0, v)) (α (1, v)) :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := fun u => α (u, v)
      start_eq := rfl
      finish_eq := rfl
      smooth := fun u hu => by
        have huvU : (u, v) ∈ U :=
          ⟨⟨ha₁.trans_le hu.1, hu.2.trans_lt hb₁⟩, ⟨by linarith, hv_lt⟩⟩
        exact (hα.contMDiffAt (oU.mem_nhds huvU)).comp u
          (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt }
  have htl : c.IsFutureTimelike T := by
    refine ⟨fun u hu => (c.smooth u hu).contMDiffWithinAt, fun u hu => ?_⟩
    have hv_δ : v < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have huvW : (u, v) ∈ W := htube u hu v ⟨by linarith, hv_δ⟩
    refine ⟨?_, huvW.2.2⟩
    change G.form (α (u, v)) (curveVelocity (I := I₀) (fun r => α (r, v)) u)
      (curveVelocity (I := I₀) (fun r => α (r, v)) u) < 0
    rw [← hF_def (u, v)]
    have hsub : ∀ s ∈ Icc (0 : ℝ) v, (u, s) ∈ W := fun s hs =>
      htube u hu s ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv_δ⟩
    obtain ⟨s₁, hs₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (fun t => F (u, t)) (fun t => Fv (u, t))
      hv_pos (fun t ht => (hFv_has (u, t) (hsub t ht).1.1).continuousAt.continuousWithinAt)
      (fun t ht => hFv_has (u, t) (hsub t (Ioo_subset_Icc_self ht)).1.1)
    rw [hF0 u hu, sub_zero, sub_zero, eq_div_iff hv_pos.ne'] at hslope₁
    have hs₁_pos : 0 < s₁ := hs₁.1
    have hFv0 : Fv (u, 0) = 0 := by
      rw [← (hFv_has (u, 0) (hIcc_W u hu).1.1).deriv]
      exact hdF0 u hu
    obtain ⟨s₂, hs₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (fun t => Fv (u, t))
      (fun t => Fvv (u, t)) hs₁_pos
      (fun t ht => (hFvv_has (u, t) (hsub t ⟨ht.1, ht.2.trans hs₁.2.le⟩).1.1).continuousAt.continuousWithinAt)
      (fun t ht => hFvv_has (u, t) (hsub t ⟨ht.1.le, ht.2.le.trans hs₁.2.le⟩).1.1)
    rw [hFv0, sub_zero, sub_zero, eq_div_iff hs₁_pos.ne'] at hslope₂
    have hFvv_neg : Fvv (u, s₂) < 0 :=
      (hsub s₂ ⟨hs₂.1.le, hs₂.2.le.trans hs₁.2.le⟩).1.2
    have hFv_s₁_neg : Fv (u, s₁) < 0 := by
      rw [← hslope₂]
      exact mul_neg_of_neg_of_pos hFvv_neg hs₁_pos
    rw [← hslope₁]
    exact mul_neg_of_neg_of_pos hFv_s₁_neg hv_pos
  exact TimeOrientation.TimelikePiece.chronological ⟨c, htl⟩

omit [T2Space M] in
/-- Helper: parallel transport of the geodesic velocity along `η` equals `curveVelocity η`. -/
private theorem parallelTransport_geodesic_velocity
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {a b : ℝ} {η : ℝ → M} (geo : GeodesicExponential.IsGeodesicOn D η (Ioo a b))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) :
    MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 ht₀ (t₁ := t₁)
        (curveVelocity (I := I₀) η t₀) =
      curveVelocity (I := I₀) η t₁ := by
  have hpar : MGHD.IsParallelOn D η (curveVelocity (I := I₀) η) (Ioo a b) :=
    ⟨fun t ht => by
      apply ContMDiffAt.contMDiffWithinAt
      unfold Jacobi.fieldLift
      have h := GeodesicFlow.tangentLift_smoothAt (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds ht))
      rw [modelWithCornersSelf_prod] at h
      exact h,
     fun t ht => Jacobi.alongRate_geodesic_velocity_zero D geo isOpen_Ioo ht⟩
  exact MGHD.parallelTransport_eq_of_isParallelOn D hreg isOpen_Ioo ordConnected_Ioo geo.1 hpar ht₀ ht₁

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem curveVelocity_comp_neg_zero
    {γ : ℝ → M} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ (Ioo (-ε₀) ε₀)) :
    (curveVelocity (I := I₀) (fun v => γ (-v)) 0 : E) =
      -(curveVelocity (I := I₀) γ 0 : E) := by
  let c := chartAt E (γ 0)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (γ 0)
  have hsrc : γ 0 ∈ c.source := mem_chart_source E (γ 0)
  have h0 : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  have hγ0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ 0 := hγ.contMDiffAt (isOpen_Ioo.mem_nhds h0)
  have h0_neg : γ (-0) = γ 0 := by rw [neg_zero]
  have hγ_neg0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ (-0) := by rw [neg_zero]; exact hγ0
  have hrev0 : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ (fun v => γ (-v)) 0 :=
    hγ_neg0.comp 0 contDiff_neg.contMDiff.contMDiffAt
  have hsrc_rev : γ (-0) ∈ c.source := by rw [neg_zero]; exact hsrc
  have hd_rev : HasDerivAt (fun v => c (γ (-v)))
      (GeodesicExponential.chartVelocity c (fun v => γ (-v)) 0) 0 :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hsrc_rev) hrev0
  have hd_γ : HasDerivAt (fun v => c (γ v))
      (GeodesicExponential.chartVelocity c γ 0) 0 :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hsrc) hγ0
  have hd_comp : HasDerivAt (fun v => c (γ (-v)))
      (-GeodesicExponential.chartVelocity c γ 0) 0 := by
    have hf1 : HasFDerivAt (fun v => c (γ v))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (GeodesicExponential.chartVelocity c γ 0)) (-0) := by
      rw [neg_zero]; exact hd_γ.hasFDerivAt
    have hf2 : HasFDerivAt (fun v : ℝ => -v) (-ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).neg
    have hfc : HasFDerivAt (fun v => c (γ (-v)))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (GeodesicExponential.chartVelocity c γ 0)).comp (-ContinuousLinearMap.id ℝ ℝ)) 0 :=
      hf1.comp (0 : ℝ) hf2
    simpa using hfc.hasDerivAt
  have hpush : ∀ {y : M} (hy : y = γ 0) (v : TangentSpace I₀ y),
      mfderiv I₀ I₀ (c : M → E) y v =
        mfderiv I₀ I₀ (c : M → E) (γ 0) ((v : E) : TangentSpace I₀ (γ 0)) := by
    intro y hy v; subst hy; rfl
  have heq_chart : mfderiv I₀ I₀ (c : M → E) (γ 0)
      ((curveVelocity (I := I₀) (fun v => γ (-v)) 0 : E) : TangentSpace I₀ (γ 0)) =
      mfderiv I₀ I₀ (c : M → E) (γ 0) (-curveVelocity (I := I₀) γ 0) := by
    rw [← hpush h0_neg (curveVelocity (I := I₀) (fun v => γ (-v)) 0), map_neg]
    exact hd_rev.unique hd_comp
  exact congrArg (fun u : TangentSpace I₀ (γ 0) => (u : E))
    ((AtlasChart.deriv_invertible c hc hsrc).injective heq_chart)

/-- **First variation at the starting endpoint `p = η 0`**: if no point `γ₀ v` near `p`
chronologically precedes `q = η 1`, then `G(γ₀'(0), η'(0)) = 0`. -/
theorem null_geodesic_first_variation_start
    {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {η : ℝ → M} (geo : GeodesicExponential.IsGeodesicOn D η (Ioo a b))
    {p q : M} (hη0 : η 0 = p) (hη1 : η 1 = q)
    (hnull : ∀ u ∈ Ioo a b,
      G.form (η u) (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u) = 0)
    (hfut : ∀ u ∈ Icc (0 : ℝ) 1,
      G.form (η u) (T.field (η u)) (curveVelocity (I := I₀) η u) < 0)
    {γ₀ : ℝ → M} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₀ (Ioo (-ε₀) ε₀)) (hγ₀_0 : γ₀ 0 = p)
    (hno_chr : ∀ v ∈ Ioo (-ε₀) ε₀, ¬ T.Chronological (γ₀ v) q) :
    G.form p (curveVelocity (I := I₀) γ₀ 0) (curveVelocity (I := I₀) η 0) = 0 := by
  subst hη0; subst hη1
  -- Auxiliary lemma: `G(σ'(0), η'(0)) ≤ 0` for any smooth curve `σ` with `σ 0 = η 0` and no shortcuts
  have hle_zero : ∀ (σ : ℝ → M),
      ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ σ (Ioo (-ε₀) ε₀) → σ 0 = η 0 →
      (∀ v ∈ Ioo (-ε₀) ε₀, ¬ T.Chronological (σ v) (η 1)) →
      G.form (η 0) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 0) ≤ 0 := by
    intro σ hσ hσ0 hno
    by_contra hpos'
    have hpos : 0 < G.form (η 0) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 0) :=
      lt_of_not_ge hpos'
    let γ₁ : ℝ → M := fun _ => η 1
    have hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₁ (Ioo (-ε₀) ε₀) := contMDiff_const.contMDiffOn
    obtain ⟨a₁, b₁, ε₁, α, ha_a₁, ha₁_0, h1_b₁, hb₁_b, hε₁, hε₁_le, hα_sm, hα_c, hα_end, hV_eq, _⟩ :=
      exists_exp_endpoint_variation (G := G) D hmet htor hreg ha hb geo hε₀
        hσ hσ0 hγ₁ rfl (h := fun _ => 0) contDiffOn_const rfl rfl (0 : TangentSpace I₀ (η 0))
    obtain ⟨hF_sm, hV_sm, _, hdF1, _⟩ :=
      surface_metric_first_second_deriv (G := G) D hmet htor hreg hε₁ hα_sm
    let η' := Jacobi.centerCurve α
    have hη'_eq : EqOn η' η (Ioo a₁ b₁) := hα_c
    have h0J : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
    -- Compute `G(D_u V u, k u) = - G(σ'(0), η'(0)) < 0` on `Ioo a₁ b₁`
    have hdF_neg : ∀ u ∈ Icc (0 : ℝ) 1,
        deriv (fun v => G.form (α (u, v))
          (curveVelocity (I := I₀) (fun r => α (r, v)) u)
          (curveVelocity (I := I₀) (fun r => α (r, v)) u)) 0 < 0 := by
      intro u hu
      have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
      rw [hdF1 u hu₁]
      -- Compute `G.form (η' u) (alongRate D η' V u) (curveVelocity η' u)` via derivative of `G(V, k)`
      let V := Jacobi.variationField (E := E) α
      let k' := curveVelocity (I := I₀) η'
      have hη'_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η' (Ioo a₁ b₁) :=
        geo.1.mono (fun s hs => ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩) |>.congr hη'_eq
      have hgeo' : GeodesicExponential.IsGeodesicOn D η' (Ioo a₁ b₁) := by
        refine ⟨hη'_sm, fun c hc t ht hsrc => ?_⟩
        have hcv : GeodesicExponential.chartVelocity c η' =ᶠ[𝓝 t]
            GeodesicExponential.chartVelocity c η := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hev_s : η' =ᶠ[𝓝 s] η := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hη'_eq
          unfold GeodesicExponential.chartVelocity
          rw [hev_s.eq_of_nhds, Jacobi.curveVelocity_congr_germ (E := E) hev_s]
        have hr := geo.2 c hc t ⟨ha_a₁.trans ht.1, ht.2.trans hb₁_b⟩ (by rwa [← hη'_eq ht])
        rw [← hη'_eq ht, ← hcv.self_of_nhds] at hr
        exact hr.congr_of_eventuallyEq hcv
      have hk'_sm : Jacobi.SmoothAt η' k' u := by
        unfold Jacobi.SmoothAt Jacobi.fieldLift
        have h := GeodesicFlow.tangentLift_smoothAt (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁))
        rw [modelWithCornersSelf_prod] at h
        exact h
      have hmd := Jacobi.metric_along_deriv G.toPseudoRiemannianMetric D hmet
        (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁))
        (hV_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁)) hk'_sm
      rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo' isOpen_Ioo hu₁, map_zero, add_zero] at hmd
      have hγ₁_vel0 : curveVelocity (I := I₀) γ₁ 0 = 0 := by
        unfold curveVelocity
        rw [mfderiv_const]; simp
      have hcast0 : ∀ {x : M} (hx : σ 0 = x) (w : TangentSpace I₀ (σ 0)),
          ((hx ▸ w : TangentSpace I₀ x) : E) = (w : E) := by
        intro x hx w; subst hx; rfl
      have hpair_ev : (fun s => G.form (η' s) (V s) (k' s)) =ᶠ[𝓝 u]
          fun s => (1 - s) * G.form (η 0) (curveVelocity (I := I₀) σ 0)
            (curveVelocity (I := I₀) η 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu₁] with s hs
        have hsJ : s ∈ Ioo a b := ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩
        have hev_s : η' =ᶠ[𝓝 s] η := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hη'_eq
        have hk'_eq : (k' s : E) = (curveVelocity (I := I₀) η s : E) :=
          Jacobi.curveVelocity_congr_germ (E := E) hev_s
        have hV_s := hV_eq s hs
        rw [hγ₁_vel0] at hV_s
        have hP₁0 : MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1
            ⟨ha.trans zero_lt_one, hb⟩ (t₁ := s) 0 = 0 :=
          map_zero (MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1
            ⟨ha.trans zero_lt_one, hb⟩ hsJ)
        have hV_s' : (V s : E) =
            (1 - s) • (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := s)
              (hσ0 ▸ curveVelocity (I := I₀) σ 0) : E) := by
          dsimp only [V]
          rw [hV_s]
          change _ + s • (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1
            ⟨ha.trans zero_lt_one, hb⟩ (t₁ := s) 0 : E) = _
          rw [hP₁0, smul_zero, add_zero]
        have hpt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ : TangentSpace I₀ x₁) (v₁ : TangentSpace I₀ x₁)
            (u₂ : TangentSpace I₀ x₂) (v₂ : TangentSpace I₀ x₂),
            (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) →
            G.form x₁ u₁ v₁ = G.form x₂ u₂ v₂ := by
          rintro _ _ rfl u₁ v₁ u₂ v₂ rfl rfl; rfl
        rw [hpt (hη'_eq hs) (V s) (k' s)
          ((1 - s) • MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := s)
            (hσ0 ▸ curveVelocity (I := I₀) σ 0))
          (curveVelocity (I := I₀) η s) hV_s' hk'_eq]
        rw [map_smul, smul_apply, smul_eq_mul,
          ← parallelTransport_geodesic_velocity D hreg geo h0J hsJ,
          MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
            ordConnected_Ioo geo.1 h0J hsJ]
        congr 1
        have heq0 : (hσ0 ▸ curveVelocity (I := I₀) σ 0 : TangentSpace I₀ (η 0)) =
            (curveVelocity (I := I₀) σ 0 : E) := hcast0 hσ0 _
        rw [heq0]
      have hd_lin : HasDerivAt
          (fun s => (1 - s) * G.form (η 0) (curveVelocity (I := I₀) σ 0)
            (curveVelocity (I := I₀) η 0))
          (-G.form (η 0) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 0)) u := by
        simpa using (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const
          (G.form (η 0) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 0)))
      have heq_rate : G.form (η' u) (Jacobi.alongRate D η' V u) (k' u) =
          -G.form (η 0) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 0) :=
        hmd.unique (hd_lin.congr_of_eventuallyEq hpair_ev)
      rw [heq_rate]
      linarith
    -- Check `F (u, 0) = 0` and `G(T, ∂_u α (u, 0)) < 0` on `Icc 0 1`
    have hvel_center : ∀ u ∈ Ioo a₁ b₁,
        (curveVelocity (I := I₀) (fun r => α (r, 0)) u : E) =
          (curveVelocity (I := I₀) η u : E) := fun u hu =>
      Jacobi.curveVelocity_congr_germ (E := E)
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) hα_c)
    have hpt_eq : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ v₁ : TangentSpace I₀ x₁)
        (u₂ v₂ : TangentSpace I₀ x₂),
        (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) → G.form x₁ u₁ v₁ = G.form x₂ u₂ v₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl; rfl
    obtain ⟨v, hv, hchr⟩ := exists_chronological_of_neg_first_deriv T ha₁_0 h1_b₁ hε₁ hα_sm
      (fun _ => rfl) hF_sm
      (fun u hu => by
        have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
        rw [hpt_eq (hα_c u hu₁) _ _ (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u)
          (hvel_center u hu₁) (hvel_center u hu₁)]
        exact hnull u ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩)
      (fun u hu => by
        have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
        have hT_eq : (T.field (α (u, 0)) : E) = (T.field (η u) : E) := by rw [hα_c u hu₁]
        rw [hpt_eq (hα_c u hu₁) _ _ (T.field (η u)) (curveVelocity (I := I₀) η u)
          hT_eq (hvel_center u hu₁)]
        exact hfut u hu)
      hdF_neg
    have hv_in : v ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [hv.1], hv.2⟩
    rw [(hα_end v hv_in).1, (hα_end v hv_in).2] at hchr
    exact hno v ⟨by linarith [hv.1], hv.2.trans_le hε₁_le⟩ hchr
  -- Apply `hle_zero` to `γ₀` and to `v ↦ γ₀ (-v)`
  have h1 : G.form (η 0) (curveVelocity (I := I₀) γ₀ 0) (curveVelocity (I := I₀) η 0) ≤ 0 :=
    hle_zero γ₀ hγ₀ hγ₀_0 hno_chr
  let γ₀_rev : ℝ → M := fun v => γ₀ (-v)
  have hrev_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₀_rev (Ioo (-ε₀) ε₀) :=
    hγ₀.comp contDiff_neg.contMDiff.contMDiffOn fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hrev_0 : γ₀_rev 0 = η 0 := by simp [γ₀_rev, hγ₀_0]
  have hrev_vel : (curveVelocity (I := I₀) γ₀_rev 0 : E) =
      -(curveVelocity (I := I₀) γ₀ 0 : E) :=
    curveVelocity_comp_neg_zero hε₀ hγ₀
  have h2 := hle_zero γ₀_rev hrev_sm hrev_0
    (fun v hv => hno_chr (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
  have h2' : G.form (η 0) (-(curveVelocity (I := I₀) γ₀ 0 : TangentSpace I₀ (η 0)))
      (curveVelocity (I := I₀) η 0) ≤ 0 := by
    have heq_v : (curveVelocity (I := I₀) γ₀_rev 0 : TangentSpace I₀ (η 0)) =
        -(curveVelocity (I := I₀) γ₀ 0 : TangentSpace I₀ (η 0)) := hrev_vel
    simpa only [heq_v] using h2
  rw [map_neg, neg_apply] at h2'
  linarith

/-- **First variation at the finishing endpoint `q = η 1`**: if `p = η 0` chronologically precedes
no point `γ₁ v` near `q`, then `G(γ₁'(0), η'(1)) = 0`. -/
theorem null_geodesic_first_variation_finish
    {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {η : ℝ → M} (geo : GeodesicExponential.IsGeodesicOn D η (Ioo a b))
    {p q : M} (hη0 : η 0 = p) (hη1 : η 1 = q)
    (hnull : ∀ u ∈ Ioo a b,
      G.form (η u) (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u) = 0)
    (hfut : ∀ u ∈ Icc (0 : ℝ) 1,
      G.form (η u) (T.field (η u)) (curveVelocity (I := I₀) η u) < 0)
    {γ₁ : ℝ → M} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₁ (Ioo (-ε₀) ε₀)) (hγ₁_0 : γ₁ 0 = q)
    (hno_chr : ∀ v ∈ Ioo (-ε₀) ε₀, ¬ T.Chronological p (γ₁ v)) :
    G.form q (curveVelocity (I := I₀) γ₁ 0) (curveVelocity (I := I₀) η 1) = 0 := by
  subst hη0; subst hη1
  have hge_zero : ∀ (σ : ℝ → M),
      ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ σ (Ioo (-ε₀) ε₀) → σ 0 = η 1 →
      (∀ v ∈ Ioo (-ε₀) ε₀, ¬ T.Chronological (η 0) (σ v)) →
      0 ≤ G.form (η 1) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 1) := by
    intro σ hσ hσ1 hno
    by_contra hneg'
    have hneg : G.form (η 1) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 1) < 0 :=
      lt_of_not_ge hneg'
    let γ₀ : ℝ → M := fun _ => η 0
    have hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₀ (Ioo (-ε₀) ε₀) := contMDiff_const.contMDiffOn
    obtain ⟨a₁, b₁, ε₁, α, ha_a₁, ha₁_0, h1_b₁, hb₁_b, hε₁, hε₁_le, hα_sm, hα_c, hα_end, hV_eq, _⟩ :=
      exists_exp_endpoint_variation (G := G) D hmet htor hreg ha hb geo hε₀
        hγ₀ rfl hσ hσ1 (h := fun _ => 0) contDiffOn_const rfl rfl (0 : TangentSpace I₀ (η 0))
    obtain ⟨hF_sm, hV_sm, _, hdF1, _⟩ :=
      surface_metric_first_second_deriv (G := G) D hmet htor hreg hε₁ hα_sm
    let η' := Jacobi.centerCurve α
    have hη'_eq : EqOn η' η (Ioo a₁ b₁) := hα_c
    have h0J : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
    have h1J : (1 : ℝ) ∈ Ioo a b := ⟨ha.trans zero_lt_one, hb⟩
    have hdF_neg : ∀ u ∈ Icc (0 : ℝ) 1,
        deriv (fun v => G.form (α (u, v))
          (curveVelocity (I := I₀) (fun r => α (r, v)) u)
          (curveVelocity (I := I₀) (fun r => α (r, v)) u)) 0 < 0 := by
      intro u hu
      have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
      rw [hdF1 u hu₁]
      let V := Jacobi.variationField (E := E) α
      let k' := curveVelocity (I := I₀) η'
      have hη'_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η' (Ioo a₁ b₁) :=
        geo.1.mono (fun s hs => ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩) |>.congr hη'_eq
      have hgeo' : GeodesicExponential.IsGeodesicOn D η' (Ioo a₁ b₁) := by
        refine ⟨hη'_sm, fun c hc t ht hsrc => ?_⟩
        have hcv : GeodesicExponential.chartVelocity c η' =ᶠ[𝓝 t]
            GeodesicExponential.chartVelocity c η := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hev_s : η' =ᶠ[𝓝 s] η := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hη'_eq
          unfold GeodesicExponential.chartVelocity
          rw [hev_s.eq_of_nhds, Jacobi.curveVelocity_congr_germ (E := E) hev_s]
        have hr := geo.2 c hc t ⟨ha_a₁.trans ht.1, ht.2.trans hb₁_b⟩ (by rwa [← hη'_eq ht])
        rw [← hη'_eq ht, ← hcv.self_of_nhds] at hr
        exact hr.congr_of_eventuallyEq hcv
      have hk'_sm : Jacobi.SmoothAt η' k' u := by
        unfold Jacobi.SmoothAt Jacobi.fieldLift
        have h := GeodesicFlow.tangentLift_smoothAt (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁))
        rw [modelWithCornersSelf_prod] at h
        exact h
      have hmd := Jacobi.metric_along_deriv G.toPseudoRiemannianMetric D hmet
        (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁))
        (hV_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁)) hk'_sm
      rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo' isOpen_Ioo hu₁, map_zero, add_zero] at hmd
      have hγ₀_vel0 : curveVelocity (I := I₀) γ₀ 0 = 0 := by
        unfold curveVelocity; rw [mfderiv_const]; simp
      have hpt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ v₁ : TangentSpace I₀ x₁)
          (u₂ v₂ : TangentSpace I₀ x₂),
          (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) → G.form x₁ u₁ v₁ = G.form x₂ u₂ v₂ := by
        rintro _ _ rfl _ _ _ _ rfl rfl; rfl
      have hcast1 : ∀ {x : M} (hx : σ 0 = x) (w : TangentSpace I₀ (σ 0)),
          ((hx ▸ w : TangentSpace I₀ x) : E) = (w : E) := by
        intro x hx w; subst hx; rfl
      have hpair_ev : (fun s => G.form (η' s) (V s) (k' s)) =ᶠ[𝓝 u]
          fun s => s * G.form (η 1) (curveVelocity (I := I₀) σ 0)
            (curveVelocity (I := I₀) η 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu₁] with s hs
        have hsJ : s ∈ Ioo a b := ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩
        have hev_s : η' =ᶠ[𝓝 s] η := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hη'_eq
        have hk'_eq : (k' s : E) = (curveVelocity (I := I₀) η s : E) :=
          Jacobi.curveVelocity_congr_germ (E := E) hev_s
        have hV_s := hV_eq s hs
        rw [hγ₀_vel0] at hV_s
        have hP₀0 : MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := s) 0 = 0 :=
          map_zero (MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J hsJ)
        have hV_s' : (V s : E) =
            s • (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (t₁ := s)
              (hσ1 ▸ curveVelocity (I := I₀) σ 0) : E) := by
          dsimp only [V]
          rw [hV_s]
          change (1 - s) • (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := s) 0 : E) + _ = _
          rw [hP₀0, smul_zero, zero_add]
        rw [hpt (hη'_eq hs) (V s) (k' s)
          (s • MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (t₁ := s)
            (hσ1 ▸ curveVelocity (I := I₀) σ 0))
          (curveVelocity (I := I₀) η s) hV_s' hk'_eq]
        rw [map_smul, smul_apply, smul_eq_mul,
          ← parallelTransport_geodesic_velocity D hreg geo h1J hsJ,
          MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
            ordConnected_Ioo geo.1 h1J hsJ]
        congr 1
        have heq1 : (hσ1 ▸ curveVelocity (I := I₀) σ 0 : TangentSpace I₀ (η 1)) =
            (curveVelocity (I := I₀) σ 0 : E) := hcast1 hσ1 _
        rw [heq1]
      have hd_lin : HasDerivAt
          (fun s => s * G.form (η 1) (curveVelocity (I := I₀) σ 0)
            (curveVelocity (I := I₀) η 1))
          (G.form (η 1) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 1)) u := by
        simpa using (hasDerivAt_id' u).mul_const
          (G.form (η 1) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 1))
      have heq_rate : G.form (η' u) (Jacobi.alongRate D η' V u) (k' u) =
          G.form (η 1) (curveVelocity (I := I₀) σ 0) (curveVelocity (I := I₀) η 1) :=
        hmd.unique (hd_lin.congr_of_eventuallyEq hpair_ev)
      rw [heq_rate]
      linarith
    have hvel_center : ∀ u ∈ Ioo a₁ b₁,
        (curveVelocity (I := I₀) (fun r => α (r, 0)) u : E) =
          (curveVelocity (I := I₀) η u : E) := fun u hu =>
      Jacobi.curveVelocity_congr_germ (E := E)
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) hα_c)
    have hpt_eq : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ v₁ : TangentSpace I₀ x₁)
        (u₂ v₂ : TangentSpace I₀ x₂),
        (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) → G.form x₁ u₁ v₁ = G.form x₂ u₂ v₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl; rfl
    obtain ⟨v, hv, hchr⟩ := exists_chronological_of_neg_first_deriv T ha₁_0 h1_b₁ hε₁ hα_sm
      (fun _ => rfl) hF_sm
      (fun u hu => by
        have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
        rw [hpt_eq (hα_c u hu₁) _ _ (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u)
          (hvel_center u hu₁) (hvel_center u hu₁)]
        exact hnull u ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩)
      (fun u hu => by
        have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
        have hT_eq : (T.field (α (u, 0)) : E) = (T.field (η u) : E) := by rw [hα_c u hu₁]
        rw [hpt_eq (hα_c u hu₁) _ _ (T.field (η u)) (curveVelocity (I := I₀) η u)
          hT_eq (hvel_center u hu₁)]
        exact hfut u hu)
      hdF_neg
    have hv_in : v ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [hv.1], hv.2⟩
    rw [(hα_end v hv_in).1, (hα_end v hv_in).2] at hchr
    exact hno v ⟨by linarith [hv.1], hv.2.trans_le hε₁_le⟩ hchr
  have h1 := hge_zero γ₁ hγ₁ hγ₁_0 hno_chr
  let γ₁_rev : ℝ → M := fun v => γ₁ (-v)
  have hrev_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ₁_rev (Ioo (-ε₀) ε₀) :=
    hγ₁.comp contDiff_neg.contMDiff.contMDiffOn fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hrev_1 : γ₁_rev 0 = η 1 := by simp [γ₁_rev, hγ₁_0]
  have hrev_vel : (curveVelocity (I := I₀) γ₁_rev 0 : E) =
      -(curveVelocity (I := I₀) γ₁ 0 : E) :=
    curveVelocity_comp_neg_zero hε₀ hγ₁
  have h2 := hge_zero γ₁_rev hrev_sm hrev_1
    (fun v hv => hno_chr (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
  have h2' : 0 ≤ G.form (η 1) (-(curveVelocity (I := I₀) γ₁ 0 : TangentSpace I₀ (η 1)))
      (curveVelocity (I := I₀) η 1) := by
    have heq_v : (curveVelocity (I := I₀) γ₁_rev 0 : TangentSpace I₀ (η 1)) =
        -(curveVelocity (I := I₀) γ₁ 0 : TangentSpace I₀ (η 1)) := hrev_vel
    simpa only [heq_v] using h2
  rw [map_neg, neg_apply] at h2'
  linarith

omit [T2Space M] in
/-- **5D Null Ricci Trace**: in a 5-dimensional Lorentzian manifold, for any null vector `k`
with `G(T_vec, k) < 0` and any `3`-frame `E_frame : Fin 3 → T_x M` orthonormal and orthogonal to `k`,
`Ric(k, k) = - ∑_{i : Fin 3} G(R(E_frame i, k)(E_frame i), k)`. -/
private theorem null_ricci_trace_five
    (hdim : Module.finrank ℝ E = 5)
    {G : LorentzianMetric I₀ M}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (x : M) (k T_vec : TangentSpace I₀ x) (E_frame : Fin 3 → TangentSpace I₀ x)
    (hk_null : G.form x k k = 0)
    (hTk_neg : G.form x T_vec k < 0)
    (hE_orth : ∀ i j : Fin 3, G.form x (E_frame i) (E_frame j) = if i = j then 1 else 0)
    (hEk_orth : ∀ i : Fin 3, G.form x (E_frame i) k = 0) :
    CurvatureOperator.ricciTensor D hreg htor x k k =
      -∑ i : Fin 3,
        G.form x (CurvatureOperator.curvatureTensor D hreg htor x (E_frame i) k (E_frame i)) k := by
  let L₀ : TangentSpace I₀ x := (G.form x T_vec k)⁻¹ • T_vec
  have hL₀k : G.form x L₀ k = 1 := by
    dsimp [L₀]
    rw [map_smul, smul_apply, smul_eq_mul, inv_mul_cancel₀ hTk_neg.ne]
  let L₁ : TangentSpace I₀ x := L₀ - ∑ j : Fin 3, (G.form x L₀ (E_frame j)) • E_frame j
  have hL₁k : G.form x L₁ k = 1 := by
    dsimp [L₁]
    rw [map_sub, sub_apply, hL₀k, map_sum, sum_apply]
    have hz : ∑ j : Fin 3, G.form x (G.form x L₀ (E_frame j) • E_frame j) k = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [map_smul, smul_apply, smul_eq_mul, hEk_orth j, mul_zero]
    rw [hz, sub_zero]
  have hL₁E : ∀ i : Fin 3, G.form x L₁ (E_frame i) = 0 := by
    intro i
    dsimp [L₁]
    rw [map_sub, sub_apply, map_sum, sum_apply]
    have hsum : ∑ j : Fin 3, G.form x (G.form x L₀ (E_frame j) • E_frame j) (E_frame i) =
        G.form x L₀ (E_frame i) := by
      calc ∑ j : Fin 3, G.form x (G.form x L₀ (E_frame j) • E_frame j) (E_frame i)
          = ∑ j : Fin 3, G.form x L₀ (E_frame j) * (if j = i then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, smul_apply, smul_eq_mul, hE_orth j i]
        _ = G.form x L₀ (E_frame i) := by simp
    rw [hsum, sub_self]
  let L' : TangentSpace I₀ x := L₁ - ((1 / 2 : ℝ) * G.form x L₁ L₁) • k
  have hL'k : G.form x L' k = 1 := by
    dsimp [L']
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hL₁k, hk_null, mul_zero, sub_zero]
  have hkL' : G.form x k L' = 1 := by rw [G.symmetric x k L', hL'k]
  have hkE : ∀ i : Fin 3, G.form x k (E_frame i) = 0 := fun i => by
    rw [G.symmetric x k (E_frame i), hEk_orth i]
  have hL'E : ∀ i : Fin 3, G.form x L' (E_frame i) = 0 := fun i => by
    dsimp [L']
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hL₁E i, hkE i, mul_zero, sub_zero]
  have hEL' : ∀ i : Fin 3, G.form x (E_frame i) L' = 0 := fun i => by
    rw [G.symmetric x (E_frame i) L', hL'E i]
  have hL'L' : G.form x L' L' = 0 := by
    dsimp [L']
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [G.symmetric x k L₁, hL₁k, hk_null]
    ring
  let v : Fin 5 → TangentSpace I₀ x := ![k, L', E_frame 0, E_frame 1, E_frame 2]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg m
    have hpair : ∀ z : TangentSpace I₀ x, ∑ l : Fin 5, g l * G.form x (v l) z = 0 := by
      intro z
      have h0 : G.form x (∑ l : Fin 5, g l • v l) z = 0 := by rw [hg, map_zero, zero_apply]
      rw [map_sum, sum_apply] at h0
      simpa only [map_smul, smul_apply, smul_eq_mul] using h0
    have hg0 : g 0 = 0 := by
      have h := hpair L'
      rw [Fin.sum_univ_five] at h
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hkL', hL'L', hEL'] at h
      linarith
    have hg1 : g 1 = 0 := by
      have h := hpair k
      rw [Fin.sum_univ_five] at h
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hk_null, hL'k, hEk_orth] at h
      linarith
    have hg2 : g 2 = 0 := by
      have h := hpair (E_frame 0)
      rw [Fin.sum_univ_five] at h
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hkE, hL'E, hE_orth] at h
      norm_num at h
      linarith
    have hg3 : g 3 = 0 := by
      have h := hpair (E_frame 1)
      rw [Fin.sum_univ_five] at h
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hkE, hL'E, hE_orth] at h
      norm_num at h
      linarith
    have hg4 : g 4 = 0 := by
      have h := hpair (E_frame 2)
      rw [Fin.sum_univ_five] at h
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hkE, hL'E, hE_orth] at h
      norm_num at h
      linarith
    fin_cases m <;> assumption
  have hfin : Fintype.card (Fin 5) = Module.finrank ℝ (TangentSpace I₀ x) := by
    change 5 = Module.finrank ℝ E
    exact hdim.symm
  let bt : Module.Basis (Fin 5) ℝ (TangentSpace I₀ x) :=
    basisOfLinearIndependentOfCardEqFinrank hli hfin
  have hbt : ∀ m : Fin 5, bt m = v m := fun m => by
    simp [bt, coe_basisOfLinearIndependentOfCardEqFinrank]
  -- Formulas for `bt.repr w` via inner products with `L', k, E_frame i`
  have hrepr : ∀ w : TangentSpace I₀ x,
      bt.repr w 0 = G.form x w L' ∧
      bt.repr w 1 = G.form x w k ∧
      bt.repr w 2 = G.form x w (E_frame 0) ∧
      bt.repr w 3 = G.form x w (E_frame 1) ∧
      bt.repr w 4 = G.form x w (E_frame 2) := by
    intro w
    have hw : w = ∑ l : Fin 5, bt.repr w l • bt l := (bt.sum_repr w).symm
    have hp : ∀ z : TangentSpace I₀ x,
        G.form x w z = ∑ l : Fin 5, bt.repr w l * G.form x (v l) z := by
      intro z
      conv_lhs => rw [hw]
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hbt l, map_smul, smul_apply, smul_eq_mul]
    have h0 := hp L'; rw [Fin.sum_univ_five] at h0
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hkL', hL'L', hEL'] at h0
    have h1 := hp k; rw [Fin.sum_univ_five] at h1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hk_null, hL'k, hEk_orth] at h1
    have h2 := hp (E_frame 0); rw [Fin.sum_univ_five] at h2
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hkE, hL'E, hE_orth] at h2; norm_num at h2
    have h3 := hp (E_frame 1); rw [Fin.sum_univ_five] at h3
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hkE, hL'E, hE_orth] at h3; norm_num at h3
    have h4 := hp (E_frame 2); rw [Fin.sum_univ_five] at h4
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hkE, hL'E, hE_orth] at h4; norm_num at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let R := CurvatureOperator.curvatureTensor D hreg htor x
  let op : TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ x := ((R.flip k).flip k).toLinearMap
  have htr : CurvatureOperator.ricciTensor D hreg htor x k k =
      ∑ m : Fin 5, bt.repr (R (bt m) k k) m := by
    change LinearMap.trace ℝ (TangentSpace I₀ x) op = _
    rw [LinearMap.trace_eq_matrix_trace ℝ bt]
    change (∑ m : Fin 5, LinearMap.toMatrix bt bt op m m) = _
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [htr, Fin.sum_univ_five]
  simp only [(hrepr _).1, (hrepr _).2.1, (hrepr _).2.2.1, (hrepr _).2.2.2.1, (hrepr _).2.2.2.2,
    hbt, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  -- `R k k k = 0` by skew-symmetry in the first two slots
  have hRkk : R k k k = 0 := by
    have hsk : R k k k = -R k k k := by
      change CurvatureOperator.pointCurvature D x k k k =
        -CurvatureOperator.pointCurvature D x k k k
      exact CurvatureOperator.curvature_skew D
        (FiberBundle.extend E k) (FiberBundle.extend E k) (FiberBundle.extend E k) x
    have h2 : (2 : ℝ) • R k k k = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsk
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hRL'k : G.form x (R L' k k) k = 0 := by
    have hsk := CurvatureOperator.curvatureTensor_metric_skew
      G.toPseudoRiemannianMetric D hmet hreg htor x L' k k k
    linarith
  have hRE : ∀ i : Fin 3, G.form x (R (E_frame i) k k) (E_frame i) =
      -G.form x (R (E_frame i) k (E_frame i)) k := fun i =>
    CurvatureOperator.curvatureTensor_metric_skew
      G.toPseudoRiemannianMetric D hmet hreg htor x (E_frame i) k k (E_frame i)
  rw [hRkk, map_zero, zero_apply, hRL'k, hRE 0, hRE 1, hRE 2, Fin.sum_univ_three]
  ring

/-- **5D Vacuum Second Variation along a Null Geodesic**:
given a future-directed affine null geodesic `η` on `[0, 1] ⊂ (a, b)` with `Ric(η', η') ≥ 0` on
`[0, 1]`, an orthonormal `3`-frame `e₀` at `p = η 0` orthogonal to `η'(0)`, tangential shifts
`c_tan : Fin 3 → ℝ`, and smooth endpoint curves `γ₀ i, γ₁ i` (`i : Fin 3`) with initial velocities
`e₀ i` and `P₀ 1 (e₀ i) + c_tan i • η'(1)` whose trace of normal accelerations
`∑_i (G((D_v γ₁_i')(0), η'(1)) - G((D_v γ₀_i')(0), η'(0)))` is strictly negative, some varied
curve is chronological (`T.Chronological (γ₀ i v) (γ₁ i v)` for some `i` and small `v > 0`). -/
theorem null_geodesic_vacuum_second_variation
    (hdim : Module.finrank ℝ E = 5)
    {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {η : ℝ → M} (geo : GeodesicExponential.IsGeodesicOn D η (Ioo a b))
    {p q : M} (hη0 : η 0 = p) (hη1 : η 1 = q)
    (hnull : ∀ u ∈ Ioo a b,
      G.form (η u) (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u) = 0)
    (hfut : ∀ u ∈ Icc (0 : ℝ) 1,
      G.form (η u) (T.field (η u)) (curveVelocity (I := I₀) η u) < 0)
    (hRic : ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ CurvatureOperator.ricciTensor D hreg htor (η u)
        (curveVelocity (I := I₀) η u) (curveVelocity (I := I₀) η u))
    (e₀ : Fin 3 → TangentSpace I₀ p)
    (he₀_orth : ∀ i j : Fin 3, G.form p (e₀ i) (e₀ j) = if i = j then 1 else 0)
    (he₀_k : ∀ i : Fin 3, G.form p (e₀ i) (curveVelocity (I := I₀) η 0) = 0)
    (c_tan : Fin 3 → ℝ)
    {γ₀ γ₁ : Fin 3 → ℝ → M} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ₀_sm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ (γ₀ i) (Ioo (-ε₀) ε₀))
    (hγ₀_0 : ∀ i, γ₀ i 0 = p)
    (hγ₀_vel : ∀ i, (curveVelocity (I := I₀) (γ₀ i) 0 : E) = (e₀ i : E))
    (hγ₁_sm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ (γ₁ i) (Ioo (-ε₀) ε₀))
    (hγ₁_0 : ∀ i, γ₁ i 0 = q)
    (hγ₁_vel : ∀ i,
      (curveVelocity (I := I₀) (γ₁ i) 0 : E) =
        (MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1
          ⟨ha, zero_lt_one.trans hb⟩ (t₁ := 1) (hη0.symm ▸ e₀ i) : E) +
        c_tan i • (curveVelocity (I := I₀) η 1 : E))
    (htrace_neg :
      ∑ i : Fin 3,
        (G.form q (Jacobi.alongRate D (γ₁ i) (curveVelocity (I := I₀) (γ₁ i)) 0)
          (curveVelocity (I := I₀) η 1) -
         G.form p (Jacobi.alongRate D (γ₀ i) (curveVelocity (I := I₀) (γ₀ i)) 0)
          (curveVelocity (I := I₀) η 0)) < 0) :
    ∃ (i : Fin 3) (v : ℝ), v ∈ Ioo (0 : ℝ) ε₀ ∧ T.Chronological (γ₀ i v) (γ₁ i v) := by
  subst hη0; subst hη1
  have h0J : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
  have h1J : (1 : ℝ) ∈ Ioo a b := ⟨ha.trans zero_lt_one, hb⟩
  let k := curveVelocity (I := I₀) η
  let P₀ : (u : ℝ) → TangentSpace I₀ (η 0) → TangentSpace I₀ (η u) :=
    fun u => MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (t₁ := u)
  let E_par : Fin 3 → (u : ℝ) → TangentSpace I₀ (η u) := fun i u => P₀ u (e₀ i)
  -- Smoothness of `u ↦ G(R(E_par i u, k u)(E_par i u), k u)` on `Ioo a b`
  let φ : Fin 3 → ℝ → ℝ := fun i u =>
    G.form (η u)
      (CurvatureOperator.curvatureTensor D hreg htor (η u) (E_par i u) (k u) (E_par i u)) (k u)
  have hφ_sm : ∀ i : Fin 3, ContDiffOn ℝ ∞ (φ i) (Ioo a b) := by
    intro i u₀ hu₀
    let c := chartAt E (η u₀)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (η u₀)
    have hsrc₀ : η u₀ ∈ c.source := mem_chart_source E (η u₀)
    have hη_u₀ : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ η u₀ := geo.1.contMDiffAt (isOpen_Ioo.mem_nhds hu₀)
    have hE_sm : Jacobi.SmoothAt η (E_par i) u₀ :=
      (MGHD.parallelTransport_isParallel D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (e₀ i)).1
        |>.contMDiffAt (isOpen_Ioo.mem_nhds hu₀)
    have hk_sm : Jacobi.SmoothAt η k u₀ := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := GeodesicFlow.tangentLift_smoothAt hη_u₀
      rw [modelWithCornersSelf_prod] at h
      exact h
    let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
    let Γ : E → E →L[ℝ] E →L[ℝ] E :=
      fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
    let ec : ℝ → E := GeodesicExponential.chartField c η (E_par i)
    let kc : ℝ → E := GeodesicExponential.chartVelocity c η
    let y : ℝ → E := fun u => c (η u)
    have hy_sm : ContDiffAt ℝ ∞ y u₀ :=
      ((contMDiffAt_of_mem_maximalAtlas hc hsrc₀).comp u₀ hη_u₀).contDiffAt
    have hec_sm : ContDiffAt ℝ ∞ ec u₀ := Jacobi.chartField_smoothAt c hc hsrc₀ hE_sm
    have hkc_sm : ContDiffAt ℝ ∞ kc u₀ := Jacobi.chartField_smoothAt c hc hsrc₀ hk_sm
    have hy_tgt₀ : y u₀ ∈ c.target := c.map_source hsrc₀
    have hB_sm : ContDiffAt ℝ ∞ B (y u₀) :=
      (AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c hc).contDiffAt
        (c.open_target.mem_nhds hy_tgt₀)
    let R_chart : ℝ → E := fun u =>
      chartConnectionDeriv c D (y u) (ec u) (ec u) (kc u) -
        chartConnectionDeriv c D (y u) (kc u) (ec u) (ec u) +
        Γ (y u) (Γ (y u) (ec u) (kc u)) (ec u) -
        Γ (y u) (Γ (y u) (ec u) (ec u)) (kc u)
    have hR1 : ContDiffAt ℝ ∞
        (fun u => chartConnectionDeriv c D (y u) (ec u) (ec u) (kc u)) u₀ :=
      contDiffAt_chartConnectionDeriv (G := G) D hmet htor c hc hy_tgt₀
        hy_sm hec_sm hec_sm hkc_sm
    have hR2 : ContDiffAt ℝ ∞
        (fun u => chartConnectionDeriv c D (y u) (kc u) (ec u) (ec u)) u₀ :=
      contDiffAt_chartConnectionDeriv (G := G) D hmet htor c hc hy_tgt₀
        hy_sm hkc_sm hec_sm hec_sm
    have hΓ_ek : ContDiffAt ℝ ∞ (fun u => Γ (y u) (ec u) (kc u)) u₀ :=
      contDiffAt_connectionSymbol_apply (G := G) D hmet htor c hc hy_tgt₀
        hy_sm hec_sm hkc_sm
    have hΓ_ee : ContDiffAt ℝ ∞ (fun u => Γ (y u) (ec u) (ec u)) u₀ :=
      contDiffAt_connectionSymbol_apply (G := G) D hmet htor c hc hy_tgt₀
        hy_sm hec_sm hec_sm
    have hR3 : ContDiffAt ℝ ∞ (fun u => Γ (y u) (Γ (y u) (ec u) (kc u)) (ec u)) u₀ :=
      contDiffAt_connectionSymbol_apply (G := G) D hmet htor c hc hy_tgt₀
        hy_sm hΓ_ek hec_sm
    have hR4 : ContDiffAt ℝ ∞ (fun u => Γ (y u) (Γ (y u) (ec u) (ec u)) (kc u)) u₀ :=
      contDiffAt_connectionSymbol_apply (G := G) D hmet htor c hc hy_tgt₀
        hy_sm hΓ_ee hkc_sm
    have hR_sm : ContDiffAt ℝ ∞ R_chart u₀ := ((hR1.sub hR2).add hR3).sub hR4
    have hexpr_sm : ContDiffAt ℝ ∞ (fun u => B (y u) (R_chart u) (kc u)) u₀ :=
      (((hB_sm.comp u₀ hy_sm).clm_apply hR_sm).clm_apply hkc_sm)
    have hev : φ i =ᶠ[𝓝 u₀] fun u => B (y u) (R_chart u) (kc u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀,
        hη_u₀.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsrc₀)] with u hu hsrc
      have hy_tgt : y u ∈ c.target := c.map_source hsrc
      have hrev_E : AtlasChart.field c (ec u) (η u) = E_par i u :=
        (AtlasChart.deriv_invertible c hc hsrc).inverse_apply_self (E_par i u)
      have hrev_k : AtlasChart.field c (kc u) (η u) = k u :=
        (AtlasChart.deriv_invertible c hc hsrc).inverse_apply_self (k u)
      have hcurv := AtlasChart.curvatureTensor_chart (Module.finBasis ℝ E) c hc D hreg htor
        hsrc (ec u) (kc u) (ec u)
      rw [hrev_E, hrev_k] at hcurv
      have hf1 : fderiv ℝ (fun z => Γ z (ec u) (kc u)) (y u) (ec u) =
          chartConnectionDeriv c D (y u) (ec u) (ec u) (kc u) :=
        fderiv_connectionSymbol_const (G := G) D hmet htor c hc hy_tgt (ec u) (ec u) (kc u)
      have hf2 : fderiv ℝ (fun z => Γ z (ec u) (ec u)) (y u) (kc u) =
          chartConnectionDeriv c D (y u) (kc u) (ec u) (ec u) :=
        fderiv_connectionSymbol_const (G := G) D hmet htor c hc hy_tgt (kc u) (ec u) (ec u)
      have hΓ_pt : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u) = Γ (y u) := by
        dsimp only [Γ, y]; rw [c.left_inv hsrc]
      have hRc : mvfderiv I₀ c (η u)
          (CurvatureOperator.curvatureTensor D hreg htor (η u) (E_par i u) (k u) (E_par i u)) =
          R_chart u := by
        rw [hcurv]
        change fderiv ℝ (fun z => Γ z (ec u) (kc u)) (y u) (ec u) -
          fderiv ℝ (fun z => Γ z (ec u) (ec u)) (y u) (kc u) +
          AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u)
            (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u) (ec u) (kc u)) (ec u) -
          AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u)
            (AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u) (ec u) (ec u)) (kc u) = _
        rw [hf1, hf2, hΓ_pt]
      have hp := Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hsrc
        (CurvatureOperator.curvatureTensor D hreg htor (η u) (E_par i u) (k u) (E_par i u)) (k u)
      dsimp only [φ]
      rw [← hp, hRc]
      rfl
    exact (hexpr_sm.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Define `q_fn i u` and `C_val i = ∫_0^1 q_fn i u du`
  let Δa : Fin 3 → ℝ := fun i =>
    G.form (η 1) ( (hγ₁_0 i) ▸ Jacobi.alongRate D (γ₁ i) (curveVelocity (I := I₀) (γ₁ i)) 0 ) (k 1) -
    G.form (η 0) ( (hγ₀_0 i) ▸ Jacobi.alongRate D (γ₀ i) (curveVelocity (I := I₀) (γ₀ i)) 0 ) (k 0)
  have hΔa_sum_neg : ∑ i : Fin 3, Δa i < 0 := by
    have hpt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ : TangentSpace I₀ x₁) (z : TangentSpace I₀ x₂),
        G.form x₂ (hx ▸ u₁) z = G.form x₁ u₁ (hx.symm ▸ z) := by
      rintro _ _ rfl _ _; rfl
    have heq : ∑ i : Fin 3, Δa i =
        ∑ i : Fin 3,
          (G.form (η 1) (Jacobi.alongRate D (γ₁ i) (curveVelocity (I := I₀) (γ₁ i)) 0) (k 1) -
           G.form (η 0) (Jacobi.alongRate D (γ₀ i) (curveVelocity (I := I₀) (γ₀ i)) 0) (k 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Δa]
      have hcast : ∀ {y : M} (hy : y = η 1) (v : TangentSpace I₀ y),
          G.form (η 1) (hy ▸ v) (k 1) = G.form (η 1) v (k 1) := by rintro _ rfl _; rfl
      have hcast0 : ∀ {y : M} (hy : y = η 0) (v : TangentSpace I₀ y),
          G.form (η 0) (hy ▸ v) (k 0) = G.form (η 0) v (k 0) := by rintro _ rfl _; rfl
      rw [hcast (hγ₁_0 i), hcast0 (hγ₀_0 i)]
    -- Note `G.form (η 1) (alongRate (γ₁ i) ... : TangentSpace I₀ (γ₁ i 0))` has fiber `E`
    simpa only [heq] using htrace_neg
  let q_fn : Fin 3 → ℝ → ℝ := fun i u => Δa i + φ i u
  have hq_sm : ∀ i : Fin 3, ContDiffOn ℝ ∞ (q_fn i) (Ioo a b) := fun i =>
    contDiffOn_const.add (hφ_sm i)
  let C_val : Fin 3 → ℝ := fun i => ∫ u in (0 : ℝ)..1, q_fn i u
  -- Show `∑ i : Fin 3, C_val i < 0` using `null_ricci_trace_five` and `hRic`
  have hsum_C_neg : ∑ i : Fin 3, C_val i < 0 := by
    have hint : ∀ i : Fin 3, IntervalIntegrable (q_fn i) volume 0 1 := fun i =>
      ((hq_sm i).continuousOn.mono fun u hu => by
        rw [uIcc_of_le zero_le_one] at hu
        exact ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩).intervalIntegrable
    have hsum_int : ∑ i : Fin 3, C_val i =
        ∫ u in (0 : ℝ)..1, ∑ i : Fin 3, q_fn i u :=
      (intervalIntegral.integral_finsetSum fun i _ => hint i).symm
    rw [hsum_int]
    have hle_fn : ∀ u ∈ Icc (0 : ℝ) 1, ∑ i : Fin 3, q_fn i u ≤ ∑ i : Fin 3, Δa i := by
      intro u hu
      have huJ : u ∈ Ioo a b := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
      have hE_orth_u : ∀ i j : Fin 3,
          G.form (η u) (E_par i u) (E_par j u) = if i = j then 1 else 0 := fun i j => by
        dsimp [E_par, P₀]
        rw [MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
          ordConnected_Ioo geo.1 h0J huJ, he₀_orth i j]
      have hEk_orth_u : ∀ i : Fin 3, G.form (η u) (E_par i u) (k u) = 0 := fun i => by
        dsimp [E_par, P₀, k]
        rw [← parallelTransport_geodesic_velocity D hreg geo h0J huJ,
          MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
            ordConnected_Ioo geo.1 h0J huJ, he₀_k i]
      have htr_u := null_ricci_trace_five hdim (G := G) D hmet htor hreg (η u)
        (k u) (T.field (η u)) (fun i => E_par i u) (hnull u huJ) (hfut u hu) hE_orth_u hEk_orth_u
      have hRic_u := hRic u hu
      rw [htr_u] at hRic_u
      have hsum_q : ∑ i : Fin 3, q_fn i u =
          (∑ i : Fin 3, Δa i) + ∑ i : Fin 3, φ i u := Finset.sum_add_distrib
      rw [hsum_q]
      dsimp [φ]
      linarith
    have hint_sum : IntervalIntegrable (fun u => ∑ i : Fin 3, q_fn i u) volume 0 1 :=
      IntervalIntegrable.sum Finset.univ fun i _ => hint i
    have hle_int : (∫ u in (0 : ℝ)..1, ∑ i : Fin 3, q_fn i u) ≤
        ∫ _ in (0 : ℝ)..1, ∑ i : Fin 3, Δa i :=
      intervalIntegral.integral_mono_on zero_le_one hint_sum intervalIntegrable_const hle_fn
    have hconst_int : (∫ _ in (0 : ℝ)..1, ∑ i : Fin 3, Δa i) = ∑ i : Fin 3, Δa i := by simp
    linarith
  -- Hence some index `i₀ : Fin 3` has `C_val i₀ < 0`
  have hex_neg : ∃ i₀ : Fin 3, C_val i₀ < 0 := by
    by_contra hall
    push Not at hall
    have : 0 ≤ ∑ i : Fin 3, C_val i := Finset.sum_nonneg fun i _ => hall i
    linarith
  obtain ⟨i₀, hi₀_neg⟩ := hex_neg
  -- Build smooth antiderivative `h : ℝ → ℝ` on `Ioo a b` with `h 0 = h 1 = 0` and `q_fn i₀ u + h'(u) = C_val i₀`
  obtain ⟨hQ_sm, hQ_der⟩ :=
    contDiffOn_intervalIntegral_zero ha (zero_lt_one.trans hb) (hq_sm i₀)
  let h : ℝ → ℝ := fun u => -(∫ t in (0 : ℝ)..u, q_fn i₀ t) + u * C_val i₀
  have hh_sm : ContDiffOn ℝ ∞ h (Ioo a b) :=
    hQ_sm.neg.add (contDiff_id.contDiffOn.mul contDiffOn_const)
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = 0 := by simp [h, C_val]
  have hh_der : ∀ u ∈ Ioo a b, HasDerivAt h (-q_fn i₀ u + C_val i₀) u := fun u hu =>
    (hQ_der u hu).neg.add (by simpa using (hasDerivAt_id u).mul_const (C_val i₀))
  -- Normalize `L₀` at `η 0` so `G(L₀, k 0) = 1`
  let L₀ : TangentSpace I₀ (η 0) :=
    (G.form (η 0) (T.field (η 0)) (k 0))⁻¹ • T.field (η 0)
  have hL₀k : G.form (η 0) L₀ (k 0) = 1 := by
    dsimp [L₀]
    rw [map_smul, smul_apply, smul_eq_mul,
      inv_mul_cancel₀ (hfut 0 ⟨le_rfl, zero_le_one⟩).ne]
  -- Construct the 2-parameter variation `α` for index `i₀`
  obtain ⟨a₁, b₁, ε₁, α, ha_a₁, ha₁_0, h1_b₁, hb₁_b, hε₁, hε₁_le,
    hα_sm, hα_c, hα_end, hV_eq, hA_eq⟩ :=
    exists_exp_endpoint_variation (G := G) D hmet htor hreg ha hb geo hε₀
      (hγ₀_sm i₀) (hγ₀_0 i₀) (hγ₁_sm i₀) (hγ₁_0 i₀) hh_sm hh0 hh1 L₀
  obtain ⟨hF_sm, hV_sm, hA_sm, hdF1, hdF2⟩ :=
    surface_metric_first_second_deriv (G := G) D hmet htor hreg hε₁ hα_sm
  let η' := Jacobi.centerCurve α
  have hη'_eq : EqOn η' η (Ioo a₁ b₁) := hα_c
  have hη'_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ η' (Ioo a₁ b₁) :=
    geo.1.mono (fun s hs => ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩) |>.congr hη'_eq
  have hgeo' : GeodesicExponential.IsGeodesicOn D η' (Ioo a₁ b₁) := by
    refine ⟨hη'_sm, fun c hc t ht hsrc => ?_⟩
    have hcv : GeodesicExponential.chartVelocity c η' =ᶠ[𝓝 t]
        GeodesicExponential.chartVelocity c η := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hev_s : η' =ᶠ[𝓝 s] η := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hη'_eq
      unfold GeodesicExponential.chartVelocity
      rw [hev_s.eq_of_nhds, Jacobi.curveVelocity_congr_germ (E := E) hev_s]
    have hr := geo.2 c hc t ⟨ha_a₁.trans ht.1, ht.2.trans hb₁_b⟩ (by rwa [← hη'_eq ht])
    rw [← hη'_eq ht, ← hcv.self_of_nhds] at hr
    exact hr.congr_of_eventuallyEq hcv
  let V := Jacobi.variationField (E := E) α
  let A : (u : ℝ) → TangentSpace I₀ (η' u) := fun u =>
    Jacobi.alongRate D (fun v => α (u, v)) (curveVelocity (I := I₀) (fun v => α (u, v))) 0
  let k' := curveVelocity (I := I₀) η'
  have hk'_eq_k : ∀ s ∈ Ioo a₁ b₁, (k' s : E) = (k s : E) := fun s hs =>
    Jacobi.curveVelocity_congr_germ (E := E)
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hη'_eq)
  have hcast_pt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ : TangentSpace I₀ x₁),
      ((hx ▸ u₁ : TangentSpace I₀ x₂) : E) = (u₁ : E) := by
    intro x₁ x₂ hx u₁; subst hx; rfl
  -- Identify `V s = E_par i₀ s + (s * c_tan i₀) • k s` for all `s ∈ Ioo a₁ b₁`
  have hV_simp : ∀ s ∈ Ioo a₁ b₁,
      (V s : E) = (E_par i₀ s : E) + (s * c_tan i₀) • (k s : E) := by
    intro s hs
    have hsJ : s ∈ Ioo a b := ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩
    dsimp only [V]
    rw [hV_eq s hs]
    let eqv₀ := MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J hsJ
    let eqv₁ := MGHD.parallelTransportEquiv D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J hsJ
    have h0_vel : eqv₀ (hγ₀_0 i₀ ▸ curveVelocity (I := I₀) (γ₀ i₀) 0) = E_par i₀ s := by
      have he : (hγ₀_0 i₀ ▸ curveVelocity (I := I₀) (γ₀ i₀) 0 : TangentSpace I₀ (η 0)) = e₀ i₀ :=
        (hcast_pt (hγ₀_0 i₀) _).trans (hγ₀_vel i₀)
      change eqv₀ _ = eqv₀ (e₀ i₀)
      rw [he]
    have h1_vel : eqv₁ (hγ₁_0 i₀ ▸ curveVelocity (I := I₀) (γ₁ i₀) 0) =
        E_par i₀ s + c_tan i₀ • k s := by
      have he : (hγ₁_0 i₀ ▸ curveVelocity (I := I₀) (γ₁ i₀) 0 : TangentSpace I₀ (η 1)) =
          P₀ 1 (e₀ i₀) + c_tan i₀ • k 1 :=
        (hcast_pt (hγ₁_0 i₀) _).trans (hγ₁_vel i₀)
      change eqv₁ _ = _
      rw [he, map_add, map_smul]
      have hcomp_E : eqv₁ (P₀ 1 (e₀ i₀)) = E_par i₀ s :=
        MGHD.parallelTransport_comp D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J h1J hsJ (e₀ i₀)
      have hcomp_k : eqv₁ (k 1) = k s :=
        parallelTransport_geodesic_velocity D hreg geo h1J hsJ
      rw [hcomp_E, hcomp_k]
    change (1 - s) • (eqv₀ _ : E) + s • (eqv₁ _ : E) = _
    rw [h0_vel, h1_vel, smul_add, smul_smul, ← add_assoc, ← add_smul]
    have h1s : (1 - s) + s = 1 := by ring
    rw [h1s, one_smul]
  -- Compute `alongRate D η' V u = c_tan i₀ • k' u` on `Ioo a₁ b₁`
  have hdV_eq : ∀ u ∈ Ioo a₁ b₁,
      (Jacobi.alongRate D η' V u : E) = c_tan i₀ • (k' u : E) := by
    intro u hu
    let c := chartAt E (η' u)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (η' u)
    have hsrc : η' u ∈ c.source := mem_chart_source E (η' u)
    have hsrc_η : η u ∈ c.source := hη'_eq hu ▸ hsrc
    have huJ : u ∈ Ioo a b := ⟨ha_a₁.trans hu.1, hu.2.trans hb₁_b⟩
    have hrV := Jacobi.alongRate_chart D c hc hsrc
      (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu))
      (hV_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu))
    have hE_par_isP :=
      MGHD.parallelTransport_isParallel D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h0J (e₀ i₀)
    have hrE := Jacobi.alongRate_chart D c hc hsrc_η
      (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds huJ))
      (hE_par_isP.1.contMDiffAt (isOpen_Ioo.mem_nhds huJ))
    have hE0 : Jacobi.alongRate D η (E_par i₀) u = 0 := hE_par_isP.2 u huJ
    have hrE' : GeodesicExponential.chartField c η (Jacobi.alongRate D η (E_par i₀)) u = 0 := by
      simp [GeodesicExponential.chartField, hE0]
    change GeodesicExponential.chartField c η (Jacobi.alongRate D η (E_par i₀)) u = _ at hrE
    rw [hrE'] at hrE
    have hk_sm_η : Jacobi.SmoothAt η k u := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := GeodesicFlow.tangentLift_smoothAt (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds huJ))
      rw [modelWithCornersSelf_prod] at h
      exact h
    have hrk := Jacobi.alongRate_chart D c hc hsrc_η
      (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds huJ)) hk_sm_η
    have hk0 : Jacobi.alongRate D η k u = 0 :=
      Jacobi.alongRate_geodesic_velocity_zero D geo isOpen_Ioo huJ
    have hrk' : GeodesicExponential.chartField c η (Jacobi.alongRate D η k) u = 0 := by
      simp [GeodesicExponential.chartField, hk0]
    rw [hrk'] at hrk
    have hcf_ev : GeodesicExponential.chartField c η' V =ᶠ[𝓝 u]
        fun s => GeodesicExponential.chartField c η (E_par i₀) s +
          (s * c_tan i₀) • GeodesicExponential.chartField c η k s := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      have hpt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (w₁ : TangentSpace I₀ x₁) (w₂ : TangentSpace I₀ x₂),
          (w₁ : E) = (w₂ : E) → mvfderiv I₀ c x₁ w₁ = mvfderiv I₀ c x₂ w₂ := by
        rintro _ _ rfl _ _ rfl; rfl
      unfold GeodesicExponential.chartField
      rw [hpt (hη'_eq hs) (V s) (E_par i₀ s + (s * c_tan i₀) • k s) (hV_simp s hs),
        map_add, map_smul]
    have hdE : HasDerivAt (GeodesicExponential.chartField c η (E_par i₀))
        (deriv (GeodesicExponential.chartField c η (E_par i₀)) u) u :=
      ((Jacobi.chartField_smoothAt c hc hsrc_η
        (hE_par_isP.1.contMDiffAt (isOpen_Ioo.mem_nhds huJ))).differentiableAt (by simp)).hasDerivAt
    have hdk : HasDerivAt (GeodesicExponential.chartField c η k)
        (deriv (GeodesicExponential.chartField c η k) u) u :=
      ((Jacobi.chartField_smoothAt c hc hsrc_η hk_sm_η).differentiableAt (by simp)).hasDerivAt
    have hd_sc : HasDerivAt (fun s : ℝ => s * c_tan i₀) (c_tan i₀) u := by
      simpa using (hasDerivAt_id' u).mul_const (c_tan i₀)
    have hd_sum : HasDerivAt
        (fun s => GeodesicExponential.chartField c η (E_par i₀) s +
          (s * c_tan i₀) • GeodesicExponential.chartField c η k s)
        (deriv (GeodesicExponential.chartField c η (E_par i₀)) u +
          ((u * c_tan i₀) • deriv (GeodesicExponential.chartField c η k) u +
            c_tan i₀ • GeodesicExponential.chartField c η k u)) u :=
      hdE.add (hd_sc.smul hdk)
    have hcf_self : GeodesicExponential.chartField c η' V u =
        GeodesicExponential.chartField c η (E_par i₀) u +
          (u * c_tan i₀) • GeodesicExponential.chartField c η k u := hcf_ev.self_of_nhds
    have hvel_c : GeodesicExponential.chartVelocity c η' u =
        GeodesicExponential.chartVelocity c η u := by
      have hpt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (w₁ : TangentSpace I₀ x₁) (w₂ : TangentSpace I₀ x₂),
          (w₁ : E) = (w₂ : E) → mvfderiv I₀ c x₁ w₁ = mvfderiv I₀ c x₂ w₂ := by
        rintro _ _ rfl _ _ rfl; rfl
      exact hpt (hη'_eq hu) (k' u) (k u) (hk'_eq_k u hu)
    have hΓ_eq : AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η' u) =
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u) := by rw [hη'_eq hu]
    have hpush_res : GeodesicExponential.chartField c η' (Jacobi.alongRate D η' V) u =
        mvfderiv I₀ c (η' u) (c_tan i₀ • k' u) := by
      rw [hrV, hcf_ev.deriv_eq, hd_sum.deriv, hcf_self, hvel_c, hΓ_eq]
      have hdE_eq : deriv (GeodesicExponential.chartField c η (E_par i₀)) u =
          -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u)
            (GeodesicExponential.chartField c η (E_par i₀) u)
            (GeodesicExponential.chartVelocity c η u) :=
        eq_neg_of_add_eq_zero_left hrE.symm
      have hdk_eq : deriv (GeodesicExponential.chartField c η k) u =
          -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (η u)
            (GeodesicExponential.chartField c η k u)
            (GeodesicExponential.chartVelocity c η u) :=
        eq_neg_of_add_eq_zero_left hrk.symm
      have hkc_eq : GeodesicExponential.chartField c η k u =
          GeodesicExponential.chartVelocity c η u := rfl
      have hrhs_eq : mvfderiv I₀ c (η' u) (c_tan i₀ • k' u) =
          c_tan i₀ • GeodesicExponential.chartVelocity c η u := by
        rw [map_smul]; exact congrArg (c_tan i₀ • ·) hvel_c
      rw [hdE_eq, hdk_eq, hrhs_eq, hkc_eq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_neg]
      abel
    exact congrArg (fun v : TangentSpace I₀ (η' u) => (v : E))
      ((AtlasChart.deriv_invertible c hc hsrc).injective hpush_res)
  have hpt_eq : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ v₁ : TangentSpace I₀ x₁)
      (u₂ v₂ : TangentSpace I₀ x₂),
      (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) → G.form x₁ u₁ v₁ = G.form x₂ u₂ v₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  -- Verify `(∂_v F)(u, 0) = 0` and `(∂²_v F)(u, 0) = 2 * C_val i₀ < 0` on `Icc 0 1`
  have hdF_zero : ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (fun v => G.form (α (u, v))
        (curveVelocity (I := I₀) (fun r => α (r, v)) u)
        (curveVelocity (I := I₀) (fun r => α (r, v)) u)) 0 = 0 := by
    intro u hu
    have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
    have huJ : u ∈ Ioo a b := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
    rw [hdF1 u hu₁,
      hpt_eq (hη'_eq hu₁) (Jacobi.alongRate D η' V u) (k' u)
        (c_tan i₀ • k u) (k u)
        ((hdV_eq u hu₁).trans (congrArg (c_tan i₀ • ·) (hk'_eq_k u hu₁)))
        (hk'_eq_k u hu₁),
      map_smul, smul_apply, smul_eq_mul, hnull u huJ, mul_zero, mul_zero]
  have hddF_neg : ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (fun v => deriv (fun s => G.form (α (u, s))
        (curveVelocity (I := I₀) (fun r => α (r, s)) u)
        (curveVelocity (I := I₀) (fun r => α (r, s)) u)) v) 0 < 0 := by
    intro u hu
    have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
    have huJ : u ∈ Ioo a b := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
    rw [hdF2 u hu₁]
    -- 1. `G(D_u V u, D_u V u) = 0`
    have hterm3 : G.form (η' u) (Jacobi.alongRate D η' V u) (Jacobi.alongRate D η' V u) = 0 := by
      have he : (Jacobi.alongRate D η' V u : E) = (c_tan i₀ • k u : E) :=
        (hdV_eq u hu₁).trans (congrArg (c_tan i₀ • ·) (hk'_eq_k u hu₁))
      rw [hpt_eq (hη'_eq hu₁) _ _ (c_tan i₀ • k u) (c_tan i₀ • k u) he he,
        map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hnull u huJ]
      ring
    -- 2. `G(R(V u, k' u)(V u), k' u) = φ i₀ u`
    have hterm2 : G.form (η' u)
        (CurvatureOperator.curvatureTensor D hreg htor (η' u) (V u) (k' u) (V u)) (k' u) =
        φ i₀ u := by
      have hcurv_pt : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u₁ v₁ : TangentSpace I₀ x₁)
          (u₂ v₂ : TangentSpace I₀ x₂),
          (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) →
          G.form x₁ (CurvatureOperator.curvatureTensor D hreg htor x₁ u₁ v₁ u₁) v₁ =
          G.form x₂ (CurvatureOperator.curvatureTensor D hreg htor x₂ u₂ v₂ u₂) v₂ := by
        rintro _ _ rfl _ _ _ _ rfl rfl; rfl
      rw [hcurv_pt (hη'_eq hu₁) (V u) (k' u)
        (E_par i₀ u + (u * c_tan i₀) • k u) (k u) (hV_simp u hu₁) (hk'_eq_k u hu₁)]
      let R := CurvatureOperator.curvatureTensor D hreg htor (η u)
      have hRkk : R (k u) (k u) = 0 := by
        apply ContinuousLinearMap.ext; intro w
        have hsk : R (k u) (k u) w = -R (k u) (k u) w :=
          CurvatureOperator.curvature_skew D
            (FiberBundle.extend E (k u)) (FiberBundle.extend E (k u)) (FiberBundle.extend E w) (η u)
        have h2 : (2 : ℝ) • R (k u) (k u) w = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsk
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hR_add1 : R (E_par i₀ u + (u * c_tan i₀) • k u) (k u) = R (E_par i₀ u) (k u) := by
        rw [map_add, map_smul, add_apply, smul_apply,
          hRkk, smul_zero, add_zero]
      change G.form (η u) (R (E_par i₀ u + (u * c_tan i₀) • k u) (k u)
        (E_par i₀ u + (u * c_tan i₀) • k u)) (k u) = φ i₀ u
      rw [hR_add1, map_add, map_smul, map_add, add_apply,
        map_smul, smul_apply, smul_eq_mul]
      have hR_skew : G.form (η u) (R (E_par i₀ u) (k u) (k u)) (k u) = 0 := by
        have hsk := CurvatureOperator.curvatureTensor_metric_skew
          G.toPseudoRiemannianMetric D hmet hreg htor (η u) (E_par i₀ u) (k u) (k u) (k u)
        linarith
      rw [hR_skew, mul_zero, add_zero]
    -- 3. `G(D_u A u, k' u) = Δa i₀ + (-q_fn i₀ u + C_val i₀)`
    have hk'_sm : Jacobi.SmoothAt η' k' u := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := GeodesicFlow.tangentLift_smoothAt (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁))
      rw [modelWithCornersSelf_prod] at h
      exact h
    have hmdA := Jacobi.metric_along_deriv G.toPseudoRiemannianMetric D hmet
      (hη'_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁))
      (hA_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu₁)) hk'_sm
    rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo' isOpen_Ioo hu₁, map_zero, add_zero] at hmdA
    let a₀_v : TangentSpace I₀ (η 0) :=
      hγ₀_0 i₀ ▸ Jacobi.alongRate D (γ₀ i₀) (curveVelocity (I := I₀) (γ₀ i₀)) 0
    let a₁_v : TangentSpace I₀ (η 1) :=
      hγ₁_0 i₀ ▸ Jacobi.alongRate D (γ₁ i₀) (curveVelocity (I := I₀) (γ₁ i₀)) 0
    have hApair_ev : (fun s => G.form (η' s) (A s) (k' s)) =ᶠ[𝓝 u]
        fun s => (1 - s) * G.form (η 0) a₀_v (k 0) + s * G.form (η 1) a₁_v (k 1) + h s := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₁] with s hs
      have hsJ : s ∈ Ioo a b := ⟨ha_a₁.trans hs.1, hs.2.trans hb₁_b⟩
      let P₁_s := MGHD.parallelTransport D hreg η isOpen_Ioo ordConnected_Ioo geo.1 h1J (t₁ := s)
      rw [hpt_eq (hη'_eq hs) (A s) (k' s)
        ((1 - s) • P₀ s a₀_v + s • P₁_s a₁_v + h s • P₀ s L₀) (k s)
        (hA_eq s hs) (hk'_eq_k s hs)]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      have hp0 : G.form (η s) (P₀ s a₀_v) (k s) = G.form (η 0) a₀_v (k 0) := by
        dsimp [P₀, k]
        rw [← parallelTransport_geodesic_velocity D hreg geo h0J hsJ,
          MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
            ordConnected_Ioo geo.1 h0J hsJ]
      have hp1 : G.form (η s) (P₁_s a₁_v) (k s) = G.form (η 1) a₁_v (k 1) := by
        dsimp [P₁_s, k]
        rw [← parallelTransport_geodesic_velocity D hreg geo h1J hsJ,
          MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
            ordConnected_Ioo geo.1 h1J hsJ]
      have hpL : G.form (η s) (P₀ s L₀) (k s) = 1 := by
        dsimp [P₀, k]
        rw [← parallelTransport_geodesic_velocity D hreg geo h0J hsJ,
          MGHD.parallelTransport_preserves_metric (G := G) D hreg hmet isOpen_Ioo
            ordConnected_Ioo geo.1 h0J hsJ, hL₀k]
      rw [hp0, hp1, hpL, mul_one]
    have hd_Arhs : HasDerivAt
        (fun s => (1 - s) * G.form (η 0) a₀_v (k 0) + s * G.form (η 1) a₁_v (k 1) + h s)
        (Δa i₀ + (-q_fn i₀ u + C_val i₀)) u := by
      have hd1 : HasDerivAt (fun s => (1 - s) * G.form (η 0) a₀_v (k 0))
          (-G.form (η 0) a₀_v (k 0)) u := by
        simpa using (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const
          (G.form (η 0) a₀_v (k 0)))
      have hd2 : HasDerivAt (fun s => s * G.form (η 1) a₁_v (k 1))
          (G.form (η 1) a₁_v (k 1)) u := by
        simpa using (hasDerivAt_id' u).mul_const (G.form (η 1) a₁_v (k 1))
      convert (hd1.add hd2).add (hh_der u huJ) using 1
      dsimp [Δa, a₀_v, a₁_v]
      ring
    have hterm1 : G.form (η' u) (Jacobi.alongRate D η' A u) (k' u) =
        Δa i₀ + (-q_fn i₀ u + C_val i₀) :=
      hmdA.unique (hd_Arhs.congr_of_eventuallyEq hApair_ev)
    rw [hterm1, hterm2, hterm3]
    dsimp [q_fn]
    linarith
  -- Conclude via `exists_chronological_of_neg_second_deriv`
  have hvel_center : ∀ u ∈ Ioo a₁ b₁,
      (curveVelocity (I := I₀) (fun r => α (r, 0)) u : E) = (k u : E) := hk'_eq_k
  obtain ⟨v, hv, hchr⟩ := exists_chronological_of_neg_second_deriv T ha₁_0 h1_b₁ hε₁ hα_sm
    (fun _ => rfl) hF_sm
    (fun u hu => by
      have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
      rw [hpt_eq (hα_c u hu₁) _ _ (k u) (k u) (hvel_center u hu₁) (hvel_center u hu₁)]
      exact hnull u ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩)
    (fun u hu => by
      have hu₁ : u ∈ Ioo a₁ b₁ := ⟨ha₁_0.trans_le hu.1, hu.2.trans_lt h1_b₁⟩
      have hT_eq : (T.field (α (u, 0)) : E) = (T.field (η u) : E) := by rw [hα_c u hu₁]
      rw [hpt_eq (hα_c u hu₁) _ _ (T.field (η u)) (k u) hT_eq (hvel_center u hu₁)]
      exact hfut u hu)
    hdF_zero hddF_neg
  have hv_in : v ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [hv.1], hv.2⟩
  rw [(hα_end v hv_in).1, (hα_end v hv_in).2] at hchr
  exact ⟨i₀, v, ⟨hv.1, hv.2.trans_le hε₁_le⟩, hchr⟩

end GeneralDimension

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
