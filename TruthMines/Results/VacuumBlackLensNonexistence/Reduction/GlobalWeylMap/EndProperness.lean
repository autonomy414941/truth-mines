module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.HarmonicConjugate
public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.AsymptoticClosure
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.GlobalBijection
import TruthMines.Core.Geometry.Lorentzian.NormalLength.Paths
import TruthMines.Core.Geometry.Lorentzian.CausalCone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-Region Compactness, Asymptotic Circularization Bridge, and Weyl Properness

Establishes the global topological and asymptotic foundations for the Weyl map
`F_B = (yB, xB) : c1.B_reg → HalfPlane`:

1. **Spacetime end inclusion and slice compactness (`isCompact_slice_yM_ge_not_far`)**:
   Shows `S.endRegion ⊆ S.exterior`, proves that any slice point with `yM > 0` lies in
   `S.exterior`, and establishes compactness of `{p ∈ S.slice ∩ S.exterior | ε ≤ yM S p ∧
   p ∉ S.endChart '' endDomain R_e}` using `S.slice_compact_core`, uniform `C¹` bounds from
   `S.endChart_decay`, and causal diamond enclosure (`S.exterior_compactDiamonds`) near the
   boundary `{spatialRadius = S.R_end}`.
2. **Asymptotically circularized end bridge (`exists_normalizedHarmonicConjugate`)**:
   Connects `c1.endCirc` to `Asymptotics.doubledCoordHyp_of_decay`, normalizing the global sign
   of the harmonic conjugate `xB` so `dx_pol = +*_{q_end} dy_pol` on the far polar quadrant.
3. **Properness and unique far regular preimage (`weylMapB_isProperMap`,
   `exists_unique_far_regular_preimage`)**:
   Proves radial growth `rad 0 (F_B ...) ≥ (spatialRadius x)² / 2` in the far end, global
   properness `IsProperMap (weylMapB nhc)`, and existence of a far regular point `b_*` with
   nonvanishing gradient whose fiber under `weylMapB nhc` is a singleton `{b_*}`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology Bundle
open scoped ContDiff Manifold Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## 1. Spacetime End Inclusion, Slice Exteriority, and End-Chart Killing Pullback -/

theorem spatialRadius_timeShift5 (s : ℝ) (x : Coord5) :
    spatialRadius (timeShift5 s x) = spatialRadius x := by
  simp [spatialRadius, timeShift5]

theorem spatialRadius_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) :
    spatialRadius (axialRot5 θ₁ θ₂ x) = spatialRadius x := by
  unfold spatialRadius axialRot5
  congr 1
  have h1 : (Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2) ^ 2 +
      (Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  have h2 : (Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4) ^ 2 +
      (Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₂]
  change (Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2) ^ 2 +
      (Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2) ^ 2 +
      (Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4) ^ 2 +
      (Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4) ^ 2 =
      x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
  linarith

theorem isOpen_endDomain_local (R : ℝ) : IsOpen (endDomain R) := by
  have hcont : Continuous spatialRadius := by
    unfold spatialRadius
    exact ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2)).sqrt
  exact isOpen_lt continuous_const hcont

theorem endRegion_subset_exterior (S : SmoothVacuumBlackHoleExterior) :
    S.endRegion ⊆ S.exterior := by
  rintro p ⟨x, hx, rfl⟩
  let γ : ℝ → S.M := fun t => S.stationFlow t (S.endChart x)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ :=
    S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ_mem : ∀ t : ℝ, γ t ∈ S.endRegion := fun t => by
    refine ⟨timeShift5 t x, ?_, ?_⟩
    · change S.R_end < spatialRadius (timeShift5 t x)
      rw [spatialRadius_timeShift5]; exact hx
    · exact S.endChart_station t x hx
  have hγ_vel : ∀ t : ℝ, curveVelocity (I := 𝓘(ℝ, Coord5)) γ t = S.T (γ t) := by
    intro t
    unfold curveVelocity
    rw [S.T_gen (γ t)]
    have hfun : γ = (fun u : ℝ => S.stationFlow u (γ t)) ∘ (fun s : ℝ => s - t) := by
      funext s
      simp only [Function.comp_apply, γ, ← S.station_add, sub_add_cancel]
    have hdiff_outer : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun u : ℝ => S.stationFlow u (γ t)) (t - t) :=
      (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const) (t - t)).mdifferentiableAt (by simp)
    have hdiff_inner : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t :=
      ((hasDerivAt_id' t).sub_const t).differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := fun s : ℝ => s - t) (g := fun u : ℝ => S.stationFlow u (γ t))
      t hdiff_outer hdiff_inner
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
    rw [← hfun] at hval
    have hsub_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) = ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (t - t)) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun s : ℝ => s - t) t (1 : ℝ) = (1 : ℝ)
      rw [((hasDerivAt_id' t).sub_const t).hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u : ℝ => S.stationFlow u (γ t)) (t - t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)) at hval
    rw [hsub_d] at hval
    have hzero : t - t = 0 := sub_self t
    have hstep : ∀ (u : ℝ), u = 0 →
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => S.stationFlow s (γ t)) u
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) u) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => S.stationFlow s (γ t)) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := by
      rintro _ rfl; rfl
    exact hval.trans (hstep (t - t) hzero)
  have hpiece : ∀ a b : ℝ, a < b → S.timeOrient.Chronological (γ a) (γ b) := fun a b hab => by
    refine TimeOrientation.TimelikePiece.chronological ⟨{
      start := a
      finish := b
      ordered := hab
      curve := γ
      start_eq := rfl
      finish_eq := rfl
      smooth := fun t _ => hγ_sm t }, ?_⟩
    refine ⟨hγ_sm.contMDiffOn, fun t _ => ?_⟩
    rw [hγ_vel t]
    exact S.end_T_futureTimelike (γ t) (hγ_mem t)
  have hγ0 : γ 0 = S.endChart x := S.station_zero _
  refine ⟨⟨γ 1, hγ_mem 1, ?_⟩, ⟨γ (-1), hγ_mem (-1), ?_⟩⟩
  · simpa [hγ0] using hpiece 0 1 zero_lt_one
  · simpa [hγ0] using hpiece (-1) 0 (by norm_num)

theorem slice_mem_exterior_of_yM_pos (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.slice) (hy : 0 < yM S p) : p ∈ S.exterior := by
  rcases S.slice_subset hp with h | h
  · exact h
  · linarith [yM_eq_zero_on_futureHorizon S h]

/-- Smoothness of the coordinate metric pullback along any smooth local 5D diffeomorphism. -/
theorem metric_pullback_smooth_of_local_diffeo (S : SmoothVacuumBlackHoleExterior)
    {U : Set Coord5} (hU : IsOpen U) {F : Coord5 → S.M}
    (hF : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x))
    (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x =>
      S.g.form (F x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1))) U := by
  intro x₀ hx₀
  obtain ⟨c, hc_atlas, _, hx₀t, _, hc_symm⟩ :=
    exists_chart_of_local_diffeo hU hF hx₀ (hbij x₀ hx₀)
  have hsm : ContDiffAt ℝ ∞
      (fun x => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c x
        (Pi.single i 1) (Pi.single j 1)) x₀ := by
    have h1 := (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_atlas).contDiffAt
      (c.open_target.mem_nhds hx₀t)
    exact (h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hev : (fun x => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c x
      (Pi.single i 1) (Pi.single j 1)) =ᶠ[𝓝 x₀]
      (fun x => S.g.form (F x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1))) := by
    filter_upwards [c.open_target.mem_nhds hx₀t] with x hx
    have hcsym_ev : c.symm =ᶠ[𝓝 x] F :=
      Filter.eventually_of_mem (c.open_target.mem_nhds hx) hc_symm
    have hder : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm x =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x := hcsym_ev.mfderiv_eq
    have hpt : c.symm x = F x := hc_symm x hx
    have hfield_eq : ∀ u : Coord5,
        AtlasChart.field c u (c.symm x) = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm x u := by
      intro u
      have hcsym_src : c.symm x ∈ c.source := c.map_target hx
      apply (AtlasChart.deriv_invertible c hc_atlas hcsym_src).injective
      rw [AtlasChart.push_field c hc_atlas u hcsym_src]
      have hcomp := mfderiv_comp x
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas hcsym_src).mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas hx).mdifferentiableAt (by simp))
      have hev_id : (c ∘ c.symm) =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (c.open_target.mem_nhds hx) fun y hy => c.right_inv hy
      have hfd : fderiv ℝ (c ∘ c.symm) x = ContinuousLinearMap.id ℝ Coord5 := by
        rw [hev_id.fderiv_eq, fderiv_id]
      have hval := DFunLike.congr_fun hcomp u
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c ∘ c.symm) x u =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (c.symm x)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm x u) at hval
      rw [mfderiv_eq_fderiv] at hval
      change fderiv ℝ (c ∘ c.symm) x u = _ at hval
      rw [hfd] at hval
      exact hval
    have hmet_f : AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c x
        (Pi.single i 1) (Pi.single j 1) =
        S.g.form (c.symm x)
          (AtlasChart.field c (Pi.single i 1) (c.symm x))
          (AtlasChart.field c (Pi.single j 1) (c.symm x)) := rfl
    rw [hmet_f, hfield_eq, hfield_eq]
    have hstep : ∀ (q : S.M) (hq : q = F x),
        S.g.form q
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm x (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm x (Pi.single j 1)) =
        S.g.form (F x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1)) := by
      intro q hq; subst hq
      rw [hder]
      rfl
    exact hstep (c.symm x) hpt
  exact (hsm.congr_of_eventuallyEq hev.symm).contDiffWithinAt

private theorem hasDerivAt_coord5 {f : ℝ → Coord5} {v : Coord5} {t : ℝ}
    (hf : ∀ i : Fin 5, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h := hasFDerivAt_pi.mpr fun i => (hf i).hasFDerivAt
  convert h using 1
  apply ContinuousLinearMap.ext; intro s; funext i
  simp [ContinuousLinearMap.toSpanSingleton_apply]

private theorem hasDerivAt_plane {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => ((f s, g s) : Plane)) (f', g') t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hf.hasFDerivAt.prodMk hg.hasFDerivAt using 1
  apply ContinuousLinearMap.ext; intro s; ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- Pushforward of the Killing fields `(T, Φ₁, Φ₂)` under any equivariant 5D map `F : Coord5 → S.M`
on `endDomain R`. -/
theorem equivariant_endMap_killingVec (S : SmoothVacuumBlackHoleExterior) {R : ℝ}
    {F : Coord5 → S.M}
    (hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F (endDomain R))
    (hF_stat : ∀ s x, R < spatialRadius x → F (timeShift5 s x) = S.stationFlow s (F x))
    (hF_ax : ∀ θ₁ θ₂ x, R < spatialRadius x → F (axialRot5 θ₁ θ₂ x) = S.axialFlow θ₁ θ₂ (F x))
    {x : Coord5} (hx : x ∈ endDomain R) :
    S.T (F x) = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single 0 1) ∧
    S.Φ₁ (F x) = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (![0, -x 2, x 1, 0, 0]) ∧
    S.Φ₂ (F x) = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (![0, 0, 0, -x 4, x 3]) := by
  have hF_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x :=
    (hF_sm.contMDiffAt ((isOpen_endDomain_local R).mem_nhds hx)).mdifferentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [S.T_gen (F x)]
    have hcurve : (fun s : ℝ => S.stationFlow s (F x)) = F ∘ (fun s : ℝ => timeShift5 s x) :=
      funext fun s => (hF_stat s x hx).symm
    have hinner : HasDerivAt (fun s : ℝ => timeShift5 s x) (Pi.single 0 (1 : ℝ)) 0 := by
      simpa [timeShift5] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add x
    have hinner_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => timeShift5 s x) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = Pi.single 0 (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun s => timeShift5 s x) (0 : ℝ) (1 : ℝ) = Pi.single 0 (1 : ℝ)
      rw [hinner.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    have hts0 : timeShift5 0 x = x := by simp [timeShift5]
    have hcomp := mfderiv_comp (0 : ℝ) (by rwa [hts0]) hinner.differentiableAt.mdifferentiableAt
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (F ∘ fun s => timeShift5 s x) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F (timeShift5 0 x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => timeShift5 s x) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval
    rw [hinner_d] at hval
    have hstep : ∀ (y : Coord5), y = x →
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F y (Pi.single 0 1) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single 0 1) := by rintro _ rfl; rfl
    rw [hcurve]
    exact hval.trans (hstep (timeShift5 0 x) hts0)
  · rw [S.Φ₁_gen (F x)]
    have hcurve : (fun θ : ℝ => S.axialFlow θ 0 (F x)) = F ∘ (fun θ : ℝ => axialRot5 θ 0 x) :=
      funext fun θ => (hF_ax θ 0 x hx).symm
    have hinner : HasDerivAt (fun θ : ℝ => axialRot5 θ 0 x) (![0, -x 2, x 1, 0, 0]) 0 := by
      apply hasDerivAt_coord5
      intro i
      fin_cases i
      · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 0)
      · have h1 := ((Real.hasDerivAt_cos 0).mul_const (x 1)).sub ((Real.hasDerivAt_sin 0).mul_const (x 2))
        have hf : (fun s => axialRot5 s 0 x 1) = (fun y => Real.cos y * x 1) - (fun y => Real.sin y * x 2) := by
          funext s; simp [axialRot5]
        have hv : (![0, -x 2, x 1, 0, 0] : Coord5) 1 = -Real.sin 0 * x 1 - Real.cos 0 * x 2 := by simp
        change HasDerivAt (fun s => axialRot5 s 0 x 1) ((![0, -x 2, x 1, 0, 0] : Coord5) 1) 0
        rw [hf, hv]; exact h1
      · have h2 := ((Real.hasDerivAt_sin 0).mul_const (x 1)).add ((Real.hasDerivAt_cos 0).mul_const (x 2))
        have hf : (fun s => axialRot5 s 0 x 2) = (fun y => Real.sin y * x 1) + (fun y => Real.cos y * x 2) := by
          funext s; simp [axialRot5]
        have hv : (![0, -x 2, x 1, 0, 0] : Coord5) 2 = Real.cos 0 * x 1 + -Real.sin 0 * x 2 := by simp
        change HasDerivAt (fun s => axialRot5 s 0 x 2) ((![0, -x 2, x 1, 0, 0] : Coord5) 2) 0
        rw [hf, hv]; exact h2
      · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 3)
      · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 4)
    have hinner_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 θ 0 x) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = ![0, -x 2, x 1, 0, 0] := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun θ => axialRot5 θ 0 x) (0 : ℝ) (1 : ℝ) = ![0, -x 2, x 1, 0, 0]
      rw [hinner.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    have hrot0 : axialRot5 0 0 x = x := by ext i; fin_cases i <;> simp [axialRot5]
    have hcomp := mfderiv_comp (0 : ℝ) (by rwa [hrot0]) hinner.differentiableAt.mdifferentiableAt
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (F ∘ fun θ => axialRot5 θ 0 x) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F (axialRot5 0 0 x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => axialRot5 θ 0 x) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval
    rw [hinner_d] at hval
    have hstep : ∀ (y : Coord5), y = x →
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F y (![0, -x 2, x 1, 0, 0]) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (![0, -x 2, x 1, 0, 0]) := by rintro _ rfl; rfl
    rw [hcurve]
    exact hval.trans (hstep (axialRot5 0 0 x) hrot0)
  · rw [S.Φ₂_gen (F x)]
    have hcurve : (fun θ : ℝ => S.axialFlow 0 θ (F x)) = F ∘ (fun θ : ℝ => axialRot5 0 θ x) :=
      funext fun θ => (hF_ax 0 θ x hx).symm
    have hinner : HasDerivAt (fun θ : ℝ => axialRot5 0 θ x) (![0, 0, 0, -x 4, x 3]) 0 := by
      apply hasDerivAt_coord5
      intro i
      fin_cases i
      · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 0)
      · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 1)
      · simpa [axialRot5] using hasDerivAt_const (0 : ℝ) (x 2)
      · have h1 := ((Real.hasDerivAt_cos 0).mul_const (x 3)).sub ((Real.hasDerivAt_sin 0).mul_const (x 4))
        have hf : (fun s => axialRot5 0 s x 3) = (fun y => Real.cos y * x 3) - (fun y => Real.sin y * x 4) := by
          funext s; simp [axialRot5]
        have hv : (![0, 0, 0, -x 4, x 3] : Coord5) 3 = -Real.sin 0 * x 3 - Real.cos 0 * x 4 := by simp
        change HasDerivAt (fun s => axialRot5 0 s x 3) ((![0, 0, 0, -x 4, x 3] : Coord5) 3) 0
        rw [hf, hv]; exact h1
      · have h2 := ((Real.hasDerivAt_sin 0).mul_const (x 3)).add ((Real.hasDerivAt_cos 0).mul_const (x 4))
        have hf : (fun s => axialRot5 0 s x 4) = (fun y => Real.sin y * x 3) + (fun y => Real.cos y * x 4) := by
          funext s; simp [axialRot5]
        have hv : (![0, 0, 0, -x 4, x 3] : Coord5) 4 = Real.cos 0 * x 3 + -Real.sin 0 * x 4 := by simp
        change HasDerivAt (fun s => axialRot5 0 s x 4) ((![0, 0, 0, -x 4, x 3] : Coord5) 4) 0
        rw [hf, hv]; exact h2
    have hinner_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 0 θ x) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = ![0, 0, 0, -x 4, x 3] := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun θ => axialRot5 0 θ x) (0 : ℝ) (1 : ℝ) = ![0, 0, 0, -x 4, x 3]
      rw [hinner.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    have hrot0 : axialRot5 0 0 x = x := by ext i; fin_cases i <;> simp [axialRot5]
    have hcomp := mfderiv_comp (0 : ℝ) (by rwa [hrot0]) hinner.differentiableAt.mdifferentiableAt
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (F ∘ fun θ => axialRot5 0 θ x) (0 : ℝ)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F (axialRot5 0 0 x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => axialRot5 0 θ x) (0 : ℝ)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval
    rw [hinner_d] at hval
    have hstep : ∀ (y : Coord5), y = x →
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F y (![0, 0, 0, -x 4, x 3]) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (![0, 0, 0, -x 4, x 3]) := by rintro _ rfl; rfl
    rw [hcurve]
    exact hval.trans (hstep (axialRot5 0 0 x) hrot0)

theorem endChart_diffeo (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x) := by
  have hF := (S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have hFinv := (S.endChartInv_smooth.contMDiffAt (S.endChart_open.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have hleft : S.endChartInv ∘ S.endChart =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((isOpen_endDomain_local S.R_end).mem_nhds hx) S.endChart_left_inv
  have hcomp := mfderiv_comp x hFinv hF
  have hfd : fderiv ℝ (S.endChartInv ∘ S.endChart) x = ContinuousLinearMap.id ℝ Coord5 := by
    rw [hleft.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x) := by
    intro u v huv
    have h1 := DFunLike.congr_fun hcomp u
    have h2 := DFunLike.congr_fun hcomp v
    rw [mfderiv_eq_fderiv, hfd] at h1 h2
    change u = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x u) at h1
    change v = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x v) at h2
    rw [h1, h2, huv]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem endChart_mem_regularExterior_of_axes (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) (h12 : x 1 ≠ 0 ∨ x 2 ≠ 0) (h34 : x 3 ≠ 0 ∨ x 4 ≠ 0) :
    S.endChart x ∈ regularExterior S := by
  refine ⟨endRegion_subset_exterior S ⟨x, hx, rfl⟩, fun c hc => ?_⟩
  obtain ⟨_, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S S.endChart_smooth
    S.endChart_station S.endChart_axial hx
  rw [hΦ₁, hΦ₂, ← map_smul, ← map_smul, ← map_add] at hc
  have hzero : c 0 • (![0, -x 2, x 1, 0, 0] : Coord5) + c 1 • (![0, 0, 0, -x 4, x 3] : Coord5) = 0 :=
    (endChart_diffeo S hx).1 (hc.trans (map_zero _).symm)
  ext i
  fin_cases i
  · rcases h12 with h1 | h2
    · have := congrFun hzero 2; simp at this; exact this.resolve_right h1
    · have := congrFun hzero 1; simp at this; exact this.resolve_right h2
  · rcases h34 with h3 | h4
    · have := congrFun hzero 4; simp at this; exact this.resolve_right h3
    · have := congrFun hzero 3; simp at this; exact this.resolve_right h4

/-! ## 2. Diamond-Compactness of `{p ∈ S.slice ∩ S.exterior | ε ≤ yM S p ∧ p ∉ endChart '' endDomain R_e}` -/

/-- Explicit algebraic timelike linear combination for any `3×3` symmetric Gram matrix with
bounded entries, nonpositive `(0, 0)` entry, PSD angular `2×2` block, and determinant `≤ -d`. -/
private theorem symmetric_gram_timelike_combination {G₀ : Matrix (Fin 3) (Fin 3) ℝ} {B d : ℝ}
    (hB : 1 ≤ B) (_hd : 0 < d)
    (hsym : G₀ᵀ = G₀)
    (hbd : ∀ i j : Fin 3, |G₀ i j| ≤ B)
    (hg00 : G₀ 0 0 ≤ 0)
    (hpsd : ∀ u v : ℝ, 0 ≤ u ^ 2 * G₀ 1 1 + 2 * u * v * G₀ 1 2 + v ^ 2 * G₀ 2 2)
    (hdet : G₀.det ≤ -d) :
    let c₁ : ℝ := -G₀ 0 1 / (4 * B)
    let c₂ : ℝ := -G₀ 0 2 / (4 * B)
    |c₁| ≤ 1 / 4 ∧ |c₂| ≤ 1 / 4 ∧
    (![1, c₁, c₂] : Fin 3 → ℝ) ⬝ᵥ (G₀ *ᵥ ![1, c₁, c₂]) ≤ -(3 * d) / (16 * B ^ 2) := by
  intro c₁ c₂
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hs10 : G₀ 1 0 = G₀ 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 1
  have hs20 : G₀ 2 0 = G₀ 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 2
  have hs21 : G₀ 2 1 = G₀ 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 1) 2
  have hg11_nn : 0 ≤ G₀ 1 1 := by simpa using hpsd 1 0
  have hg22_nn : 0 ≤ G₀ 2 2 := by simpa using hpsd 0 1
  have hg11_le : G₀ 1 1 ≤ B := (abs_le.mp (hbd 1 1)).2
  have hg22_le : G₀ 2 2 ≤ B := (abs_le.mp (hbd 2 2)).2
  have hg12_bd : |G₀ 1 2| ≤ B := hbd 1 2
  have hc1_bd : |c₁| ≤ 1 / 4 := by
    simp only [c₁, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hB_pos]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hbd 0 1]
  have hc2_bd : |c₂| ≤ 1 / 4 := by
    simp only [c₂, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hB_pos]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hbd 0 2]
  have hΔ_nn : 0 ≤ G₀ 1 1 * G₀ 2 2 - G₀ 1 2 ^ 2 := by
    by_cases h11 : G₀ 1 1 = 0
    · have h12 : G₀ 1 2 = 0 := by
        by_contra hne
        have h := hpsd (-(G₀ 2 2 + 1) / (2 * G₀ 1 2)) 1
        rw [h11] at h
        have hsimp : 2 * (-(G₀ 2 2 + 1) / (2 * G₀ 1 2)) * 1 * G₀ 1 2 = -(G₀ 2 2 + 1) := by
          field_simp [hne]
        linarith only [h, hsimp]
      rw [h11, h12]; norm_num
    · have h11_pos : 0 < G₀ 1 1 := lt_of_le_of_ne hg11_nn (Ne.symm h11)
      have h := hpsd (-G₀ 1 2) (G₀ 1 1)
      have hid : (-G₀ 1 2) ^ 2 * G₀ 1 1 + 2 * (-G₀ 1 2) * G₀ 1 1 * G₀ 1 2 +
          G₀ 1 1 ^ 2 * G₀ 2 2 = G₀ 1 1 * (G₀ 1 1 * G₀ 2 2 - G₀ 1 2 ^ 2) := by ring
      rw [hid] at h
      exact nonneg_of_mul_nonneg_right h h11_pos
  have hΔ_le : G₀ 1 1 * G₀ 2 2 - G₀ 1 2 ^ 2 ≤ B ^ 2 := by
    nlinarith only [hg11_nn, hg22_nn, hg11_le, hg22_le, sq_nonneg (G₀ 1 2)]
  have hcross_abs : |2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2| ≤ B * (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) := by
    have h1 : |2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2| = |G₀ 1 2| * (2 * |G₀ 0 1| * |G₀ 0 2|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [h1]
    have ham : 2 * |G₀ 0 1| * |G₀ 0 2| ≤ G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2 := by
      have := sq_nonneg (|G₀ 0 1| - |G₀ 0 2|)
      nlinarith only [this, sq_abs (G₀ 0 1), sq_abs (G₀ 0 2)]
    exact (mul_le_mul hg12_bd ham (by positivity) hB_pos.le)
  have hq_ang1 : G₀ 1 1 * G₀ 0 1 ^ 2 + 2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2 + G₀ 2 2 * G₀ 0 2 ^ 2 ≤
      2 * B * (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) := by
    have hca := (abs_le.mp hcross_abs).2
    nlinarith only [hca, hg11_le, hg22_le, sq_nonneg (G₀ 0 1), sq_nonneg (G₀ 0 2)]
  have hq_ang2 : G₀ 2 2 * G₀ 0 1 ^ 2 - 2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2 + G₀ 1 1 * G₀ 0 2 ^ 2 ≤
      2 * B * (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) := by
    have hca := (abs_le.mp hcross_abs).1
    nlinarith only [hca, hg11_le, hg22_le, sq_nonneg (G₀ 0 1), sq_nonneg (G₀ 0 2)]
  have hdet_exp : G₀.det =
      G₀ 0 0 * (G₀ 1 1 * G₀ 2 2 - G₀ 1 2 ^ 2) -
      (G₀ 2 2 * G₀ 0 1 ^ 2 - 2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2 + G₀ 1 1 * G₀ 0 2 ^ 2) := by
    rw [Matrix.det_fin_three, hs10, hs20, hs21]; ring
  have hdet_lb : B ^ 2 * G₀ 0 0 - 2 * B * (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) ≤ G₀.det := by
    rw [hdet_exp]
    have h00_mul : B ^ 2 * G₀ 0 0 ≤ G₀ 0 0 * (G₀ 1 1 * G₀ 2 2 - G₀ 1 2 ^ 2) := by
      nlinarith only [hg00, hΔ_le]
    linarith only [h00_mul, hq_ang2]
  have hquad_exp : (![1, c₁, c₂] : Fin 3 → ℝ) ⬝ᵥ (G₀ *ᵥ ![1, c₁, c₂]) =
      G₀ 0 0 - (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) / (2 * B) +
      (G₀ 1 1 * G₀ 0 1 ^ 2 + 2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2 + G₀ 2 2 * G₀ 0 2 ^ 2) / (16 * B ^ 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hs10, hs20, hs21, c₁, c₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hB_pos.ne']
    ring
  refine ⟨hc1_bd, hc2_bd, ?_⟩
  rw [hquad_exp]
  have h16B2_pos : 0 < 16 * B ^ 2 := by positivity
  rw [le_div_iff₀ h16B2_pos]
  have hmul_lhs : (G₀ 0 0 - (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) / (2 * B) +
      (G₀ 1 1 * G₀ 0 1 ^ 2 + 2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2 + G₀ 2 2 * G₀ 0 2 ^ 2) / (16 * B ^ 2)) *
      (16 * B ^ 2) =
      16 * B ^ 2 * G₀ 0 0 - 8 * B * (G₀ 0 1 ^ 2 + G₀ 0 2 ^ 2) +
      (G₀ 1 1 * G₀ 0 1 ^ 2 + 2 * G₀ 1 2 * G₀ 0 1 * G₀ 0 2 + G₀ 2 2 * G₀ 0 2 ^ 2) := by
    field_simp [hB_pos.ne']
    ring
  rw [hmul_lhs]
  have h13B2 : 16 * B ^ 2 * G₀ 0 0 ≤ 3 * B ^ 2 * G₀ 0 0 := by nlinarith only [hg00, sq_nonneg B]
  linarith only [h13B2, hq_ang1, hdet_lb, hdet]

/-- Metric entries in `S.endChart` coordinates. -/
private def endChartMetric (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) : ℝ :=
  S.g.form (S.endChart x)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single i 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single j 1))

private theorem endChartMetric_smooth (S : SmoothVacuumBlackHoleExterior) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => endChartMetric S x i j) (endDomain S.R_end) :=
  metric_pullback_smooth_of_local_diffeo S (isOpen_endDomain_local S.R_end) S.endChart_smooth
    (fun _ hx => endChart_diffeo S hx) i j

private theorem endChartMetric_symm (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) :
    endChartMetric S x j i = endChartMetric S x i j :=
  S.g.symmetric _ _ _

private theorem endChartMetric_timeShift5 (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) (i j : Fin 5) :
    endChartMetric S (timeShift5 s x) i j = endChartMetric S x i j := by
  have hx' : timeShift5 s x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius (timeShift5 s x); rwa [spatialRadius_timeShift5]
  have hpush : ∀ k : Fin 5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 s x) (Pi.single k 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.endChart x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single k 1)) := by
    intro k
    have hev : S.endChart ∘ timeShift5 s =ᶠ[𝓝 x] S.stationFlow s ∘ S.endChart :=
      Filter.eventually_of_mem ((isOpen_endDomain_local S.R_end).mem_nhds hx)
        fun y hy => S.endChart_station s y hy
    have hts_d : HasFDerivAt (timeShift5 s) (ContinuousLinearMap.id ℝ Coord5) x := by
      simpa [timeShift5] using (hasFDerivAt_id (𝕜 := ℝ) x).add_const (s • (Pi.single 0 (1 : ℝ) : Coord5))
    have hF_x : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x :=
      (S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
    have hF_x' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 s x) :=
      (S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hx')).mdifferentiableAt (by simp)
    have hst_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.endChart x) :=
      (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id) (S.endChart x)).mdifferentiableAt (by simp)
    have hc1 := mfderiv_comp x hF_x' hts_d.differentiableAt.mdifferentiableAt
    have hc2 := mfderiv_comp x hst_d hF_x
    have h1 := DFunLike.congr_fun hc1 (Pi.single k 1)
    have h2 := DFunLike.congr_fun hc2 (Pi.single k 1)
    have hts_m : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 s) x (Pi.single k 1) = Pi.single k 1 := by
      rw [mfderiv_eq_fderiv]; rw [hts_d.fderiv]; rfl
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.endChart ∘ timeShift5 s) x (Pi.single k 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 s x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 s) x (Pi.single k 1)) at h1
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s ∘ S.endChart) x (Pi.single k 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.endChart x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single k 1)) at h2
    rw [hts_m] at h1
    exact h1.symm.trans ((DFunLike.congr_fun hev.mfderiv_eq (Pi.single k 1)).trans h2)
  unfold endChartMetric
  rw [hpush i, hpush j, S.endChart_station s x hx]
  exact S.station_isom s (S.endChart x) _ _

private theorem endChartMetric_quad (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (u v : Coord5) :
    S.g.form (S.endChart x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x v) =
    ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * endChartMetric S x i j := by
  let L := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x
  let e : Fin 5 → TangentSpace 𝓘(ℝ, Coord5) x := fun i => Pi.single i (1 : ℝ)
  have hu0 : u = ∑ i : Fin 5, u i • (Pi.single i (1 : ℝ) : Coord5) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv0 : v = ∑ j : Fin 5, v j • (Pi.single j (1 : ℝ) : Coord5) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hu : (u : TangentSpace 𝓘(ℝ, Coord5) x) = ∑ i : Fin 5, u i • e i := hu0
  have hv : (v : TangentSpace 𝓘(ℝ, Coord5) x) = ∑ j : Fin 5, v j • e j := hv0
  have hLu : L u = ∑ i : Fin 5, u i • L (e i) := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul L (u i) (e i)
  have hLv : L v = ∑ j : Fin 5, v j • L (e j) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul L (v j) (e j)
  have hsum_l : ∀ (s : Finset (Fin 5)) (f : Fin 5 → TangentSpace 𝓘(ℝ, Coord5) (S.endChart x))
      (w : TangentSpace 𝓘(ℝ, Coord5) (S.endChart x)),
      S.g.form (S.endChart x) (∑ i ∈ s, f i) w = ∑ i ∈ s, S.g.form (S.endChart x) (f i) w := by
    intro s f w
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, map_zero]; rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, map_add]
      change S.g.form (S.endChart x) (f a) w + S.g.form (S.endChart x) (∑ i ∈ s, f i) w = _
      rw [ih, Finset.sum_cons]
  have hsm_l : ∀ (c : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, Coord5) (S.endChart x)),
      S.g.form (S.endChart x) (c • w₁) w₂ = c * S.g.form (S.endChart x) w₁ w₂ :=
    fun c w₁ w₂ => by rw [map_smul]; rfl
  change S.g.form (S.endChart x) (L u) (L v) = _
  rw [hLu, hLv, hsum_l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsm_l, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  change u i * (v j * endChartMetric S x i j) = u i * v j * endChartMetric S x i j
  ring

private theorem endChart_uniform_C1_bounds (S : SmoothVacuumBlackHoleExterior) :
    ∃ M₀ M₁ : ℝ, 1 ≤ M₀ ∧ 1 ≤ M₁ ∧
      ∀ x ∈ endDomain S.R_end, ∀ i j : Fin 5,
        |endChartMetric S x i j| ≤ M₀ ∧
        ‖fderiv ℝ (fun y => endChartMetric S y i j) x‖ ≤ M₁ := by
  have hR_pos : 0 < S.R_end := S.R_end_pos
  have hα_pos : 0 < S.α_decay := by linarith only [S.α_decay_ge]
  have hpair : ∀ i j : Fin 5, ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ x ∈ endDomain S.R_end,
        |endChartMetric S x i j| ≤ C₀ ∧
        ‖fderiv ℝ (fun y => endChartMetric S y i j) x‖ ≤ C₁ := by
    intro i j
    obtain ⟨K₀, hK₀⟩ := S.endChart_decay i j 0
    obtain ⟨K₁, hK₁⟩ := S.endChart_decay i j 1
    let C₀ : ℝ := max K₀ 0 * S.R_end ^ (-S.α_decay) + |minkowski5 i j|
    let C₁ : ℝ := max K₁ 0 * S.R_end ^ (-S.α_decay - 1)
    refine ⟨C₀, C₁, by positivity, by positivity, fun x hx => ⟨?_, ?_⟩⟩
    · have h0 := hK₀ x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have hpow : (spatialRadius x) ^ (-S.α_decay - ((0 : ℕ) : ℝ)) ≤ S.R_end ^ (-S.α_decay) := by
        simp only [Nat.cast_zero, sub_zero]
        exact Real.rpow_le_rpow_of_nonpos hR_pos hx.le (by linarith only [hα_pos])
      have hle : |endChartMetric S x i j - minkowski5 i j| ≤ max K₀ 0 * S.R_end ^ (-S.α_decay) :=
        h0.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (lt_trans hR_pos hx).le _)).trans
          (mul_le_mul_of_nonneg_left hpow (le_max_right _ _)))
      have htri : |endChartMetric S x i j| ≤ |endChartMetric S x i j - minkowski5 i j| + |minkowski5 i j| := by
        simpa [sub_add_cancel] using abs_add_le (endChartMetric S x i j - minkowski5 i j) (minkowski5 i j)
      linarith only [htri, hle]
    · have h1 := hK₁ x hx
      rw [norm_iteratedFDeriv_one] at h1
      change ‖fderiv ℝ (fun y => endChartMetric S y i j - minkowski5 i j) x‖ ≤ _ at h1
      have hfd_eq : fderiv ℝ (fun y => endChartMetric S y i j - minkowski5 i j) x =
          fderiv ℝ (fun y => endChartMetric S y i j) x := by
        have hdiff : DifferentiableAt ℝ (fun y => endChartMetric S y i j) x :=
          ((endChartMetric_smooth S i j).contDiffAt
            ((isOpen_endDomain_local S.R_end).mem_nhds hx)).differentiableAt (by simp)
        exact (hdiff.hasFDerivAt.sub_const (minkowski5 i j)).fderiv
      rw [hfd_eq] at h1
      have hpow : (spatialRadius x) ^ (-S.α_decay - ((1 : ℕ) : ℝ)) ≤ S.R_end ^ (-S.α_decay - 1) := by
        simp only [Nat.cast_one]
        exact Real.rpow_le_rpow_of_nonpos hR_pos hx.le (by linarith only [hα_pos])
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (lt_trans hR_pos hx).le _)).trans
        (mul_le_mul_of_nonneg_left hpow (le_max_right _ _)))
  choose C₀ C₁ hC₀ hC₁ hbd using hpair
  let M₀ : ℝ := 1 + ∑ i : Fin 5, ∑ j : Fin 5, C₀ i j
  let M₁ : ℝ := 1 + ∑ i : Fin 5, ∑ j : Fin 5, C₁ i j
  have hsum0 : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, C₀ i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC₀ i j
  have hsum1 : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, C₁ i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC₁ i j
  refine ⟨M₀, M₁, by linarith only [hsum0], by linarith only [hsum1], fun x hx i j => ?_⟩
  have hle0 : C₀ i j ≤ ∑ a : Fin 5, ∑ b : Fin 5, C₀ a b := by
    have h1 : C₀ i j ≤ ∑ b : Fin 5, C₀ i b :=
      Finset.single_le_sum (fun b _ => hC₀ i b) (Finset.mem_univ j)
    have h2 : ∑ b : Fin 5, C₀ i b ≤ ∑ a : Fin 5, ∑ b : Fin 5, C₀ a b :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hC₀ a b) (Finset.mem_univ i)
    linarith only [h1, h2]
  have hle1 : C₁ i j ≤ ∑ a : Fin 5, ∑ b : Fin 5, C₁ a b := by
    have h1 : C₁ i j ≤ ∑ b : Fin 5, C₁ i b :=
      Finset.single_le_sum (fun b _ => hC₁ i b) (Finset.mem_univ j)
    have h2 : ∑ b : Fin 5, C₁ i b ≤ ∑ a : Fin 5, ∑ b : Fin 5, C₁ a b :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hC₁ a b) (Finset.mem_univ i)
    linarith only [h1, h2]
  exact ⟨(hbd i j x hx).1.trans (by linarith only [hle0]),
    (hbd i j x hx).2.trans (by linarith only [hle1])⟩

private theorem endChart_angular_quad_nonneg (S : SmoothVacuumBlackHoleExterior)
    (c₁ c₂ : ℝ) {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    0 ≤ S.g.form (S.endChart x)
      (c₁ • S.Φ₁ (S.endChart x) + c₂ • S.Φ₂ (S.endChart x))
      (c₁ • S.Φ₁ (S.endChart x) + c₂ • S.Φ₂ (S.endChart x)) := by
  let f : Coord5 → ℝ := fun y =>
    c₁ ^ 2 * S.killingGram (S.endChart y) 1 1 +
    2 * c₁ * c₂ * S.killingGram (S.endChart y) 1 2 +
    c₂ ^ 2 * S.killingGram (S.endChart y) 2 2
  have hf_eq : ∀ y : Coord5,
      S.g.form (S.endChart y)
        (c₁ • S.Φ₁ (S.endChart y) + c₂ • S.Φ₂ (S.endChart y))
        (c₁ • S.Φ₁ (S.endChart y) + c₂ • S.Φ₂ (S.endChart y)) = f y := by
    intro y
    simp only [f, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      S.g.symmetric (S.endChart y) (S.Φ₂ (S.endChart y)) (S.Φ₁ (S.endChart y))]
    change c₁ * (c₁ * S.killingGram (S.endChart y) 1 1 + c₂ * S.killingGram (S.endChart y) 1 2) +
      c₂ * (c₁ * S.killingGram (S.endChart y) 1 2 + c₂ * S.killingGram (S.endChart y) 2 2) = _
    ring
  rw [hf_eq x]
  have hf_cont : ContinuousAt f x := by
    have h11 := (killingGram_comp_smooth S S.endChart_smooth 1 1).continuousOn.continuousAt
      ((isOpen_endDomain_local S.R_end).mem_nhds hx)
    have h12 := (killingGram_comp_smooth S S.endChart_smooth 1 2).continuousOn.continuousAt
      ((isOpen_endDomain_local S.R_end).mem_nhds hx)
    have h22 := (killingGram_comp_smooth S S.endChart_smooth 2 2).continuousOn.continuousAt
      ((isOpen_endDomain_local S.R_end).mem_nhds hx)
    exact ((continuousAt_const.mul h11).add (continuousAt_const.mul h12)).add
      (continuousAt_const.mul h22)
  let seq : ℕ → Coord5 := fun n k =>
    let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    let s1 : ℝ := if 0 ≤ x 1 then t else -t
    let s3 : ℝ := if 0 ≤ x 3 then t else -t
    match k with
    | 0 => x 0
    | 1 => x 1 + s1
    | 2 => x 2
    | 3 => x 3 + s3
    | 4 => x 4
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    fin_cases i
    · exact tendsto_const_nhds
    · by_cases h1 : 0 ≤ x 1
      · simpa [seq, h1] using tendsto_const_nhds.add ht0
      · simpa [seq, h1] using tendsto_const_nhds.add ht0.neg
    · exact tendsto_const_nhds
    · by_cases h3 : 0 ≤ x 3
      · simpa [seq, h3] using tendsto_const_nhds.add ht0
      · simpa [seq, h3] using tendsto_const_nhds.add ht0.neg
    · exact tendsto_const_nhds
  have hseq_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ f (seq n) := by
    filter_upwards [hseq_lim ((isOpen_endDomain_local S.R_end).mem_nhds hx)] with n hn
    have ht_pos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have h1_ne : seq n 1 ≠ 0 := by
      dsimp only [seq]
      split_ifs with h1 <;> linarith only [h1, ht_pos]
    have h3_ne : seq n 3 ≠ 0 := by
      dsimp only [seq]
      split_ifs with h3 <;> linarith only [h3, ht_pos]
    have hreg := endChart_mem_regularExterior_of_axes S hn (Or.inl h1_ne) (Or.inl h3_ne)
    rw [← hf_eq (seq n)]
    by_cases hc0 : (![c₁, c₂] : Fin 2 → ℝ) = 0
    · have hc1 : c₁ = 0 := congrFun hc0 0
      have hc2 : c₂ = 0 := congrFun hc0 1
      simp [hc1, hc2]
    · exact ((S.regular_orbit_gram _ hreg.1 hreg.2).1 ![c₁, c₂] hc0).le
  exact ge_of_tendsto (hf_cont.tendsto.comp hseq_lim) hseq_nn

private def radialUnitVec (z_star : Coord5) (R : ℝ) : Coord5 := fun k =>
  match k with
  | 0 => 0
  | 1 => z_star 1 / R
  | 2 => z_star 2 / R
  | 3 => z_star 3 / R
  | 4 => z_star 4 / R

private def tiltedKillingCoord (c₁ c₂ : ℝ) (y : Coord5) : Coord5 := fun k =>
  match k with
  | 0 => 1
  | 1 => -c₁ * y 2
  | 2 => c₁ * y 1
  | 3 => -c₂ * y 4
  | 4 => c₂ * y 3

private theorem radialUnitVec_norm_le {z_star : Coord5} {R : ℝ} (hR : 0 < R)
    (hzR : spatialRadius z_star = R) : ‖radialUnitVec z_star R‖ ≤ 1 := by
  have hz_sq : z_star 1 ^ 2 + z_star 2 ^ 2 + z_star 3 ^ 2 + z_star 4 ^ 2 = R ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hzR
    dsimp only [spatialRadius] at h
    rwa [Real.sq_sqrt (by positivity)] at h
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · simp [radialUnitVec]
  · change |z_star 1 / R| ≤ 1
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    have : |z_star 1| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 2), sq_nonneg (z_star 3), sq_nonneg (z_star 4)]
    nlinarith only [this, abs_nonneg (z_star 1), hR]
  · change |z_star 2 / R| ≤ 1
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    have : |z_star 2| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 1), sq_nonneg (z_star 3), sq_nonneg (z_star 4)]
    nlinarith only [this, abs_nonneg (z_star 2), hR]
  · change |z_star 3 / R| ≤ 1
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    have : |z_star 3| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 1), sq_nonneg (z_star 2), sq_nonneg (z_star 4)]
    nlinarith only [this, abs_nonneg (z_star 3), hR]
  · change |z_star 4 / R| ≤ 1
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    have : |z_star 4| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 1), sq_nonneg (z_star 2), sq_nonneg (z_star 3)]
    nlinarith only [this, abs_nonneg (z_star 4), hR]

private theorem radialUnitVec_shift_mem {z_star : Coord5} {R : ℝ} (hR : 0 < R)
    (hzR : spatialRadius z_star = R) {x : Coord5} (hx : x ∈ endDomain R)
    (hxd : dist x z_star < R / 8) {u : ℝ} (hu : 0 ≤ u) :
    x + u • radialUnitVec z_star R ∈ endDomain R := by
  let e_r := radialUnitVec z_star R
  have hz_sq : z_star 1 ^ 2 + z_star 2 ^ 2 + z_star 3 ^ 2 + z_star 4 ^ 2 = R ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hzR
    dsimp only [spatialRadius] at h
    rwa [Real.sq_sqrt (by positivity)] at h
  have her_norm_le : ‖e_r‖ ≤ 1 := radialUnitVec_norm_le hR hzR
  change R < spatialRadius (x + u • e_r)
  have hx_sq : R ^ 2 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
    have h1 : R < Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := hx
    have h2 := mul_lt_mul h1 h1.le hR (Real.sqrt_nonneg _)
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
  have hcoord_d : ∀ k : Fin 5, |x k - z_star k| < R / 8 := fun k => by
    have h1 := norm_le_pi_norm (x - z_star) k
    rw [Real.norm_eq_abs, Pi.sub_apply] at h1
    rw [dist_eq_norm] at hxd
    exact lt_of_le_of_lt h1 hxd
  have her_k : ∀ k : Fin 5, |e_r k| ≤ 1 := fun k => by
    have h1 := norm_le_pi_norm e_r k
    rw [Real.norm_eq_abs] at h1
    exact h1.trans her_norm_le
  have hdot_ge : R / 2 ≤ x 1 * e_r 1 + x 2 * e_r 2 + x 3 * e_r 3 + x 4 * e_r 4 := by
    have hzdot : z_star 1 * e_r 1 + z_star 2 * e_r 2 + z_star 3 * e_r 3 + z_star 4 * e_r 4 = R := by
      change z_star 1 * (z_star 1 / R) + z_star 2 * (z_star 2 / R) +
          z_star 3 * (z_star 3 / R) + z_star 4 * (z_star 4 / R) = R
      have : z_star 1 * (z_star 1 / R) + z_star 2 * (z_star 2 / R) +
          z_star 3 * (z_star 3 / R) + z_star 4 * (z_star 4 / R) =
          (z_star 1 ^ 2 + z_star 2 ^ 2 + z_star 3 ^ 2 + z_star 4 ^ 2) / R := by ring
      rw [this, hz_sq]; field_simp [hR.ne']
    have hdiff_k : ∀ k : Fin 5, |(x k - z_star k) * e_r k| ≤ R / 8 := fun k => by
      rw [abs_mul]
      exact (mul_le_mul (hcoord_d k).le (her_k k) (abs_nonneg _) (by positivity)).trans (by linarith)
    have h1 := (abs_le.mp (hdiff_k 1)).1
    have h2 := (abs_le.mp (hdiff_k 2)).1
    have h3 := (abs_le.mp (hdiff_k 3)).1
    have h4 := (abs_le.mp (hdiff_k 4)).1
    linarith only [hzdot, h1, h2, h3, h4]
  have hsum_sq : R ^ 2 <
      (x 1 + u * e_r 1) ^ 2 + (x 2 + u * e_r 2) ^ 2 +
      (x 3 + u * e_r 3) ^ 2 + (x 4 + u * e_r 4) ^ 2 := by
    have hexp : (x 1 + u * e_r 1) ^ 2 + (x 2 + u * e_r 2) ^ 2 +
        (x 3 + u * e_r 3) ^ 2 + (x 4 + u * e_r 4) ^ 2 =
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) +
        2 * u * (x 1 * e_r 1 + x 2 * e_r 2 + x 3 * e_r 3 + x 4 * e_r 4) +
        u ^ 2 * (e_r 1 ^ 2 + e_r 2 ^ 2 + e_r 3 ^ 2 + e_r 4 ^ 2) := by ring
    rw [hexp]
    have h2 : 0 ≤ 2 * u * (x 1 * e_r 1 + x 2 * e_r 2 + x 3 * e_r 3 + x 4 * e_r 4) := by
      nlinarith only [hu, hdot_ge, hR]
    have h3 : 0 ≤ u ^ 2 * (e_r 1 ^ 2 + e_r 2 ^ 2 + e_r 3 ^ 2 + e_r 4 ^ 2) := by positivity
    linarith only [hx_sq, h2, h3]
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg R) hsum_sq
  rw [Real.sqrt_sq hR.le] at hsqrt
  simpa [spatialRadius] using hsqrt

private theorem spatialRadius_radialUnitVec_shift {z_star : Coord5} {R : ℝ} (hR : 0 < R)
    (hzR : spatialRadius z_star = R) {u : ℝ} (hu : 0 ≤ u) :
    spatialRadius (z_star + u • radialUnitVec z_star R) = R + u := by
  have hz_sq : z_star 1 ^ 2 + z_star 2 ^ 2 + z_star 3 ^ 2 + z_star 4 ^ 2 = R ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hzR
    dsimp only [spatialRadius] at h
    rwa [Real.sq_sqrt (by positivity)] at h
  unfold spatialRadius
  have hsum : (z_star 1 + u * (z_star 1 / R)) ^ 2 + (z_star 2 + u * (z_star 2 / R)) ^ 2 +
      (z_star 3 + u * (z_star 3 / R)) ^ 2 + (z_star 4 + u * (z_star 4 / R)) ^ 2 = (R + u) ^ 2 := by
    have hid : (z_star 1 + u * (z_star 1 / R)) ^ 2 + (z_star 2 + u * (z_star 2 / R)) ^ 2 +
        (z_star 3 + u * (z_star 3 / R)) ^ 2 + (z_star 4 + u * (z_star 4 / R)) ^ 2 =
        (1 + u / R) ^ 2 * (z_star 1 ^ 2 + z_star 2 ^ 2 + z_star 3 ^ 2 + z_star 4 ^ 2) := by ring
    rw [hid, hz_sq]
    field_simp [hR.ne']
  change Real.sqrt ((z_star 1 + u * (z_star 1 / R)) ^ 2 + (z_star 2 + u * (z_star 2 / R)) ^ 2 +
      (z_star 3 + u * (z_star 3 / R)) ^ 2 + (z_star 4 + u * (z_star 4 / R)) ^ 2) = R + u
  rw [hsum, Real.sqrt_sq (by linarith only [hR, hu])]

private theorem spatialRadius_lip (a b : Coord5) :
    |spatialRadius a - spatialRadius b| ≤ 2 * ‖a - b‖ := by
  have hsq : (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 + (a 4 - b 4) ^ 2 ≤
      (2 * ‖a - b‖) ^ 2 := by
    have hk : ∀ k : Fin 5, (a k - b k) ^ 2 ≤ ‖a - b‖ ^ 2 := fun k => by
      have h1 : |a k - b k| ≤ ‖a - b‖ := by
        simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (a - b) k
      rw [← sq_abs (a k - b k)]
      nlinarith only [h1, abs_nonneg (a k - b k), norm_nonneg (a - b)]
    nlinarith only [hk 1, hk 2, hk 3, hk 4]
  have htri : ∀ x y : Coord5, spatialRadius x ≤ spatialRadius y +
      Real.sqrt ((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 + (x 4 - y 4) ^ 2) := by
    intro x y
    set dx := x 1 - y 1; set dy := x 2 - y 2; set dz := x 3 - y 3; set dw := x 4 - y 4
    have hcs : (y 1 * dx + y 2 * dy + y 3 * dz + y 4 * dw) ^ 2 ≤
        (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) := by
      nlinarith only [sq_nonneg (y 1 * dy - y 2 * dx), sq_nonneg (y 1 * dz - y 3 * dx),
        sq_nonneg (y 1 * dw - y 4 * dx), sq_nonneg (y 2 * dz - y 3 * dy),
        sq_nonneg (y 2 * dw - y 4 * dy), sq_nonneg (y 3 * dw - y 4 * dz)]
    have hprod : y 1 * dx + y 2 * dy + y 3 * dz + y 4 * dw ≤
        spatialRadius y * Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) := by
      have hrhs_nn : 0 ≤ spatialRadius y * Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) := by
        unfold spatialRadius; positivity
      have hsq_rhs : (spatialRadius y * Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2)) ^ 2 =
          (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) * (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) := by
        unfold spatialRadius; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith only [hcs, hrhs_nn, hsq_rhs]
    have hsq_le : (spatialRadius x) ^ 2 ≤
        (spatialRadius y + Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2)) ^ 2 := by
      unfold spatialRadius
      rw [Real.sq_sqrt (by positivity)]
      have hexp : (Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) +
          Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2)) ^ 2 =
          (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) + (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) +
          2 * (Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) *
            Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2)) := by
        have hs1 := Real.sq_sqrt (by positivity : 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2)
        have hs2 := Real.sq_sqrt (by positivity : 0 ≤ dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2)
        nlinarith only [hs1, hs2]
      rw [hexp]
      have hx_eq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 =
          (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) + (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) +
          2 * (y 1 * dx + y 2 * dy + y 3 * dz + y 4 * dw) := by
        simp only [dx, dy, dz, dw]; ring
      rw [hx_eq]
      unfold spatialRadius at hprod
      linarith only [hprod]
    have hnn1 : 0 ≤ spatialRadius x := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ spatialRadius y + Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) := by
      unfold spatialRadius; positivity
    nlinarith only [hsq_le, hnn1, hnn2]
  have hsqrt_le : Real.sqrt ((a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 + (a 4 - b 4) ^ 2) ≤
      2 * ‖a - b‖ := by
    calc Real.sqrt ((a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 + (a 4 - b 4) ^ 2)
        ≤ Real.sqrt ((2 * ‖a - b‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * ‖a - b‖ := Real.sqrt_sq (by positivity)
  have hsqrt_sym : Real.sqrt ((b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 + (b 3 - a 3) ^ 2 + (b 4 - a 4) ^ 2) =
      Real.sqrt ((a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 + (a 4 - b 4) ^ 2) := by
    congr 1; ring
  rw [abs_le]
  exact ⟨by linarith only [htri b a, hsqrt_sym, hsqrt_le], by linarith only [htri a b, hsqrt_le]⟩

private theorem endChart_ball_metric_lip (S : SmoothVacuumBlackHoleExterior) {M₁ : ℝ}
    (hM₁ : 1 ≤ M₁)
    (hC1 : ∀ x ∈ endDomain S.R_end, ∀ i j : Fin 5,
      ‖fderiv ℝ (fun y => endChartMetric S y i j) x‖ ≤ M₁)
    {z_star : Coord5} (hzR : spatialRadius z_star = S.R_end)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ S.R_end / 16)
    {x₁ x₂ : Coord5} (hx₁ : x₁ ∈ endDomain S.R_end) (hx₂ : x₂ ∈ endDomain S.R_end)
    (hd₁ : dist x₁ z_star < r / 8) (hd₂ : dist x₂ z_star < r / 8) (i j : Fin 5) :
    |endChartMetric S x₁ i j - endChartMetric S x₂ i j| ≤ 3 * M₁ * r := by
  have hR_pos : 0 < S.R_end := S.R_end_pos
  let e_r := radialUnitVec z_star S.R_end
  have her_norm_le : ‖e_r‖ ≤ 1 := radialUnitVec_norm_le hR_pos hzR
  have hseg_lip : ∀ (a b : Coord5),
      (∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ∈ endDomain S.R_end) →
      |endChartMetric S b i j - endChartMetric S a i j| ≤ M₁ * ‖b - a‖ := by
    intro a b hseg
    let φ : ℝ → ℝ := fun t => endChartMetric S (a + t • (b - a)) i j
    have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (fderiv ℝ (fun y => endChartMetric S y i j) (a + t • (b - a)) (b - a)) t := by
      intro t ht
      have hdiff : DifferentiableAt ℝ (fun y => endChartMetric S y i j) (a + t • (b - a)) :=
        ((endChartMetric_smooth S i j).contDiffAt
          ((isOpen_endDomain_local S.R_end).mem_nhds (hseg t ht))).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => a + s • (b - a)) (b - a) t := by
        simpa using ((hasDerivAt_id' t).smul_const (b - a)).const_add a
      exact hdiff.hasFDerivAt.comp_hasDerivAt t hline
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun t => fderiv ℝ (fun y => endChartMetric S y i j) (a + t • (b - a)) (b - a))
      zero_lt_one
      (fun t ht => (hφ_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => hφ_d t ⟨ht.1.le, ht.2.le⟩)
    have hdiff_eq : endChartMetric S b i j - endChartMetric S a i j =
        fderiv ℝ (fun y => endChartMetric S y i j) (a + ξ • (b - a)) (b - a) := by
      simp only [φ, one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one] at hslope
      exact hslope.symm
    rw [hdiff_eq]
    have hbd_ξ := hC1 _ (hseg ξ ⟨hξ.1.le, hξ.2.le⟩) i j
    calc |fderiv ℝ (fun y => endChartMetric S y i j) (a + ξ • (b - a)) (b - a)|
        ≤ ‖fderiv ℝ (fun y => endChartMetric S y i j) (a + ξ • (b - a))‖ * ‖b - a‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * ‖b - a‖ := mul_le_mul_of_nonneg_right hbd_ξ (norm_nonneg _)
  have h1 : |endChartMetric S (x₁ + r • e_r) i j - endChartMetric S x₁ i j| ≤ M₁ * r := by
    have h := hseg_lip x₁ (x₁ + r • e_r) fun t ht => by
      have heq : x₁ + t • (x₁ + r • e_r - x₁) = x₁ + (t * r) • e_r := by
        rw [add_sub_cancel_left, smul_smul]
      rw [heq]
      exact radialUnitVec_shift_mem hR_pos hzR hx₁ (by linarith only [hd₁, hrR, hR_pos]) (mul_nonneg ht.1 hr.le)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hr, her_norm_le]) (by linarith only [hM₁]))
  have h3 : |endChartMetric S (x₂ + r • e_r) i j - endChartMetric S x₂ i j| ≤ M₁ * r := by
    have h := hseg_lip x₂ (x₂ + r • e_r) fun t ht => by
      have heq : x₂ + t • (x₂ + r • e_r - x₂) = x₂ + (t * r) • e_r := by
        rw [add_sub_cancel_left, smul_smul]
      rw [heq]
      exact radialUnitVec_shift_mem hR_pos hzR hx₂ (by linarith only [hd₂, hrR, hR_pos]) (mul_nonneg ht.1 hr.le)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hr, her_norm_le]) (by linarith only [hM₁]))
  have h2 : |endChartMetric S (x₂ + r • e_r) i j - endChartMetric S (x₁ + r • e_r) i j| ≤ M₁ * r := by
    have h := hseg_lip (x₁ + r • e_r) (x₂ + r • e_r) fun t ht => by
      let pt := (x₁ + r • e_r) + t • ((x₂ + r • e_r) - (x₁ + r • e_r))
      change S.R_end < spatialRadius pt
      have hdiff_pt : pt - (z_star + r • e_r) =
          (1 - t) • (x₁ - z_star) + t • (x₂ - z_star) := by
        ext k; simp [pt]; ring
      have hnorm_pt : ‖pt - (z_star + r • e_r)‖ < r / 8 := by
        rw [hdiff_pt]
        calc ‖(1 - t) • (x₁ - z_star) + t • (x₂ - z_star)‖
            ≤ ‖(1 - t) • (x₁ - z_star)‖ + ‖t • (x₂ - z_star)‖ := norm_add_le _ _
          _ = (1 - t) * dist x₁ z_star + t * dist x₂ z_star := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                Real.norm_of_nonneg ht.1, dist_eq_norm, dist_eq_norm]
          _ < (1 - t) * (r / 8) + t * (r / 8) := by
              rcases eq_or_lt_of_le ht.1 with rfl | ht0
              · simp [hd₁]
              · rcases eq_or_lt_of_le ht.2 with rfl | ht1
                · simp [hd₂]
                · exact add_lt_add (mul_lt_mul_of_pos_left hd₁ (sub_pos.mpr ht1))
                    (mul_lt_mul_of_pos_left hd₂ ht0)
          _ = r / 8 := by ring
      have hlip := (abs_le.mp (spatialRadius_lip pt (z_star + r • e_r))).1
      rw [spatialRadius_radialUnitVec_shift hR_pos hzR hr.le] at hlip
      linarith only [hlip, hnorm_pt, hr]
    have hsub_eq : (x₂ + r • e_r) - (x₁ + r • e_r) = x₂ - x₁ := by abel
    rw [hsub_eq] at h
    have hdx : ‖x₂ - x₁‖ ≤ r := by
      have htr : ‖x₂ - x₁‖ ≤ ‖x₂ - z_star‖ + ‖z_star - x₁‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₂ - z_star) (z_star - x₁)
      rw [norm_sub_rev z_star x₁, ← dist_eq_norm x₂ z_star, ← dist_eq_norm x₁ z_star] at htr
      linarith only [htr, hd₁, hd₂, hr]
    exact h.trans (mul_le_mul_of_nonneg_left hdx (by linarith only [hM₁]))
  have htri : |endChartMetric S x₁ i j - endChartMetric S x₂ i j| ≤
      |endChartMetric S (x₁ + r • e_r) i j - endChartMetric S x₁ i j| +
      |endChartMetric S (x₂ + r • e_r) i j - endChartMetric S (x₁ + r • e_r) i j| +
      |endChartMetric S (x₂ + r • e_r) i j - endChartMetric S x₂ i j| := by
    have h12 := abs_sub (endChartMetric S x₁ i j - endChartMetric S (x₁ + r • e_r) i j)
      (endChartMetric S x₂ i j - endChartMetric S (x₁ + r • e_r) i j)
    have h23 := abs_sub (endChartMetric S x₂ i j - endChartMetric S (x₂ + r • e_r) i j)
      (endChartMetric S (x₁ + r • e_r) i j - endChartMetric S (x₂ + r • e_r) i j)
    rw [abs_sub_comm (endChartMetric S x₁ i j) _] at h12
    rw [abs_sub_comm (endChartMetric S x₂ i j) _, abs_sub_comm (endChartMetric S (x₁ + r • e_r) i j) _] at h23
    have ha1 : (endChartMetric S x₁ i j - endChartMetric S (x₁ + r • e_r) i j) -
        (endChartMetric S x₂ i j - endChartMetric S (x₁ + r • e_r) i j) =
        endChartMetric S x₁ i j - endChartMetric S x₂ i j := by ring
    have ha2 : (endChartMetric S x₂ i j - endChartMetric S (x₂ + r • e_r) i j) -
        (endChartMetric S (x₁ + r • e_r) i j - endChartMetric S (x₂ + r • e_r) i j) =
        endChartMetric S x₂ i j - endChartMetric S (x₁ + r • e_r) i j := by ring
    rw [ha1] at h12; rw [ha2] at h23
    linarith only [h12, h23]
  linarith only [htri, h1, h2, h3]

private theorem endChart_tilted_timelike (S : SmoothVacuumBlackHoleExterior)
    {ε : ℝ} (hε : 0 < ε) {z_star : Coord5}
    (hz0 : z_star 0 = 0) (hzR : spatialRadius z_star = S.R_end)
    (hacc : ∀ r > 0, ∃ x₀ ∈ endDomain S.R_end,
      dist x₀ z_star < r ∧ ε ≤ yM S (S.endChart x₀)) :
    ∃ (c₁ c₂ r δ : ℝ), 0 < r ∧ r ≤ S.R_end / 16 ∧ 0 < δ ∧
      ∀ (σ : ℝ), |σ| = 1 → ∀ y ∈ endDomain S.R_end, dist y z_star < r / 8 →
        let w := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y
          (tiltedKillingCoord c₁ c₂ y + (σ * δ) • radialUnitVec z_star S.R_end)
        S.g.form (S.endChart y) w w < 0 ∧
        S.g.form (S.endChart y) (S.timeOrient.field (S.endChart y)) w < 0 := by
  have hR_pos : 0 < S.R_end := S.R_end_pos
  obtain ⟨M₀, M₁, hM₀, hM₁, hC1⟩ := endChart_uniform_C1_bounds S
  let e_r := radialUnitVec z_star S.R_end
  have her_norm_le : ‖e_r‖ ≤ 1 := radialUnitVec_norm_le hR_pos hzR
  have hz_sq : z_star 1 ^ 2 + z_star 2 ^ 2 + z_star 3 ^ 2 + z_star 4 ^ 2 = S.R_end ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hzR
    dsimp only [spatialRadius] at h
    rwa [Real.sq_sqrt (by positivity)] at h
  let K_v : ℝ := 1 + 2 * S.R_end
  have hKv_ge1 : 1 ≤ K_v := by dsimp only [K_v]; linarith only [hR_pos]
  let B : ℝ := 25 * K_v ^ 2 * M₀
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]; nlinarith only [hKv_ge1, hM₀]
  let C_diff : ℝ := 25 * (3 * K_v ^ 2 * M₁ + 2 * K_v * M₀)
  have hCdiff_pos : 0 < C_diff := by
    dsimp only [C_diff]; positivity
  let d₀ : ℝ := ε ^ 2 / 4
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; positivity
  let r : ℝ := min (S.R_end / 16) (3 * d₀ / (32 * B ^ 2 * C_diff))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_R : r ≤ S.R_end / 16 := min_le_left _ _
  have hr_le_diff : C_diff * r ≤ 3 * d₀ / (32 * B ^ 2) := by
    have h1 : r ≤ 3 * d₀ / (32 * B ^ 2 * C_diff) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hCdiff_pos.le
    calc C_diff * r ≤ C_diff * (3 * d₀ / (32 * B ^ 2 * C_diff)) := h2
      _ = 3 * d₀ / (32 * B ^ 2) := by field_simp [hCdiff_pos.ne']
  obtain ⟨x₀, hx₀_dom, hx₀_dist, hx₀_yM⟩ := hacc (r / 8) (by positivity)
  have hcoord_le : ∀ x : Coord5, dist x z_star < r / 8 → ∀ k : Fin 5, |x k| ≤ K_v := by
    intro x hxd k
    have hk_d : |x k - z_star k| < r / 8 := by
      have h1 := norm_le_pi_norm (x - z_star) k
      rw [Real.norm_eq_abs, Pi.sub_apply] at h1
      rw [dist_eq_norm] at hxd
      exact lt_of_le_of_lt h1 hxd
    have hz_k : |z_star k| ≤ S.R_end := by
      fin_cases k
      · simp [hz0, hR_pos.le]
      · change |z_star 1| ≤ S.R_end
        have : |z_star 1| ^ 2 ≤ S.R_end ^ 2 := by rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 2), sq_nonneg (z_star 3), sq_nonneg (z_star 4)]
        nlinarith only [this, abs_nonneg (z_star 1), hR_pos]
      · change |z_star 2| ≤ S.R_end
        have : |z_star 2| ^ 2 ≤ S.R_end ^ 2 := by rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 1), sq_nonneg (z_star 3), sq_nonneg (z_star 4)]
        nlinarith only [this, abs_nonneg (z_star 2), hR_pos]
      · change |z_star 3| ≤ S.R_end
        have : |z_star 3| ^ 2 ≤ S.R_end ^ 2 := by rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 1), sq_nonneg (z_star 2), sq_nonneg (z_star 4)]
        nlinarith only [this, abs_nonneg (z_star 3), hR_pos]
      · change |z_star 4| ≤ S.R_end
        have : |z_star 4| ^ 2 ≤ S.R_end ^ 2 := by rw [sq_abs]; nlinarith only [hz_sq, sq_nonneg (z_star 1), sq_nonneg (z_star 2), sq_nonneg (z_star 3)]
        nlinarith only [this, abs_nonneg (z_star 4), hR_pos]
    have htri : |x k| ≤ |x k - z_star k| + |z_star k| := by
      simpa [sub_add_cancel] using abs_add_le (x k - z_star k) (z_star k)
    dsimp only [K_v]
    linarith only [htri, hk_d, hz_k, hr_le_R, hR_pos]
  have hG₀_bd : ∀ i j : Fin 3, |S.killingGram (S.endChart x₀) i j| ≤ B := by
    obtain ⟨hT, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S S.endChart_smooth
      S.endChart_station S.endChart_axial hx₀_dom
    let kv : Fin 3 → Coord5 := ![Pi.single 0 1, ![0, -x₀ 2, x₀ 1, 0, 0], ![0, 0, 0, -x₀ 4, x₀ 3]]
    have hkv_eq : ∀ i : Fin 3, killingVec S i (S.endChart x₀) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x₀ (kv i) := by
      intro i; fin_cases i <;> simp [killingVec, kv, hT, hΦ₁, hΦ₂]
    have hkv_bd : ∀ i : Fin 3, ∀ m : Fin 5, |kv i m| ≤ K_v := by
      intro i m
      fin_cases i <;> fin_cases m <;>
        simp [kv, abs_neg, hKv_ge1, hcoord_le x₀ hx₀_dist] <;>
        linarith only [hKv_ge1]
    intro i j
    rw [killingGram_apply, hkv_eq i, hkv_eq j, endChartMetric_quad]
    calc |∑ a : Fin 5, ∑ b : Fin 5, kv i a * kv j b * endChartMetric S x₀ a b|
        ≤ ∑ a : Fin 5, |∑ b : Fin 5, kv i a * kv j b * endChartMetric S x₀ a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 5, ∑ b : Fin 5, |kv i a * kv j b * endChartMetric S x₀ a b| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, K_v ^ 2 * M₀ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |kv i a| * |kv j b| ≤ K_v * K_v :=
            mul_le_mul (hkv_bd i a) (hkv_bd j b) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 (hC1 x₀ hx₀_dom a b).1 (abs_nonneg _) (by positivity)
          simpa [sq] using h2
      _ = B := by simp [B]; ring
  have hG₀_00 : S.killingGram (S.endChart x₀) 0 0 ≤ 0 :=
    (S.end_T_futureTimelike (S.endChart x₀) ⟨x₀, hx₀_dom, rfl⟩).1.le
  have hG₀_psd : ∀ u v : ℝ, 0 ≤ u ^ 2 * S.killingGram (S.endChart x₀) 1 1 +
      2 * u * v * S.killingGram (S.endChart x₀) 1 2 + v ^ 2 * S.killingGram (S.endChart x₀) 2 2 := by
    intro u v
    have hnn := endChart_angular_quad_nonneg S u v hx₀_dom
    have heq : S.g.form (S.endChart x₀)
        (u • S.Φ₁ (S.endChart x₀) + v • S.Φ₂ (S.endChart x₀))
        (u • S.Φ₁ (S.endChart x₀) + v • S.Φ₂ (S.endChart x₀)) =
        u ^ 2 * S.killingGram (S.endChart x₀) 1 1 +
        2 * u * v * S.killingGram (S.endChart x₀) 1 2 +
        v ^ 2 * S.killingGram (S.endChart x₀) 2 2 := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        S.g.symmetric (S.endChart x₀) (S.Φ₂ (S.endChart x₀)) (S.Φ₁ (S.endChart x₀))]
      change u * (u * S.killingGram (S.endChart x₀) 1 1 + v * S.killingGram (S.endChart x₀) 1 2) +
        v * (u * S.killingGram (S.endChart x₀) 1 2 + v * S.killingGram (S.endChart x₀) 2 2) = _
      ring
    rwa [← heq]
  have hG₀_det : (S.killingGram (S.endChart x₀)).det ≤ -d₀ := by
    have hreg : S.endChart x₀ ∈ regularExterior S :=
      (yM_pos_iff_regular S (endRegion_subset_exterior S ⟨x₀, hx₀_dom, rfl⟩)).mp (lt_of_lt_of_le hε hx₀_yM)
    have hneg : (S.killingGram (S.endChart x₀)).det < 0 := killingGram_det_neg_of_regular S hreg
    have hsq : ε ^ 2 ≤ (yM S (S.endChart x₀)) ^ 2 := by nlinarith only [hε, hx₀_yM]
    unfold yM at hsq
    rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hneg).le] at hsq
    dsimp only [d₀]
    linarith only [hsq]
  obtain ⟨hc1_bd, hc2_bd, hV₀_x₀⟩ := symmetric_gram_timelike_combination hB_ge1 hd₀_pos
    (killingGram_symm S (S.endChart x₀)) hG₀_bd hG₀_00 hG₀_psd hG₀_det
  set c₁ : ℝ := -S.killingGram (S.endChart x₀) 0 1 / (4 * B)
  set c₂ : ℝ := -S.killingGram (S.endChart x₀) 0 2 / (4 * B)
  let v_coord := tiltedKillingCoord c₁ c₂
  have hV₀_push : ∀ y ∈ endDomain S.R_end,
      S.T (S.endChart y) + c₁ • S.Φ₁ (S.endChart y) + c₂ • S.Φ₂ (S.endChart y) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y) := by
    intro y hy
    obtain ⟨hT, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S S.endChart_smooth
      S.endChart_station S.endChart_axial hy
    rw [hT, hΦ₁, hΦ₂, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    have h0 : (Pi.single 0 (1 : ℝ) : Coord5) = ![1, 0, 0, 0, 0] := by
      ext k; fin_cases k <;> simp
    change (Pi.single 0 (1 : ℝ) : Coord5) + c₁ • (![0, -y 2, y 1, 0, 0] : Coord5) +
      c₂ • (![0, 0, 0, -y 4, y 3] : Coord5) = v_coord y
    rw [h0]
    funext k; fin_cases k <;> simp [v_coord, tiltedKillingCoord]
  have hv_bd : ∀ w : Coord5, dist w z_star < r / 8 → ∀ k : Fin 5, |v_coord w k| ≤ K_v := by
    intro w hwd k
    fin_cases k
    · change |(1 : ℝ)| ≤ K_v; simp [hKv_ge1]
    · change |-c₁ * w 2| ≤ K_v; rw [abs_mul, abs_neg]
      linarith only [mul_le_mul hc1_bd (hcoord_le w hwd 2) (abs_nonneg _) (by norm_num), hKv_ge1]
    · change |c₁ * w 1| ≤ K_v; rw [abs_mul]
      linarith only [mul_le_mul hc1_bd (hcoord_le w hwd 1) (abs_nonneg _) (by norm_num), hKv_ge1]
    · change |-c₂ * w 4| ≤ K_v; rw [abs_mul, abs_neg]
      linarith only [mul_le_mul hc2_bd (hcoord_le w hwd 4) (abs_nonneg _) (by norm_num), hKv_ge1]
    · change |c₂ * w 3| ≤ K_v; rw [abs_mul]
      linarith only [mul_le_mul hc2_bd (hcoord_le w hwd 3) (abs_nonneg _) (by norm_num), hKv_ge1]
  let μ : ℝ := 3 * d₀ / (32 * B ^ 2)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hV₀_neg : ∀ y ∈ endDomain S.R_end, dist y z_star < r / 8 →
      S.g.form (S.endChart y)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y)) ≤ -μ := by
    intro y hy hyd
    have hv_diff : ∀ k : Fin 5, |v_coord y k - v_coord x₀ k| ≤ r := by
      have hdyx : ∀ m : Fin 5, |y m - x₀ m| ≤ r / 4 := fun m => by
        have h1 : |y m - z_star m| < r / 8 := by
          have := norm_le_pi_norm (y - z_star) m; rw [Real.norm_eq_abs, Pi.sub_apply] at this
          rw [dist_eq_norm] at hyd; exact lt_of_le_of_lt this hyd
        have h2 : |x₀ m - z_star m| < r / 8 := by
          have := norm_le_pi_norm (x₀ - z_star) m; rw [Real.norm_eq_abs, Pi.sub_apply] at this
          rw [dist_eq_norm] at hx₀_dist; exact lt_of_le_of_lt this hx₀_dist
        have htri : |y m - x₀ m| ≤ |y m - z_star m| + |x₀ m - z_star m| := by
          have := abs_sub (y m - z_star m) (x₀ m - z_star m)
          simpa [sub_sub_sub_cancel_right] using this
        linarith only [htri, h1, h2]
      intro k
      fin_cases k
      · change |(1 : ℝ) - 1| ≤ r; simp [hr_pos.le]
      · change |-c₁ * y 2 - -c₁ * x₀ 2| ≤ r
        have heq : -c₁ * y 2 - -c₁ * x₀ 2 = -c₁ * (y 2 - x₀ 2) := by ring
        rw [heq, abs_mul, abs_neg]
        linarith only [mul_le_mul hc1_bd (hdyx 2) (abs_nonneg _) (by norm_num), hr_pos]
      · change |c₁ * y 1 - c₁ * x₀ 1| ≤ r
        have heq : c₁ * y 1 - c₁ * x₀ 1 = c₁ * (y 1 - x₀ 1) := by ring
        rw [heq, abs_mul]
        linarith only [mul_le_mul hc1_bd (hdyx 1) (abs_nonneg _) (by norm_num), hr_pos]
      · change |-c₂ * y 4 - -c₂ * x₀ 4| ≤ r
        have heq : -c₂ * y 4 - -c₂ * x₀ 4 = -c₂ * (y 4 - x₀ 4) := by ring
        rw [heq, abs_mul, abs_neg]
        linarith only [mul_le_mul hc2_bd (hdyx 4) (abs_nonneg _) (by norm_num), hr_pos]
      · change |c₂ * y 3 - c₂ * x₀ 3| ≤ r
        have heq : c₂ * y 3 - c₂ * x₀ 3 = c₂ * (y 3 - x₀ 3) := by ring
        rw [heq, abs_mul]
        linarith only [mul_le_mul hc2_bd (hdyx 3) (abs_nonneg _) (by norm_num), hr_pos]
    have hx₀_quad : S.g.form (S.endChart x₀)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x₀ (v_coord x₀))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x₀ (v_coord x₀)) =
        (![1, c₁, c₂] : Fin 3 → ℝ) ⬝ᵥ (S.killingGram (S.endChart x₀) *ᵥ ![1, c₁, c₂]) := by
      rw [← hV₀_push x₀ hx₀_dom]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_smul,
        _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, killingGram_apply, killingVec]
      ring
    have hdiff_bd :
        |S.g.form (S.endChart y)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y)) -
         S.g.form (S.endChart x₀)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x₀ (v_coord x₀))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x₀ (v_coord x₀))| ≤ C_diff * r := by
      rw [endChartMetric_quad, endChartMetric_quad, ← Finset.sum_sub_distrib]
      calc |∑ a : Fin 5, ((∑ b : Fin 5, v_coord y a * v_coord y b * endChartMetric S y a b) -
              (∑ b : Fin 5, v_coord x₀ a * v_coord x₀ b * endChartMetric S x₀ a b))|
          ≤ ∑ a : Fin 5, |(∑ b : Fin 5, v_coord y a * v_coord y b * endChartMetric S y a b) -
              (∑ b : Fin 5, v_coord x₀ a * v_coord x₀ b * endChartMetric S x₀ a b)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin 5, ∑ b : Fin 5,
              |v_coord y a * v_coord y b * endChartMetric S y a b -
               v_coord x₀ a * v_coord x₀ b * endChartMetric S x₀ a b| := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, (3 * K_v ^ 2 * M₁ + 2 * K_v * M₀) * r := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hsp : v_coord y a * v_coord y b * endChartMetric S y a b -
                v_coord x₀ a * v_coord x₀ b * endChartMetric S x₀ a b =
                v_coord y a * v_coord y b * (endChartMetric S y a b - endChartMetric S x₀ a b) +
                (v_coord y a - v_coord x₀ a) * v_coord y b * endChartMetric S x₀ a b +
                v_coord x₀ a * (v_coord y b - v_coord x₀ b) * endChartMetric S x₀ a b := by ring
            rw [hsp]
            have ht1 : |v_coord y a * v_coord y b * (endChartMetric S y a b - endChartMetric S x₀ a b)| ≤
                K_v ^ 2 * (3 * M₁ * r) := by
              rw [abs_mul, abs_mul]
              have h1 : |v_coord y a| * |v_coord y b| ≤ K_v ^ 2 := by
                rw [sq]; exact mul_le_mul (hv_bd y hyd a) (hv_bd y hyd b) (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 (endChart_ball_metric_lip S hM₁ (fun w hw a' b' => (hC1 w hw a' b').2)
                hzR hr_pos hr_le_R hy hx₀_dom hyd hx₀_dist a b) (abs_nonneg _) (by positivity)
            have ht2 : |(v_coord y a - v_coord x₀ a) * v_coord y b * endChartMetric S x₀ a b| ≤
                r * K_v * M₀ := by
              rw [abs_mul, abs_mul]
              have h1 : |v_coord y a - v_coord x₀ a| * |v_coord y b| ≤ r * K_v :=
                mul_le_mul (hv_diff a) (hv_bd y hyd b) (abs_nonneg _) hr_pos.le
              exact mul_le_mul h1 (hC1 x₀ hx₀_dom a b).1 (abs_nonneg _) (by positivity)
            have ht3 : |v_coord x₀ a * (v_coord y b - v_coord x₀ b) * endChartMetric S x₀ a b| ≤
                K_v * r * M₀ := by
              rw [abs_mul, abs_mul]
              have h1 : |v_coord x₀ a| * |v_coord y b - v_coord x₀ b| ≤ K_v * r :=
                mul_le_mul (hv_bd x₀ hx₀_dist a) (hv_diff b) (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 (hC1 x₀ hx₀_dom a b).1 (abs_nonneg _) (by positivity)
            have htri := abs_add_le
              (v_coord y a * v_coord y b * (endChartMetric S y a b - endChartMetric S x₀ a b) +
                (v_coord y a - v_coord x₀ a) * v_coord y b * endChartMetric S x₀ a b)
              (v_coord x₀ a * (v_coord y b - v_coord x₀ b) * endChartMetric S x₀ a b)
            have htri2 := abs_add_le
              (v_coord y a * v_coord y b * (endChartMetric S y a b - endChartMetric S x₀ a b))
              ((v_coord y a - v_coord x₀ a) * v_coord y b * endChartMetric S x₀ a b)
            linarith only [htri, htri2, ht1, ht2, ht3]
        _ = C_diff * r := by simp [C_diff]; ring
    have hupper := (abs_le.mp hdiff_bd).2
    rw [hx₀_quad] at hupper
    have h2μ : -(3 * d₀) / (16 * B ^ 2) = -2 * μ := by dsimp only [μ]; field_simp; ring
    linarith only [hupper, hV₀_x₀, h2μ, hr_le_diff]
  let K_tilt : ℝ := 25 * K_v * M₀
  have hKtilt_pos : 0 < K_tilt := by dsimp only [K_tilt]; positivity
  let δ : ℝ := min 1 (μ / (4 * K_tilt))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_bd : δ * K_tilt ≤ μ / 4 := by
    have h1 : δ ≤ μ / (4 * K_tilt) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hKtilt_pos.le
    calc δ * K_tilt ≤ μ / (4 * K_tilt) * K_tilt := h2
      _ = μ / 4 := by field_simp [hKtilt_pos.ne']
  refine ⟨c₁, c₂, r, δ, hr_pos, hr_le_R, hδ_pos, fun σ hσ y hy hyd => ?_⟩
  dsimp only
  let V₀ := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y)
  let E_r := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y e_r
  have hV₀_t : S.g.form (S.endChart y) V₀ V₀ ≤ -μ := hV₀_neg y hy hyd
  have her_k : ∀ k : Fin 5, |e_r k| ≤ 1 := fun k => by
    have h1 := norm_le_pi_norm e_r k; rw [Real.norm_eq_abs] at h1; exact h1.trans her_norm_le
  have hVE_bd : |S.g.form (S.endChart y) V₀ E_r| ≤ K_tilt := by
    rw [endChartMetric_quad]
    calc |∑ a : Fin 5, ∑ b : Fin 5, v_coord y a * e_r b * endChartMetric S y a b|
        ≤ ∑ a : Fin 5, ∑ b : Fin 5, |v_coord y a * e_r b * endChartMetric S y a b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, K_v * M₀ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |v_coord y a| * |e_r b| ≤ K_v * 1 :=
            mul_le_mul (hv_bd y hyd a) (her_k b) (abs_nonneg _) (by positivity)
          simpa using mul_le_mul h1 (hC1 y hy a b).1 (abs_nonneg _) (by positivity)
      _ = K_tilt := by simp [K_tilt]; ring
  have hEE_bd : |S.g.form (S.endChart y) E_r E_r| ≤ K_tilt := by
    rw [endChartMetric_quad]
    calc |∑ a : Fin 5, ∑ b : Fin 5, e_r a * e_r b * endChartMetric S y a b|
        ≤ ∑ a : Fin 5, ∑ b : Fin 5, |e_r a * e_r b * endChartMetric S y a b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, K_v * M₀ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |e_r a| * |e_r b| ≤ 1 * 1 :=
            mul_le_mul (her_k a) (her_k b) (abs_nonneg _) zero_le_one
          have h2 := mul_le_mul h1 (hC1 y hy a b).1 (abs_nonneg _) (by norm_num)
          nlinarith only [h2, hKv_ge1, hM₀]
      _ = K_tilt := by simp [K_tilt]; ring
  have hw_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y + (σ * δ) • e_r) =
      V₀ + (σ * δ) • E_r := by rw [map_add, map_smul]
  rw [hw_eq]
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hww : S.g.form (S.endChart y) (V₀ + (σ * δ) • E_r) (V₀ + (σ * δ) • E_r) < 0 := by
    have hexp : S.g.form (S.endChart y) (V₀ + (σ * δ) • E_r) (V₀ + (σ * δ) • E_r) =
        S.g.form (S.endChart y) V₀ V₀ +
        2 * (σ * δ) * S.g.form (S.endChart y) V₀ E_r +
        (σ * δ) ^ 2 * S.g.form (S.endChart y) E_r E_r := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        S.g.symmetric (S.endChart y) E_r V₀]; ring
    rw [hexp]
    have h1 : |2 * (σ * δ) * S.g.form (S.endChart y) V₀ E_r| ≤ μ / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hσ, one_mul, abs_of_pos hδ_pos]
      have := mul_le_mul_of_nonneg_left hVE_bd (by positivity : 0 ≤ 2 * δ)
      linarith only [this, hδ_bd]
    have h2 : |(σ * δ) ^ 2 * S.g.form (S.endChart y) E_r E_r| ≤ μ / 4 := by
      rw [mul_pow, hσ2, one_mul, abs_mul, abs_of_pos (sq_pos_of_pos hδ_pos)]
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_le1]
      have h3 := mul_le_mul hδ2 hEE_bd (abs_nonneg _) hδ_pos.le
      linarith only [h3, hδ_bd]
    linarith only [hV₀_t, (abs_le.mp h1).2, (abs_le.mp h2).2, hμ_pos]
  have hVw : S.g.form (S.endChart y) V₀ (V₀ + (σ * δ) • E_r) < 0 := by
    rw [map_add, map_smul, smul_eq_mul]
    have h1 : |(σ * δ) * S.g.form (S.endChart y) V₀ E_r| ≤ μ / 4 := by
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hδ_pos]
      exact (mul_le_mul_of_nonneg_left hVE_bd hδ_pos.le).trans hδ_bd
    linarith only [hV₀_t, (abs_le.mp h1).2, hμ_pos]
  have hT_fut := S.end_T_futureTimelike (S.endChart y) ⟨y, hy, rfl⟩
  have hVT_neg : S.g.form (S.endChart y) (S.T (S.endChart y)) V₀ < 0 := by
    have hdiff_eq : V₀ - S.T (S.endChart y) =
        c₁ • S.Φ₁ (S.endChart y) + c₂ • S.Φ₂ (S.endChart y) := by
      have h := hV₀_push y hy
      change S.T (S.endChart y) + c₁ • S.Φ₁ (S.endChart y) + c₂ • S.Φ₂ (S.endChart y) = V₀ at h
      rw [← h]; abel
    have hnn := endChart_angular_quad_nonneg S c₁ c₂ hy
    rw [← hdiff_eq] at hnn
    have hexp : S.g.form (S.endChart y) (V₀ - S.T (S.endChart y)) (V₀ - S.T (S.endChart y)) =
        S.g.form (S.endChart y) V₀ V₀ + S.g.form (S.endChart y) (S.T (S.endChart y)) (S.T (S.endChart y)) -
        2 * S.g.form (S.endChart y) (S.T (S.endChart y)) V₀ := by
      simp only [map_sub, _root_.sub_apply, S.g.symmetric (S.endChart y) V₀ (S.T (S.endChart y))]
      ring
    rw [hexp] at hnn
    linarith only [hnn, hV₀_t, hμ_pos, hT_fut.1]
  have hV₀_ne : V₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hV₀_t; linarith only [hV₀_t, hμ_pos]
  have hV₀_fut : S.g.form (S.endChart y) (S.timeOrient.field (S.endChart y)) V₀ < 0 :=
    S.g.pair_neg_of_future hT_fut.1 (S.timeOrient.timelike _)
      (by rw [S.g.symmetric]; exact hT_fut.2) ⟨(by linarith only [hV₀_t, hμ_pos]), hVT_neg.le⟩ hV₀_ne
  have hw_ne : V₀ + (σ * δ) • E_r ≠ 0 := fun h0 => by rw [h0, map_zero] at hww; linarith only [hww]
  have hw_fut : S.g.form (S.endChart y) (S.timeOrient.field (S.endChart y)) (V₀ + (σ * δ) • E_r) < 0 :=
    S.g.pair_neg_of_future (by linarith only [hV₀_t, hμ_pos]) (S.timeOrient.timelike _)
      (by rw [S.g.symmetric]; exact hV₀_fut) ⟨hww.le, hVw.le⟩ hw_ne
  exact ⟨hww, hw_fut⟩

/-- Subcase 2b of slice compactness: any point `z_*` on the inner sphere `{x 0 = 0, r(x) = S.R_end}`
accumulated by slice points with `yM ≥ ε` admits a ball `B(z_*, ρ)` whose slice points inside
`endDomain S.R_end` all lie in a single fixed causal diamond inside `S.exterior`. -/
private theorem endChart_boundary_diamond_enclosure (S : SmoothVacuumBlackHoleExterior)
    {ε : ℝ} (hε : 0 < ε) {z_star : Coord5}
    (hz0 : z_star 0 = 0) (hzR : spatialRadius z_star = S.R_end)
    (hacc : ∀ r > 0, ∃ x₀ ∈ endDomain S.R_end,
      dist x₀ z_star < r ∧ ε ≤ yM S (S.endChart x₀)) :
    ∃ (p_past p_fut : S.M) (ρ : ℝ),
      p_past ∈ S.exterior ∧ p_fut ∈ S.exterior ∧ 0 < ρ ∧
      ∀ x ∈ endDomain S.R_end, x 0 = 0 → dist x z_star < ρ →
        S.timeOrient.CausalWithin S.exterior p_past (S.endChart x) ∧
        S.timeOrient.CausalWithin S.exterior (S.endChart x) p_fut := by
  have hR_pos : 0 < S.R_end := S.R_end_pos
  obtain ⟨M₀, _, hM₀, _, hC1⟩ := endChart_uniform_C1_bounds S
  obtain ⟨c₁, c₂, r, δ, hr_pos, hr_le_R, hδ_pos, hW_future⟩ :=
    endChart_tilted_timelike S hε hz0 hzR hacc
  let e_r := radialUnitVec z_star S.R_end
  let v_coord := tiltedKillingCoord c₁ c₂
  have her_norm_le : ‖e_r‖ ≤ 1 := radialUnitVec_norm_le hR_pos hzR
  have hshift_mem : ∀ x : Coord5, x ∈ endDomain S.R_end → dist x z_star < S.R_end / 8 →
      ∀ u : ℝ, 0 ≤ u → x + u • e_r ∈ endDomain S.R_end :=
    fun _ hx hxd _ hu => radialUnitVec_shift_mem hR_pos hzR hx hxd hu
  have hrad_zshift : ∀ u : ℝ, 0 ≤ u → spatialRadius (z_star + u • e_r) = S.R_end + u :=
    fun _ hu => spatialRadius_radialUnitVec_shift hR_pos hzR hu
  -- Define the fixed 1-parameter symmetry flow `Φ s q := stationFlow s (axialFlow (c₁ s) (c₂ s) q)`
  let Φ : ℝ → S.M → S.M := fun s q => S.stationFlow s (S.axialFlow (c₁ * s) (c₂ * s) q)
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun z : ℝ × S.M => Φ z.1 z.2) := by
    have hfst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × S.M → ℝ) :=
      contMDiff_fst
    have hmul1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × S.M => c₁ * z.1) :=
      (contDiff_const.mul contDiff_id).contMDiff.comp hfst
    have hmul2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × S.M => c₂ * z.1) :=
      (contDiff_const.mul contDiff_id).contMDiff.comp hfst
    have hax : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
        (fun z : ℝ × S.M => S.axialFlow (c₁ * z.1) (c₂ * z.1) z.2) :=
      S.axial_smooth.comp ((hmul1.prodMk hmul2).prodMk contMDiff_snd)
    exact S.station_smooth.comp (hfst.prodMk hax)
  have hΦ_zero : ∀ q, Φ 0 q = q := fun q => by simp [Φ, S.axial_zero, S.station_zero]
  have hΦ_add : ∀ a b q, Φ (a + b) q = Φ a (Φ b q) := fun a b q => by
    simp only [Φ, mul_add]
    rw [S.station_add, S.axial_add, S.flow_comm b (c₁ * a) (c₂ * a)]
  have hΦ_isom : ∀ s q u v,
      S.g.form (Φ s q)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) q u)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) q v) = S.g.form q u v := by
    intro s q u v
    have hst_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.axialFlow (c₁ * s) (c₂ * s) q) :=
      (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id) _).mdifferentiableAt (by simp)
    have hax_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (c₁ * s) (c₂ * s)) q :=
      (S.axial_smooth.comp ((contMDiff_const (c := (c₁ * s, c₂ * s))).prodMk contMDiff_id) q).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp q hst_d hax_d
    have hu := DFunLike.congr_fun hcomp u
    have hv := DFunLike.congr_fun hcomp v
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) q u =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.axialFlow (c₁ * s) (c₂ * s) q)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (c₁ * s) (c₂ * s)) q u) at hu
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) q v =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.axialFlow (c₁ * s) (c₂ * s) q)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (c₁ * s) (c₂ * s)) q v) at hv
    simp only [Φ]
    rw [hu, hv, S.station_isom, S.axial_isom]
  have hΦ_end : ∀ s q, q ∈ S.endRegion → Φ s q ∈ S.endRegion := fun s q hq =>
    stationFlow_mem_endRegion S s (axialFlow_mem_endRegion S (c₁ * s) (c₂ * s) hq)
  -- Fixed midpoint `z_mid := z_star + (r / 16) • e_r ∈ endDomain S.R_end`
  let s₀ : ℝ := (r / 16) / δ
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  let z_mid : Coord5 := z_star + (r / 16) • e_r
  have hzmid_dom : z_mid ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius (z_star + (r / 16) • e_r)
    rw [hrad_zshift (r / 16) (by positivity)]
    linarith only [hr_pos]
  -- Pick `ρ > 0` (`ρ ≤ r / 32`) so `Pi.single 0 1 + h` is future-timelike on `Metric.ball z_mid ρ`
  have hg00_mid : endChartMetric S z_mid 0 0 < 0 := by
    have h := (S.end_T_futureTimelike (S.endChart z_mid) ⟨z_mid, hzmid_dom, rfl⟩).1
    obtain ⟨hT, _, _⟩ := equivariant_endMap_killingVec S S.endChart_smooth
      S.endChart_station S.endChart_axial hzmid_dom
    rwa [hT] at h
  have hg00_cont : ContinuousAt (fun y => endChartMetric S y 0 0) z_mid :=
    (endChartMetric_smooth S 0 0).continuousOn.continuousAt
      ((isOpen_endDomain_local S.R_end).mem_nhds hzmid_dom)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_ball⟩ := Metric.isOpen_iff.mp (isOpen_endDomain_local S.R_end) z_mid hzmid_dom
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_g00⟩ := Metric.continuousAt_iff.mp hg00_cont (-(endChartMetric S z_mid 0 0) / 2)
    (by linarith only [hg00_mid])
  let η₀ : ℝ := -(endChartMetric S z_mid 0 0) / 2
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith only [hg00_mid]
  let ρ : ℝ := min (min (r / 32) (min ρ₁ ρ₂)) (min 1 (η₀ / (100 * M₀)))
  have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (lt_min hρ₁_pos hρ₂_pos)) (lt_min zero_lt_one (by positivity))
  have hρ_r32 : ρ ≤ r / 32 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_ρ1 : ρ ≤ ρ₁ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ_ρ2 : ρ ≤ ρ₂ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hρ_1 : ρ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_η : 100 * M₀ * ρ ≤ η₀ := by
    have h1 : ρ ≤ η₀ / (100 * M₀) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 100 * M₀)
    calc 100 * M₀ * ρ ≤ 100 * M₀ * (η₀ / (100 * M₀)) := h2
      _ = η₀ := by field_simp [show (100 * M₀ : ℝ) ≠ 0 by positivity]
  have hstraight_future : ∀ (y h : Coord5) (t_shift : ℝ),
      dist y z_mid < ρ → ‖h‖ < ρ →
      let y' := timeShift5 t_shift y
      let v := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y' (Pi.single 0 1 + h)
      y' ∈ endDomain S.R_end ∧
      S.g.form (S.endChart y') v v < 0 ∧
      S.g.form (S.endChart y') (S.timeOrient.field (S.endChart y')) v < 0 := by
    intro y h t_shift hy_d hh_n
    dsimp only
    have hy_dom : y ∈ endDomain S.R_end := hρ₁_ball (lt_of_lt_of_le hy_d hρ_ρ1)
    have hy'_dom : timeShift5 t_shift y ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius (timeShift5 t_shift y)
      rwa [spatialRadius_timeShift5]
    have hg00_y : endChartMetric S (timeShift5 t_shift y) 0 0 ≤ -η₀ := by
      rw [endChartMetric_timeShift5 S t_shift hy_dom 0 0]
      have hd := hρ₂_g00 (lt_of_lt_of_le hy_d hρ_ρ2)
      rw [Real.dist_eq] at hd
      have hu := (abs_le.mp hd.le).2
      dsimp only [η₀] at hu ⊢
      linarith only [hu]
    have hh_k : ∀ k : Fin 5, |h k| ≤ ρ := fun k => by
      have h1 := norm_le_pi_norm h k; rw [Real.norm_eq_abs] at h1; exact (lt_of_le_of_lt h1 hh_n).le
    have hT_vec : S.T (S.endChart (timeShift5 t_shift y)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) (Pi.single 0 1) :=
      (equivariant_endMap_killingVec S S.endChart_smooth S.endChart_station S.endChart_axial hy'_dom).1
    have hTh_bd : |S.g.form (S.endChart (timeShift5 t_shift y))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) (Pi.single 0 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) h)| ≤ 5 * M₀ * ρ := by
      rw [endChartMetric_quad]
      calc |∑ a : Fin 5, ∑ b : Fin 5, (Pi.single 0 (1 : ℝ) : Coord5) a * h b *
              endChartMetric S (timeShift5 t_shift y) a b|
          = |∑ b : Fin 5, h b * endChartMetric S (timeShift5 t_shift y) 0 b| := by
            congr 1; simp [Fin.sum_univ_five]
        _ ≤ ∑ b : Fin 5, |h b * endChartMetric S (timeShift5 t_shift y) 0 b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin 5, ρ * M₀ := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hh_k b) (hC1 _ hy'_dom 0 b).1 (abs_nonneg _) hρ_pos.le
        _ = 5 * M₀ * ρ := by simp; ring
    have hhh_bd : |S.g.form (S.endChart (timeShift5 t_shift y))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) h)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) h)| ≤ 25 * M₀ * ρ := by
      rw [endChartMetric_quad]
      calc |∑ a : Fin 5, ∑ b : Fin 5, h a * h b * endChartMetric S (timeShift5 t_shift y) a b|
          ≤ ∑ a : Fin 5, ∑ b : Fin 5, |h a * h b * endChartMetric S (timeShift5 t_shift y) a b| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, ρ * M₀ := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            have h1 : |h a| * |h b| ≤ ρ := by
              simpa [mul_one] using mul_le_mul (hh_k a) ((hh_k b).trans hρ_1) (abs_nonneg _) hρ_pos.le
            exact mul_le_mul h1 (hC1 _ hy'_dom a b).1 (abs_nonneg _) hρ_pos.le
        _ = 25 * M₀ * ρ := by simp; ring
    set e0 := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) (Pi.single 0 1)
    set vh := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) h
    have hmap : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 t_shift y) (Pi.single 0 1 + h) =
        e0 + vh := map_add _ _ _
    rw [hmap]
    have hvv : S.g.form (S.endChart (timeShift5 t_shift y)) (e0 + vh) (e0 + vh) < 0 := by
      have hexp : S.g.form (S.endChart (timeShift5 t_shift y)) (e0 + vh) (e0 + vh) =
          endChartMetric S (timeShift5 t_shift y) 0 0 +
          2 * S.g.form (S.endChart (timeShift5 t_shift y)) e0 vh +
          S.g.form (S.endChart (timeShift5 t_shift y)) vh vh := by
        simp only [map_add, _root_.add_apply, S.g.symmetric _ vh e0]
        change endChartMetric S (timeShift5 t_shift y) 0 0 + _ + (_ + _) = _
        ring
      rw [hexp]
      linarith only [hg00_y, (abs_le.mp hTh_bd).2, (abs_le.mp hhh_bd).2, hρ_η, hη₀_pos]
    have he0v : S.g.form (S.endChart (timeShift5 t_shift y)) e0 (e0 + vh) < 0 := by
      rw [map_add]
      change endChartMetric S (timeShift5 t_shift y) 0 0 +
          S.g.form (S.endChart (timeShift5 t_shift y)) e0 vh < 0
      linarith only [hg00_y, (abs_le.mp hTh_bd).2, hρ_η, hη₀_pos]
    have hT_fut := S.end_T_futureTimelike (S.endChart (timeShift5 t_shift y)) ⟨_, hy'_dom, rfl⟩
    rw [hT_vec] at hT_fut
    have hv_ne : e0 + vh ≠ 0 := fun h0 => by rw [h0, map_zero] at hvv; linarith only [hvv]
    have hv_fut : S.g.form (S.endChart (timeShift5 t_shift y))
        (S.timeOrient.field (S.endChart (timeShift5 t_shift y))) (e0 + vh) < 0 :=
      S.g.pair_neg_of_future hT_fut.1 (S.timeOrient.timelike _)
        (by rw [S.g.symmetric]; exact hT_fut.2) ⟨hvv.le, he0v.le⟩ hv_ne
    exact ⟨hy'_dom, hvv, hv_fut⟩
  -- Fixed causal diamond endpoints `p_past`, `p_fut ∈ S.endRegion ⊆ S.exterior`
  let p_fut : S.M := Φ s₀ (S.endChart (timeShift5 1 z_mid))
  let p_past : S.M := Φ (-s₀) (S.endChart (timeShift5 (-1) z_mid))
  have hp_fut_mem : p_fut ∈ S.exterior := endRegion_subset_exterior S
    (hΦ_end s₀ _ ⟨timeShift5 1 z_mid, by change S.R_end < spatialRadius _; rwa [spatialRadius_timeShift5], rfl⟩)
  have hp_past_mem : p_past ∈ S.exterior := endRegion_subset_exterior S
    (hΦ_end (-s₀) _ ⟨timeShift5 (-1) z_mid, by change S.R_end < spatialRadius _; rwa [spatialRadius_timeShift5], rfl⟩)
  -- Helper: compute velocity of `s ↦ Φ s (S.endChart (x + (a + b * s) • e_r))`
  have hflow_vel : ∀ (x : Coord5) (a b s : ℝ),
      x + (a + b * s) • e_r ∈ endDomain S.R_end →
      curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => Φ u (S.endChart (x + (a + b * u) • e_r))) s =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) (S.endChart (x + (a + b * s) • e_r))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (x + (a + b * s) • e_r)
            (v_coord (x + (a + b * s) • e_r) + b • e_r)) := by
    intro x a b s hmem
    set y := x + (a + b * s) • e_r
    let ψ : ℝ → S.M := fun h => Φ h (S.endChart (y + (b * h) • e_r))
    have hrewrite : (fun u => Φ u (S.endChart (x + (a + b * u) • e_r))) =
        (fun u => Φ s (ψ (u - s))) := by
      funext u
      simp only [ψ]
      rw [← hΦ_add s (u - s), add_sub_cancel]
      congr 2; ext k; simp [y]; ring
    have hψ_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ ψ 0 := by
      have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun h : ℝ => y + (b * h) • e_r) 0 := by
        have h1 : ContDiff ℝ ∞ (fun h : ℝ => y + (b * h) • e_r) :=
          contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
        exact h1.contMDiff 0
      have hy0 : y + (b * (0 : ℝ)) • e_r = y := by simp
      have hEC : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ S.endChart (y + (b * (0 : ℝ)) • e_r) := by
        rw [hy0]; exact S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hmem)
      have hcomp_ec : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun h : ℝ => S.endChart (y + (b * h) • e_r)) 0 :=
        hEC.comp 0 hline
      exact (hΦ_sm (0, S.endChart (y + (b * (0 : ℝ)) • e_r))).comp 0 (contMDiffAt_id.prodMk hcomp_ec)
    have hΦs_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (Φ s) (ψ 0) :=
      (hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)) (ψ 0)
    have hψ0 : ψ 0 = S.endChart y := by simp [ψ, hΦ_zero]
    have hψ_vel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ψ 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y + b • e_r) := by
      -- Express `ψ h = S.endChart (timeShift5 h (axialRot5 (c₁ * h) (c₂ * h) (y + (b * h) • e_r)))` locally!
      let α : ℝ → Coord5 := fun h => timeShift5 h (axialRot5 (c₁ * h) (c₂ * h) (y + (b * h) • e_r))
      have hα0 : α 0 = y := by ext k; fin_cases k <;> simp [α, timeShift5, axialRot5]
      have hα_ev : ψ =ᶠ[𝓝 (0 : ℝ)] S.endChart ∘ α := by
        have hopen_line : (fun h : ℝ => y + (b * h) • e_r) ⁻¹' endDomain S.R_end ∈ 𝓝 (0 : ℝ) := by
          have hc : Continuous (fun h : ℝ => y + (b * h) • e_r) :=
            continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
          exact hc.continuousAt.preimage_mem_nhds
            ((isOpen_endDomain_local S.R_end).mem_nhds (by simpa using hmem))
        filter_upwards [hopen_line] with h hh
        change Φ h (S.endChart (y + (b * h) • e_r)) = S.endChart (α h)
        have hrot_mem : S.R_end < spatialRadius (axialRot5 (c₁ * h) (c₂ * h) (y + (b * h) • e_r)) := by
          rw [spatialRadius_axialRot5]; exact hh
        simp only [Φ, α]
        rw [S.endChart_station h _ hrot_mem, S.endChart_axial (c₁ * h) (c₂ * h) _ hh]
      have hα_d : HasDerivAt α (v_coord y + b • e_r) 0 := by
        have hts_apply : ∀ (t : ℝ) (w : Coord5) (k : Fin 5),
            timeShift5 t w k = w k + (if k = 0 then t else 0) := fun t w k => by
          simp [timeShift5, Pi.single_apply]
        apply hasDerivAt_coord5
        intro k
        fin_cases k
        · change HasDerivAt (fun s => α s 0) ((v_coord y + b • e_r) 0) 0
          have h0 : (fun h : ℝ => α h 0) = fun h => y 0 + h := by
            funext h; simp [α, hts_apply, axialRot5, e_r, radialUnitVec]
          rw [h0]
          simpa [v_coord, tiltedKillingCoord, e_r, radialUnitVec] using (hasDerivAt_id' (0 : ℝ)).const_add (y 0)
        · change HasDerivAt (fun s => α s 1) ((v_coord y + b • e_r) 1) 0
          have h1 : (fun h : ℝ => α h 1) = fun h =>
              Real.cos (c₁ * h) * (y 1 + b * h * e_r 1) - Real.sin (c₁ * h) * (y 2 + b * h * e_r 2) := by
            funext h; simp [α, hts_apply, axialRot5]
          rw [h1]
          have hd_c : HasDerivAt (fun h => Real.cos (c₁ * h)) 0 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₁).cos using 1; simp
          have hd_s : HasDerivAt (fun h => Real.sin (c₁ * h)) c₁ 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₁).sin using 1; simp
          have hd_y1 : HasDerivAt (fun h => y 1 + b * h * e_r 1) (b * e_r 1) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 1)).const_add (y 1)
            simpa [mul_assoc] using this
          have hd_y2 : HasDerivAt (fun h => y 2 + b * h * e_r 2) (b * e_r 2) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 2)).const_add (y 2)
            simpa [mul_assoc] using this
          have htot := (hd_c.mul hd_y1).sub (hd_s.mul hd_y2)
          convert htot using 1
          change -c₁ * y 2 + b * e_r 1 = _
          simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, zero_add, one_mul]
          ring
        · change HasDerivAt (fun s => α s 2) ((v_coord y + b • e_r) 2) 0
          have h2 : (fun h : ℝ => α h 2) = fun h =>
              Real.sin (c₁ * h) * (y 1 + b * h * e_r 1) + Real.cos (c₁ * h) * (y 2 + b * h * e_r 2) := by
            funext h; simp [α, hts_apply, axialRot5]
          rw [h2]
          have hd_c : HasDerivAt (fun h => Real.cos (c₁ * h)) 0 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₁).cos using 1; simp
          have hd_s : HasDerivAt (fun h => Real.sin (c₁ * h)) c₁ 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₁).sin using 1; simp
          have hd_y1 : HasDerivAt (fun h => y 1 + b * h * e_r 1) (b * e_r 1) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 1)).const_add (y 1)
            simpa [mul_assoc] using this
          have hd_y2 : HasDerivAt (fun h => y 2 + b * h * e_r 2) (b * e_r 2) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 2)).const_add (y 2)
            simpa [mul_assoc] using this
          have htot := (hd_s.mul hd_y1).add (hd_c.mul hd_y2)
          convert htot using 1
          change c₁ * y 1 + b * e_r 2 = _
          simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, zero_add, one_mul]
        · change HasDerivAt (fun s => α s 3) ((v_coord y + b • e_r) 3) 0
          have h3 : (fun h : ℝ => α h 3) = fun h =>
              Real.cos (c₂ * h) * (y 3 + b * h * e_r 3) - Real.sin (c₂ * h) * (y 4 + b * h * e_r 4) := by
            funext h; simp [α, hts_apply, axialRot5]
          rw [h3]
          have hd_c : HasDerivAt (fun h => Real.cos (c₂ * h)) 0 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₂).cos using 1; simp
          have hd_s : HasDerivAt (fun h => Real.sin (c₂ * h)) c₂ 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₂).sin using 1; simp
          have hd_y3 : HasDerivAt (fun h => y 3 + b * h * e_r 3) (b * e_r 3) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 3)).const_add (y 3)
            simpa [mul_assoc] using this
          have hd_y4 : HasDerivAt (fun h => y 4 + b * h * e_r 4) (b * e_r 4) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 4)).const_add (y 4)
            simpa [mul_assoc] using this
          have htot := (hd_c.mul hd_y3).sub (hd_s.mul hd_y4)
          convert htot using 1
          change -c₂ * y 4 + b * e_r 3 = _
          simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, zero_add, one_mul]
          ring
        · change HasDerivAt (fun s => α s 4) ((v_coord y + b • e_r) 4) 0
          have h4 : (fun h : ℝ => α h 4) = fun h =>
              Real.sin (c₂ * h) * (y 3 + b * h * e_r 3) + Real.cos (c₂ * h) * (y 4 + b * h * e_r 4) := by
            funext h; simp [α, hts_apply, axialRot5]
          rw [h4]
          have hd_c : HasDerivAt (fun h => Real.cos (c₂ * h)) 0 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₂).cos using 1; simp
          have hd_s : HasDerivAt (fun h => Real.sin (c₂ * h)) c₂ 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).const_mul c₂).sin using 1; simp
          have hd_y3 : HasDerivAt (fun h => y 3 + b * h * e_r 3) (b * e_r 3) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 3)).const_add (y 3)
            simpa [mul_assoc] using this
          have hd_y4 : HasDerivAt (fun h => y 4 + b * h * e_r 4) (b * e_r 4) 0 := by
            have := (((hasDerivAt_id' (0 : ℝ)).const_mul b).mul_const (e_r 4)).const_add (y 4)
            simpa [mul_assoc] using this
          have htot := (hd_s.mul hd_y3).add (hd_c.mul hd_y4)
          convert htot using 1
          change c₂ * y 3 + b * e_r 4 = _
          simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, zero_add, one_mul]
      rw [hα_ev.mfderiv_eq]
      have hEC_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (α 0) := by
        rw [hα0]; exact (S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hmem)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (0 : ℝ) hEC_d hα_d.differentiableAt.mdifferentiableAt
      have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hα_m : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          v_coord y + b • e_r := by
        rw [mfderiv_eq_fderiv]; change fderiv ℝ α (0 : ℝ) (1 : ℝ) = _
        rw [hα_d.hasFDerivAt.fderiv]; simp [ContinuousLinearMap.toSpanSingleton_apply]
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.endChart ∘ α) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (α 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) at hval
      rw [hα_m] at hval
      have hstep : ∀ (w : Coord5), w = y →
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart w (v_coord y + b • e_r) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y + b • e_r) := by rintro _ rfl; rfl
      exact hval.trans (hstep (α 0) hα0)
    unfold curveVelocity
    rw [hrewrite]
    have hsub_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u - s) s :=
      ((hasDerivAt_id' s).sub_const s).differentiableAt.mdifferentiableAt
    have hsub_m : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u - s) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) =
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (s - s)) := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun u => u - s) s (1 : ℝ) = (1 : ℝ)
      rw [((hasDerivAt_id' s).sub_const s).hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    have hψ_at' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ψ (s - s) := by
      rw [sub_self]; exact hψ_at.mdifferentiableAt (by simp)
    have hΦs_at' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) (ψ (s - s)) := by
      rw [sub_self]; exact hΦs_at.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (f := fun u => ψ (u - s)) (g := Φ s) s hΦs_at'
      (hψ_at'.comp (f := fun u : ℝ => u - s) (g := ψ) s hsub_d)
    have hval := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
    have hcomp2 := mfderiv_comp (f := fun u : ℝ => u - s) (g := ψ) s hψ_at' hsub_d
    have hval2 := DFunLike.congr_fun hcomp2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (ψ ∘ fun u => u - s) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ψ (s - s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => u - s) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)) at hval2
    rw [hsub_m] at hval2
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Φ s ∘ (ψ ∘ fun u => u - s)) s
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) = _
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Φ s ∘ (ψ ∘ fun u => u - s)) s
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) (ψ (s - s))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (ψ ∘ fun u => u - s) s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)) at hval
    rw [hval, hval2]
    have hstep : ∀ (u : ℝ), u = 0 →
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) (ψ u)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ψ u ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) u)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) (S.endChart y)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y + b • e_r)) := by
      rintro _ rfl; rw [hψ_vel]
      have hst2 : ∀ (q : S.M) (hq : q = S.endChart y),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) q
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y + b • e_r)) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s) (S.endChart y)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (v_coord y + b • e_r)) := by
        rintro _ rfl; rfl
      exact hst2 (ψ 0) hψ0
    exact hstep (s - s) (sub_self s)
  -- Assemble the 2-piece future and past causal chains for any `x ∈ endDomain S.R_end` with `x 0 = 0`, `dist x z_star < ρ`
  refine ⟨p_past, p_fut, ρ, hp_past_mem, hp_fut_mem, hρ_pos, fun x hx _ hxd => ?_⟩
  have hxd_r32 : dist x z_star < r / 32 := lt_of_lt_of_le hxd hρ_r32
  have hxd_R8 : dist x z_star < S.R_end / 8 := by linarith only [hxd_r32, hr_le_R, hR_pos]
  have hx_mem_ext : S.endChart x ∈ S.exterior := endRegion_subset_exterior S ⟨x, hx, rfl⟩
  -- Piece helper for the straight-line segment inside `Φ s₀` / `Φ (-s₀)`
  have hstraight_piece : ∀ (s_flow : ℝ) (a h : Coord5) (t₀ : ℝ) {p₁ p₂ : S.M},
      Φ s_flow (S.endChart (timeShift5 t₀ a)) = p₁ →
      Φ s_flow (S.endChart (timeShift5 (t₀ + 1) (a + h))) = p₂ →
      dist a z_mid < ρ → dist (a + h) z_mid < ρ → ‖h‖ < ρ →
      ∃ c_seg : SmoothCurvePiece 𝓘(ℝ, Coord5) p₁ p₂,
        c_seg.IsFutureCausal S.timeOrient ∧ MapsTo c_seg.curve (Icc c_seg.start c_seg.finish) S.exterior := by
    intro s_flow a h t₀ p₁ p₂ hp₁ hp₂ ha_d hah_d hh_n
    have hconv : ∀ t ∈ Icc (0 : ℝ) 1, dist (a + t • h) z_mid < ρ := fun t ht => by
      have heq : a + t • h - z_mid = (1 - t) • (a - z_mid) + t • (a + h - z_mid) := by
        ext k; simp; ring
      rw [dist_eq_norm, heq]
      calc ‖(1 - t) • (a - z_mid) + t • (a + h - z_mid)‖
          ≤ (1 - t) * dist a z_mid + t * dist (a + h) z_mid := by
            have := norm_add_le ((1 - t) • (a - z_mid)) (t • (a + h - z_mid))
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1, ← dist_eq_norm, ← dist_eq_norm] at this
            exact this
        _ < (1 - t) * ρ + t * ρ := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · simp [ha_d]
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · simp [hah_d]
              · exact add_lt_add (mul_lt_mul_of_pos_left ha_d (sub_pos.mpr ht1))
                  (mul_lt_mul_of_pos_left hah_d ht0)
        _ = ρ := by ring
    let c_seg : SmoothCurvePiece 𝓘(ℝ, Coord5) p₁ p₂ :=
      { start := 0
        finish := 1
        ordered := zero_lt_one
        curve := fun t => Φ s_flow (S.endChart (timeShift5 (t₀ + t) (a + t • h)))
        start_eq := by simpa using hp₁
        finish_eq := by simpa using hp₂
        smooth := fun t ht => by
          have hdom := (hstraight_future (a + t • h) h (t₀ + t) (hconv t ht) hh_n).1
          have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
              (fun u : ℝ => timeShift5 (t₀ + u) (a + u • h)) t := by
            have hc : ContDiff ℝ ∞ (fun u : ℝ => timeShift5 (t₀ + u) (a + u • h)) :=
              (contDiff_const.add (contDiff_id.smul contDiff_const)).add
                ((contDiff_const.add contDiff_id).smul contDiff_const)
            exact hc.contMDiff t
          have hEC := S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hdom)
          have hEC_line : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
              (fun u : ℝ => S.endChart (timeShift5 (t₀ + u) (a + u • h))) t :=
            ContMDiffAt.comp (g := S.endChart) t hEC hline
          have hΦf : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (Φ s_flow)
              (S.endChart (timeShift5 (t₀ + t) (a + t • h))) :=
            (hΦ_sm.comp ((contMDiff_const (c := s_flow)).prodMk contMDiff_id)) _
          exact ContMDiffAt.comp (g := Φ s_flow) t hΦf hEC_line }
    refine ⟨c_seg, ?_, fun t ht => endRegion_subset_exterior S
      (hΦ_end s_flow _ ⟨_, (hstraight_future (a + t • h) h (t₀ + t) (hconv t ht) hh_n).1, rfl⟩)⟩
    refine SmoothCurvePiece.IsFutureTimelike.isFutureCausal
      ⟨fun t ht => (c_seg.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
    obtain ⟨hdom, hvv, hvfut⟩ := hstraight_future (a + t • h) h (t₀ + t) (hconv t ht) hh_n
    have hline_d : HasDerivAt (fun u : ℝ => timeShift5 (t₀ + u) (a + u • h))
        ((Pi.single 0 (1 : ℝ) : Coord5) + h) t := by
      have h1 : HasDerivAt (fun u : ℝ => a + u • h) h t := by
        simpa using ((hasDerivAt_id' t).smul_const h).const_add a
      have h2 : HasDerivAt (fun u : ℝ => (t₀ + u) • (Pi.single 0 (1 : ℝ) : Coord5))
          (Pi.single 0 (1 : ℝ) : Coord5) t := by
        simpa using ((hasDerivAt_id' t).const_add t₀).smul_const (Pi.single 0 (1 : ℝ) : Coord5)
      have hsum := h1.add h2
      have hfn : (fun u : ℝ => timeShift5 (t₀ + u) (a + u • h)) =
          (fun u : ℝ => a + u • h) + (fun u : ℝ => (t₀ + u) • (Pi.single 0 (1 : ℝ) : Coord5)) := rfl
      rw [hfn, add_comm (Pi.single 0 (1 : ℝ) : Coord5) h]
      exact hsum
    have hline_m : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun u : ℝ => timeShift5 (t₀ + u) (a + u • h)) t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) =
        ((Pi.single 0 (1 : ℝ) : Coord5) + h) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun u : ℝ => timeShift5 (t₀ + u) (a + u • h)) t (1 : ℝ) =
        ((Pi.single 0 (1 : ℝ) : Coord5) + h)
      rw [hline_d.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    have hEC_d := (S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hdom)).mdifferentiableAt (by simp)
    have hΦ_d := ((hΦ_sm.comp (contMDiff_const (c := s_flow) |>.prodMk contMDiff_id))
      (S.endChart (timeShift5 (t₀ + t) (a + t • h)))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t hΦ_d (hEC_d.comp t hline_d.differentiableAt.mdifferentiableAt)
    have hcomp2 := mfderiv_comp t hEC_d hline_d.differentiableAt.mdifferentiableAt
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5))
        (fun u => Φ s_flow (S.endChart (timeShift5 (t₀ + u) (a + u • h)))) t =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s_flow) (S.endChart (timeShift5 (t₀ + t) (a + t • h)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 (t₀ + t) (a + t • h))
            (Pi.single 0 1 + h)) := by
      let e1 : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (fun u => Φ s_flow (S.endChart (timeShift5 (t₀ + u) (a + u • h)))) t e1 = _
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (fun u => Φ s_flow (S.endChart (timeShift5 (t₀ + u) (a + u • h)))) t e1 =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ s_flow) (S.endChart (timeShift5 (t₀ + t) (a + t • h)))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
              (fun u => S.endChart (timeShift5 (t₀ + u) (a + u • h))) t e1) :=
        congrArg (fun L => L e1) hcomp
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (fun u => S.endChart (timeShift5 (t₀ + u) (a + u • h))) t e1 =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (timeShift5 (t₀ + t) (a + t • h))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
              (fun u => timeShift5 (t₀ + u) (a + u • h)) t e1) :=
        congrArg (fun L => L e1) hcomp2
      exact h1.trans (congrArg _ (h2.trans (congrArg _ hline_m)))
    change S.g.form _ (curveVelocity (I := 𝓘(ℝ, Coord5))
        (fun u => Φ s_flow (S.endChart (timeShift5 (t₀ + u) (a + u • h)))) t) _ < 0 ∧ _
    rw [hvel]
    exact ⟨by rw [hΦ_isom]; exact hvv,
      isometry_family_preserves_futureTimelike S hΦ_sm hΦ_zero hΦ_isom s_flow _ hvv hvfut⟩
  -- Build the past chain `p_past → Φ (-s₀) (S.endChart (x + (r/16) • e_r)) → S.endChart x`
  have hpast : S.timeOrient.CausalWithin S.exterior p_past (S.endChart x) := by
    have hmid_pt : Φ (-s₀) (S.endChart (timeShift5 (-1 + 1) (z_mid + (x - z_star)))) =
        Φ (-s₀) (S.endChart (x + (r / 16) • e_r)) := by
      congr 2; ext k; simp [z_mid, timeShift5]; ring
    obtain ⟨c1_seg, hc1_causal, hc1_in⟩ := hstraight_piece (-s₀) z_mid (x - z_star) (-1)
      rfl hmid_pt (by simp [hρ_pos])
      (by
        have heq : z_mid + (x - z_star) - z_mid = x - z_star := by abel
        rw [dist_eq_norm, heq, ← dist_eq_norm]; exact hxd)
      (by rwa [← dist_eq_norm])
    let c_down : SmoothCurvePiece 𝓘(ℝ, Coord5)
        (Φ (-s₀) (S.endChart (x + (r / 16) • e_r))) (S.endChart x) :=
      { start := -s₀
        finish := 0
        ordered := by linarith only [hs₀_pos]
        curve := fun s => Φ s (S.endChart (x + (0 + (-δ) * s) • e_r))
        start_eq := by
          have hmul : 0 + (-δ) * (-s₀) = r / 16 := by dsimp only [s₀]; field_simp [hδ_pos.ne']; ring
          rw [hmul]
        finish_eq := by simp [hΦ_zero]
        smooth := fun s hs => by
          have hu_nn : 0 ≤ 0 + (-δ) * s := by nlinarith only [hs.2, hδ_pos]
          have hdom := hshift_mem x hx hxd_R8 _ hu_nn
          have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
              (fun u : ℝ => x + (0 + (-δ) * u) • e_r) s :=
            (contDiff_const.add ((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const)).contMDiff s
          have hEC := S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hdom)
          exact (hΦ_sm (s, _)).comp s (contMDiffAt_id.prodMk (hEC.comp s hline)) }
    have hc_down_causal : c_down.IsFutureCausal S.timeOrient := by
      refine SmoothCurvePiece.IsFutureTimelike.isFutureCausal ⟨fun s hs => (c_down.smooth s hs).contMDiffWithinAt, fun s hs => ?_⟩
      have hu_nn : 0 ≤ 0 + (-δ) * s := by nlinarith only [hs.2, hδ_pos]
      have hu_le : 0 + (-δ) * s ≤ r / 16 := by
        have h1 : -s ≤ s₀ := by linarith only [hs.1]
        have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        have h3 : δ * s₀ = r / 16 := by dsimp only [s₀]; field_simp [hδ_pos.ne']
        linarith only [h2, h3]
      have hdom := hshift_mem x hx hxd_R8 _ hu_nn
      have hdist : dist (x + (0 + (-δ) * s) • e_r) z_star < r / 8 := by
        calc dist (x + (0 + (-δ) * s) • e_r) z_star
            ≤ dist (x + (0 + (-δ) * s) • e_r) x + dist x z_star := dist_triangle _ _ _
          _ = ‖(0 + (-δ) * s) • e_r‖ + dist x z_star := by rw [dist_eq_norm, add_sub_cancel_left]
          _ ≤ (r / 16) * 1 + dist x z_star := by
              rw [norm_smul, Real.norm_of_nonneg hu_nn]
              linarith only [mul_le_mul hu_le her_norm_le (norm_nonneg _) (by positivity)]
          _ < r / 8 := by linarith only [hxd_r32, hr_pos]
      have hvel := hflow_vel x 0 (-δ) s hdom
      have hwf := hW_future (-1) (by norm_num) _ hdom hdist
      have hneg1 : (-1 : ℝ) * δ = -δ := by ring
      rw [hneg1] at hwf
      change S.g.form _ (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => Φ u (S.endChart (x + (0 + (-δ) * u) • e_r))) s) _ < 0 ∧ _
      rw [hvel]
      exact ⟨by rw [hΦ_isom]; exact hwf.1,
        isometry_family_preserves_futureTimelike S hΦ_sm hΦ_zero hΦ_isom s _ hwf.1 hwf.2⟩
    have hc_down_in : MapsTo c_down.curve (Icc (-s₀) 0) S.exterior := fun s hs =>
      endRegion_subset_exterior S (hΦ_end s _ ⟨_, hshift_mem x hx hxd_R8 _ (by nlinarith only [hs.2, hδ_pos]), rfl⟩)
    have hchain : S.timeOrient.CausalChainWithin S.exterior p_past (S.endChart x) :=
      .snoc (.snoc (.nil p_past hp_past_mem) c1_seg hc1_causal hc1_in) c_down hc_down_causal hc_down_in
    exact hchain.causalWithin
  -- Build the future chain `S.endChart x → Φ s₀ (S.endChart (x + (r/16) • e_r)) → p_fut`
  have hfut : S.timeOrient.CausalWithin S.exterior (S.endChart x) p_fut := by
    let c_up : SmoothCurvePiece 𝓘(ℝ, Coord5)
        (S.endChart x) (Φ s₀ (S.endChart (x + (r / 16) • e_r))) :=
      { start := 0
        finish := s₀
        ordered := hs₀_pos
        curve := fun s => Φ s (S.endChart (x + (0 + δ * s) • e_r))
        start_eq := by simp [hΦ_zero]
        finish_eq := by
          have hmul : 0 + δ * s₀ = r / 16 := by dsimp only [s₀]; field_simp [hδ_pos.ne']; ring
          rw [hmul]
        smooth := fun s hs => by
          have hu_nn : 0 ≤ 0 + δ * s := by nlinarith only [hs.1, hδ_pos]
          have hdom := hshift_mem x hx hxd_R8 _ hu_nn
          have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
              (fun u : ℝ => x + (0 + δ * u) • e_r) s :=
            (contDiff_const.add ((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const)).contMDiff s
          have hEC := S.endChart_smooth.contMDiffAt ((isOpen_endDomain_local S.R_end).mem_nhds hdom)
          exact (hΦ_sm (s, _)).comp s (contMDiffAt_id.prodMk (hEC.comp s hline)) }
    have hc_up_causal : c_up.IsFutureCausal S.timeOrient := by
      refine SmoothCurvePiece.IsFutureTimelike.isFutureCausal ⟨fun s hs => (c_up.smooth s hs).contMDiffWithinAt, fun s hs => ?_⟩
      have hu_nn : 0 ≤ 0 + δ * s := by nlinarith only [hs.1, hδ_pos]
      have hu_le : 0 + δ * s ≤ r / 16 := by
        have h2 := mul_le_mul_of_nonneg_left hs.2 hδ_pos.le
        have h3 : δ * s₀ = r / 16 := by dsimp only [s₀]; field_simp [hδ_pos.ne']
        linarith only [h2, h3]
      have hdom := hshift_mem x hx hxd_R8 _ hu_nn
      have hdist : dist (x + (0 + δ * s) • e_r) z_star < r / 8 := by
        calc dist (x + (0 + δ * s) • e_r) z_star
            ≤ dist (x + (0 + δ * s) • e_r) x + dist x z_star := dist_triangle _ _ _
          _ = ‖(0 + δ * s) • e_r‖ + dist x z_star := by rw [dist_eq_norm, add_sub_cancel_left]
          _ ≤ (r / 16) * 1 + dist x z_star := by
              rw [norm_smul, Real.norm_of_nonneg hu_nn]
              linarith only [mul_le_mul hu_le her_norm_le (norm_nonneg _) (by positivity)]
          _ < r / 8 := by linarith only [hxd_r32, hr_pos]
      have hvel := hflow_vel x 0 δ s hdom
      have hwf := hW_future 1 (by norm_num) _ hdom hdist
      rw [one_mul] at hwf
      change S.g.form _ (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun u => Φ u (S.endChart (x + (0 + δ * u) • e_r))) s) _ < 0 ∧ _
      rw [hvel]
      exact ⟨by rw [hΦ_isom]; exact hwf.1,
        isometry_family_preserves_futureTimelike S hΦ_sm hΦ_zero hΦ_isom s _ hwf.1 hwf.2⟩
    have hc_up_in : MapsTo c_up.curve (Icc 0 s₀) S.exterior := fun s hs =>
      endRegion_subset_exterior S (hΦ_end s _ ⟨_, hshift_mem x hx hxd_R8 _ (by nlinarith only [hs.1, hδ_pos]), rfl⟩)
    have hstart2 : Φ s₀ (S.endChart (timeShift5 0 (x + (r / 16) • e_r))) =
        Φ s₀ (S.endChart (x + (r / 16) • e_r)) := by simp [timeShift5]
    have hfin2 : Φ s₀ (S.endChart (timeShift5 (0 + 1) (x + (r / 16) • e_r + (z_star - x)))) = p_fut := by
      congr 2; ext k; simp [z_mid, timeShift5]; ring
    obtain ⟨c2_seg, hc2_causal, hc2_in⟩ := hstraight_piece s₀ (x + (r / 16) • e_r) (z_star - x) 0
      hstart2 hfin2
      (by
        have heq : (x + (r / 16) • e_r) - z_mid = x - z_star := by dsimp only [z_mid]; abel
        rw [dist_eq_norm, heq, ← dist_eq_norm]; exact hxd)
      (by
        have heq : (x + (r / 16) • e_r) + (z_star - x) = z_mid := by dsimp only [z_mid]; abel
        rw [heq]; simp [hρ_pos])
      (by rw [norm_sub_rev, ← dist_eq_norm]; exact hxd)
    have hchain : S.timeOrient.CausalChainWithin S.exterior (S.endChart x) p_fut :=
      .snoc (.snoc (.nil (S.endChart x) hx_mem_ext) c_up hc_up_causal hc_up_in) c2_seg hc2_causal hc2_in
    exact hchain.causalWithin
  exact ⟨hpast, hfut⟩

/-- Compactness of the slice core outside `endDomain R_e` where `yM ≥ ε > 0`. -/
theorem isCompact_slice_yM_ge_not_far (S : SmoothVacuumBlackHoleExterior)
    {ε R_e : ℝ} (hε : 0 < ε) (hRe : S.R_end ≤ R_e) :
    IsCompact {p ∈ S.slice ∩ S.exterior | ε ≤ yM S p ∧ p ∉ S.endChart '' endDomain R_e} := by
  let K : Set S.M := {p ∈ S.slice ∩ S.exterior | ε ≤ yM S p ∧ p ∉ S.endChart '' endDomain R_e}
  have hyM_cont : Continuous (yM S) := by
    unfold yM
    have hdet_cont : Continuous (fun p => (S.killingGram p).det) := by
      simp_rw [Matrix.det_apply]
      exact continuous_finsetSum _ fun σ _ =>
        (continuous_finsetProd _ fun i _ => (killingGram_smooth S (σ i) i).continuous).const_smul _
    exact continuous_const.mul (Real.continuous_sqrt.comp hdet_cont.neg)
  have hfar_open : IsOpen (S.endChart '' endDomain R_e) := by
    have heq : S.endChart '' endDomain R_e = S.endRegion ∩ S.endChartInv ⁻¹' (endDomain R_e) := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        have hxR : x ∈ endDomain S.R_end := lt_of_le_of_lt hRe hx
        exact ⟨⟨x, hxR, rfl⟩, by simpa [S.endChart_left_inv x hxR] using hx⟩
      · rintro ⟨hp_end, hp_Re⟩
        exact ⟨S.endChartInv p, hp_Re, S.endChart_right_inv p hp_end⟩
    rw [heq]
    exact S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open
      (isOpen_endDomain_local R_e)
  have hK_closed_in_ext : ∀ p : S.M, p ∈ S.exterior → p ∈ closure K → p ∈ K := by
    intro p hp_ext hp_cl
    have hmem_slice : p ∈ S.slice := S.slice_closed.closure_subset (closure_mono (fun _ h => h.1.1) hp_cl)
    have hmem_y : ε ≤ yM S p :=
      (isClosed_le continuous_const hyM_cont).closure_subset (closure_mono (fun _ h => h.2.1) hp_cl)
    have hmem_notfar : p ∉ S.endChart '' endDomain R_e :=
      hfar_open.isClosed_compl.closure_subset (closure_mono (fun _ h => h.2.2) hp_cl)
    exact ⟨⟨hmem_slice, hp_ext⟩, hmem_y, hmem_notfar⟩
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hfK
  by_cases hend : S.endRegion ∈ f
  · -- Case 2: `f` lives inside `S.endRegion`; pull back to `Coord5`
    let A : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ S.R_end ≤ spatialRadius x ∧ spatialRadius x ≤ R_e}
    have hA_comp : IsCompact A := by
      have hsr_cont : Continuous spatialRadius := by
        unfold spatialRadius
        exact ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
          ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2)).sqrt
      have hA_closed : IsClosed A :=
        (isClosed_eq (continuous_apply 0) continuous_const).inter
          ((isClosed_le continuous_const hsr_cont).inter (isClosed_le hsr_cont continuous_const))
      have hA_sub : A ⊆ Metric.closedBall (0 : Coord5) (max R_e 0) := by
        intro x ⟨hx0, _, hxR⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
        intro i
        have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R_e ^ 2 := by
          have hnn : 0 ≤ R_e := le_trans S.R_end_pos.le hRe
          dsimp only [spatialRadius] at hxR
          have h1 := mul_le_mul hxR hxR (Real.sqrt_nonneg _) hnn
          rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h1
        have hR_le : R_e ≤ max R_e 0 := le_max_left _ _
        have hR_nn : 0 ≤ R_e := le_trans S.R_end_pos.le hRe
        fin_cases i
        · simp [hx0]
        · change ‖x 1‖ ≤ max R_e 0
          rw [Real.norm_eq_abs]; nlinarith only [hsq, hR_le, hR_nn, sq_abs (x 1), abs_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), le_max_right R_e 0]
        · change ‖x 2‖ ≤ max R_e 0
          rw [Real.norm_eq_abs]; nlinarith only [hsq, hR_le, hR_nn, sq_abs (x 2), abs_nonneg (x 2), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4), le_max_right R_e 0]
        · change ‖x 3‖ ≤ max R_e 0
          rw [Real.norm_eq_abs]; nlinarith only [hsq, hR_le, hR_nn, sq_abs (x 3), abs_nonneg (x 3), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4), le_max_right R_e 0]
        · change ‖x 4‖ ≤ max R_e 0
          rw [Real.norm_eq_abs]; nlinarith only [hsq, hR_le, hR_nn, sq_abs (x 4), abs_nonneg (x 4), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), le_max_right R_e 0]
      exact (isCompact_closedBall (0 : Coord5) (max R_e 0)).of_isClosed_subset hA_closed hA_sub
    have hA_mem : A ∈ f.map S.endChartInv := by
      rw [Ultrafilter.mem_map]
      have hK_and_end : K ∩ S.endRegion ∈ f := Filter.inter_mem (Filter.le_principal_iff.mp hfK) hend
      refine Filter.mem_of_superset hK_and_end ?_
      intro p ⟨hpK, hp_end⟩
      have hp_se : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hpK.1.1, hp_end⟩
      rw [S.slice_end_compat] at hp_se
      obtain ⟨x, ⟨hx_dom, hx0⟩, rfl⟩ := hp_se
      rw [Set.mem_preimage, S.endChart_left_inv x hx_dom]
      refine ⟨hx0, hx_dom.le, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hpK.2.2 ⟨x, hgt, rfl⟩
    obtain ⟨z_star, hzA, hfz⟩ :=
      (isCompact_iff_ultrafilter_le_nhds.mp hA_comp) (f.map S.endChartInv) (Filter.le_principal_iff.mpr hA_mem)
    rcases eq_or_lt_of_le hzA.2.1 with hzR | hzR_lt
    · -- Subcase 2b: `spatialRadius z_star = S.R_end` → enclose in a fixed compact causal diamond!
      have hacc : ∀ r > 0, ∃ x₀ ∈ endDomain S.R_end,
          dist x₀ z_star < r ∧ ε ≤ yM S (S.endChart x₀) := by
        intro r hr
        have hball_f : S.endChartInv ⁻¹' Metric.ball z_star r ∈ f := by
          have : Metric.ball z_star r ∈ f.map S.endChartInv := hfz (Metric.ball_mem_nhds z_star hr)
          exact this
        have hinter : (K ∩ S.endRegion) ∩ (S.endChartInv ⁻¹' Metric.ball z_star r) ∈ f :=
          Filter.inter_mem (Filter.inter_mem (Filter.le_principal_iff.mp hfK) hend) hball_f
        obtain ⟨p, ⟨hpK, hp_end⟩, hp_ball⟩ := f.nonempty_of_mem hinter
        obtain ⟨x₀, hx₀_dom, rfl⟩ := hp_end
        rw [Set.mem_preimage, S.endChart_left_inv x₀ hx₀_dom, Metric.mem_ball] at hp_ball
        exact ⟨x₀, hx₀_dom, hp_ball, hpK.2.1⟩
      obtain ⟨p_past, p_fut, ρ, hp_past, hp_fut, hρ_pos, hdiam⟩ :=
        endChart_boundary_diamond_enclosure S hε hzA.1 hzR.symm hacc
      let D : Set S.M := {q ∈ S.exterior |
        S.timeOrient.CausalWithin S.exterior p_past q ∧ S.timeOrient.CausalWithin S.exterior q p_fut}
      have hD_comp : IsCompact D := S.exterior_compactDiamonds p_past hp_past p_fut hp_fut
      have hD_mem : D ∈ f := by
        have hball_f : S.endChartInv ⁻¹' Metric.ball z_star ρ ∈ f :=
          hfz (Metric.ball_mem_nhds z_star hρ_pos)
        have hinter := Filter.inter_mem (Filter.inter_mem (Filter.le_principal_iff.mp hfK) hend) hball_f
        refine Filter.mem_of_superset hinter ?_
        intro p ⟨⟨hpK, hp_end⟩, hp_ball⟩
        have hp_se : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hpK.1.1, hp_end⟩
        rw [S.slice_end_compat] at hp_se
        obtain ⟨x, ⟨hx_dom, hx0⟩, rfl⟩ := hp_se
        rw [Set.mem_preimage, S.endChart_left_inv x hx_dom, Metric.mem_ball] at hp_ball
        exact ⟨endRegion_subset_exterior S ⟨x, hx_dom, rfl⟩, hdiam x hx_dom hx0 hp_ball⟩
      obtain ⟨p_star, hpD, hfp⟩ :=
        (isCompact_iff_ultrafilter_le_nhds.mp hD_comp) f (Filter.le_principal_iff.mpr hD_mem)
      have hp_cl : p_star ∈ closure K := by
        rw [mem_closure_iff_clusterPt]
        exact ClusterPt.mono (ClusterPt.of_le_nhds hfp) hfK
      exact ⟨p_star, hK_closed_in_ext p_star hpD.1 hp_cl, hfp⟩
    · -- Subcase 2a: `S.R_end < spatialRadius z_star` → direct image convergence via `S.endChart`
      have hcont_at : ContinuousAt S.endChart z_star :=
        S.endChart_smooth.continuousOn.continuousAt
          ((isOpen_endDomain_local S.R_end).mem_nhds hzR_lt)
      have hf_lim : (f : Filter S.M) ≤ 𝓝 (S.endChart z_star) := by
        have hmap_lim : Filter.map S.endChart (Filter.map S.endChartInv (f : Filter S.M)) ≤
            𝓝 (S.endChart z_star) :=
          (Filter.map_mono hfz).trans hcont_at.tendsto
        rw [Filter.map_map] at hmap_lim
        have heq_f : Filter.map (S.endChart ∘ S.endChartInv) (f : Filter S.M) = (f : Filter S.M) := by
          have hev : (S.endChart ∘ S.endChartInv) =ᶠ[f] id :=
            Filter.eventually_of_mem hend S.endChart_right_inv
          rw [Filter.map_congr hev, Filter.map_id]
        rwa [heq_f] at hmap_lim
      have hp_cl : S.endChart z_star ∈ closure K := by
        rw [mem_closure_iff_clusterPt]
        exact ClusterPt.mono (ClusterPt.of_le_nhds hf_lim) hfK
      exact ⟨S.endChart z_star, hK_closed_in_ext _ (endRegion_subset_exterior S ⟨z_star, hzR_lt, rfl⟩) hp_cl, hf_lim⟩
  · -- Case 1: `S.endRegion ∉ f`, so `S.slice \ S.endRegion ∈ f` → use `S.slice_compact_core`
    have hnot_end : S.endRegionᶜ ∈ f := Ultrafilter.compl_mem_iff_notMem.mpr hend
    have hcore_mem : S.slice \ S.endRegion ∈ f := by
      refine Filter.mem_of_superset (Filter.inter_mem (Filter.le_principal_iff.mp hfK) hnot_end) ?_
      intro p ⟨hpK, hp_ne⟩
      exact ⟨hpK.1.1, hp_ne⟩
    obtain ⟨p_star, hp_core, hfp⟩ :=
      (isCompact_iff_ultrafilter_le_nhds.mp S.slice_compact_core) f (Filter.le_principal_iff.mpr hcore_mem)
    have hp_cl : p_star ∈ closure K := by
      rw [mem_closure_iff_clusterPt]
      exact ClusterPt.mono (ClusterPt.of_le_nhds hfp) hfK
    have hp_y : ε ≤ yM S p_star :=
      (isClosed_le continuous_const hyM_cont).closure_subset (closure_mono (fun _ h => h.2.1) hp_cl)
    have hp_ext : p_star ∈ S.exterior := slice_mem_exterior_of_yM_pos S hp_core.1 (lt_of_lt_of_le hε hp_y)
    exact ⟨p_star, hK_closed_in_ext p_star hp_ext hp_cl, hfp⟩

/-! ## 3. Asymptotically Circularized End Bridge & Sign-Normalized Harmonic Conjugate -/

private theorem spatialRadius_eq_asymptotics (x : Coord5) :
    spatialRadius x = Asymptotics.spatialRadius x := rfl

private theorem smoothAsymptoticDecay_to_asymptotics {α R : ℝ} {f : Coord5 → ℝ}
    (h : SmoothAsymptoticDecay α R f) : Asymptotics.SmoothAsymptoticDecay α R f := h

/-- Pullback 5×5 metric of `S.g` in the asymptotically circularized end coordinates `c1.endCirc`. -/
def endCircMetric5 (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    S.g.form (c1.endCirc.endMap x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x (Pi.single j 1))

/-- Spatial `t = 0` restriction of `endCircMetric5` to `Vec4` for `Asymptotics`. -/
def endCircMetric4 (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (Z : Asymptotics.Vec4) : Asymptotics.Mat5 :=
  endCircMetric5 S c1 (Asymptotics.embed4 Z)

/-- Polar quadrant slice map `(p, q₀) ↦ c1.endCirc.endMap ![0, p, 0, q₀, 0]`. -/
def endCircSlice (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (z : Plane) : S.M :=
  c1.endCirc.endMap (Asymptotics.embed4 (Asymptotics.sliceVec z.1 z.2))

theorem endCircMetric5_symm (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (x : Coord5) : (endCircMetric5 S c1 x)ᵀ = endCircMetric5 S c1 x := by
  ext i j; exact S.g.symmetric _ _ _

theorem endCircMetric5_smooth (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => endCircMetric5 S c1 x i j) (endDomain c1.endCirc.R_circ) :=
  metric_pullback_smooth_of_local_diffeo S (isOpen_endDomain_local c1.endCirc.R_circ)
    c1.endCirc.endMap_smooth c1.endCirc.endMap_diffeo i j

theorem endCircMetric4_decay (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (i j : Fin 5) :
    Asymptotics.DecayInf (fun Z => endCircMetric4 S c1 Z i j - Asymptotics.mink5 i j)
      (max c1.endCirc.R_circ 1) c1.endCirc.α_circ := by
  have hmink : Asymptotics.mink5 i j = minkowski5 i j := by
    fin_cases i <;> fin_cases j <;> simp [Asymptotics.mink5_apply, minkowski5]
  have hdec := Asymptotics.decayInf_of_smoothAsymptoticDecay c1.endCirc.R_circ_pos
    ((endCircMetric5_smooth S c1 i j).sub contDiffOn_const)
    (smoothAsymptoticDecay_to_asymptotics (by simpa [endCircMetric5, hmink] using c1.endCirc.endMap_decay i j))
  exact hdec.mono_R (le_max_left _ _)

theorem endCircMetric4_inv (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (θ₁ θ₂ : ℝ) {Z : Asymptotics.Vec4} (hZ : Z ∈ Asymptotics.ext4 (max c1.endCirc.R_circ 1)) :
    Asymptotics.orthPull (Asymptotics.blockRot θ₁ θ₂) (endCircMetric4 S c1) Z =
      endCircMetric4 S c1 Z := by
  let x : Coord5 := Asymptotics.embed4 Z
  have hx : x ∈ endDomain c1.endCirc.R_circ := by
    change c1.endCirc.R_circ < spatialRadius (Asymptotics.embed4 Z)
    have hrad : spatialRadius (Asymptotics.embed4 Z) = Asymptotics.rad4 Z :=
      (spatialRadius_eq_asymptotics _).trans (Asymptotics.spatialRadius_embed4 Z)
    rw [hrad]
    exact lt_of_le_of_lt (le_max_left _ _) hZ
  have hx_rot : axialRot5 θ₁ θ₂ x ∈ endDomain c1.endCirc.R_circ := by
    change c1.endCirc.R_circ < spatialRadius (axialRot5 θ₁ θ₂ x)
    rwa [spatialRadius_axialRot5]
  let L : Coord5 →L[ℝ] Coord5 := (Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂)).mulVecLin.toContinuousLinearMap
  have hL_eq : ∀ y : Coord5, axialRot5 θ₁ θ₂ y = L y := fun y => by
    ext k
    have hmul : L y k = ∑ j : Fin 5, Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) k j * y j := rfl
    rw [hmul, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [Asymptotics.liftMat4_zero_zero, Asymptotics.liftMat4_zero_succ,
        one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    · simp only [Asymptotics.liftMat4_succ_zero, Asymptotics.liftMat4_succ_succ,
        zero_mul, zero_add, Fin.sum_univ_four]
      fin_cases i <;> simp [axialRot5, Asymptotics.blockRot] <;> ring
  have hpush : ∀ k : Fin 5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (c1.endCirc.endMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x (Pi.single k 1)) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (axialRot5 θ₁ θ₂ x)
        (L (Pi.single k 1)) := by
    intro k
    have hev : S.axialFlow θ₁ θ₂ ∘ c1.endCirc.endMap =ᶠ[𝓝 x] c1.endCirc.endMap ∘ axialRot5 θ₁ θ₂ :=
      Filter.eventually_of_mem ((isOpen_endDomain_local c1.endCirc.R_circ).mem_nhds hx)
        fun y hy => (c1.endCirc.endMap_axial θ₁ θ₂ y hy).symm
    have hF_x : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x :=
      (c1.endCirc.endMap_smooth.contMDiffAt ((isOpen_endDomain_local c1.endCirc.R_circ).mem_nhds hx)).mdifferentiableAt (by simp)
    have hF_x' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (axialRot5 θ₁ θ₂ x) :=
      (c1.endCirc.endMap_smooth.contMDiffAt ((isOpen_endDomain_local c1.endCirc.R_circ).mem_nhds hx_rot)).mdifferentiableAt (by simp)
    have hax_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (c1.endCirc.endMap x) :=
      (S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id) _).mdifferentiableAt (by simp)
    have hrot_d : HasFDerivAt (axialRot5 θ₁ θ₂) L x := by
      have hfun : axialRot5 θ₁ θ₂ = L := funext hL_eq
      rw [hfun]; exact L.hasFDerivAt
    have hc1 := mfderiv_comp x hax_d hF_x
    have hc2 := mfderiv_comp x hF_x' hrot_d.differentiableAt.mdifferentiableAt
    have h1 := DFunLike.congr_fun hc1 (Pi.single k 1)
    have h2 := DFunLike.congr_fun hc2 (Pi.single k 1)
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ c1.endCirc.endMap) x (Pi.single k 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (c1.endCirc.endMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x (Pi.single k 1)) at h1
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c1.endCirc.endMap ∘ axialRot5 θ₁ θ₂) x (Pi.single k 1) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (axialRot5 θ₁ θ₂ x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axialRot5 θ₁ θ₂) x (Pi.single k 1)) at h2
    have hrot_m : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axialRot5 θ₁ θ₂) x (Pi.single k 1) = L (Pi.single k 1) := by
      rw [mfderiv_eq_fderiv, hrot_d.fderiv]; rfl
    rw [hrot_m] at h2
    exact h1.symm.trans ((DFunLike.congr_fun hev.mfderiv_eq (Pi.single k 1)).trans h2)
  have hL_single : ∀ k : Fin 5, L (Pi.single k 1) =
      ∑ a : Fin 5, Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) a k • Pi.single a (1 : ℝ) := by
    intro k; ext m
    have hmul : L (Pi.single k 1) m = ∑ j : Fin 5,
        Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) m j * (Pi.single k (1 : ℝ) : Coord5) j := rfl
    rw [hmul]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hrot_emb : axialRot5 θ₁ θ₂ x = Asymptotics.embed4 (Asymptotics.blockRot θ₁ θ₂ *ᵥ Z) :=
    Asymptotics.axialRot5_embed4 θ₁ θ₂ Z
  ext i j
  simp only [Asymptotics.orthPull, endCircMetric4, Matrix.mul_apply, Matrix.transpose_apply]
  have hsym_eq : endCircMetric5 S c1 x i j =
      S.g.form (c1.endCirc.endMap (axialRot5 θ₁ θ₂ x))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (axialRot5 θ₁ θ₂ x) (L (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (axialRot5 θ₁ θ₂ x) (L (Pi.single j 1))) := by
    unfold endCircMetric5
    simp only [Matrix.of_apply]
    rw [← S.axial_isom θ₁ θ₂ (c1.endCirc.endMap x), hpush i, hpush j, c1.endCirc.endMap_axial θ₁ θ₂ x hx]
  rw [hsym_eq, hrot_emb]
  let x' : Coord5 := Asymptotics.embed4 (Asymptotics.blockRot θ₁ θ₂ *ᵥ Z)
  let F' := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x'
  let e' : Fin 5 → TangentSpace 𝓘(ℝ, Coord5) x' := fun a => Pi.single a (1 : ℝ)
  have hF'L : ∀ k : Fin 5, F' (L (Pi.single k 1)) =
      ∑ a : Fin 5, Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) a k • F' (e' a) := fun k => by
    have hLk : (L (Pi.single k 1) : TangentSpace 𝓘(ℝ, Coord5) x') =
        ∑ a : Fin 5, Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) a k • e' a := hL_single k
    conv_lhs => rw [hLk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => map_smul F' _ (e' a)
  have hsum_l : ∀ (s : Finset (Fin 5)) (f : Fin 5 → TangentSpace 𝓘(ℝ, Coord5) (c1.endCirc.endMap x'))
      (w : TangentSpace 𝓘(ℝ, Coord5) (c1.endCirc.endMap x')),
      S.g.form (c1.endCirc.endMap x') (∑ b ∈ s, f b) w =
        ∑ b ∈ s, S.g.form (c1.endCirc.endMap x') (f b) w := by
    intro s f w
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, map_zero]; rfl
    | cons b s hb ih =>
      rw [Finset.sum_cons, map_add]
      change S.g.form (c1.endCirc.endMap x') (f b) w +
        S.g.form (c1.endCirc.endMap x') (∑ a ∈ s, f a) w = _
      rw [ih, Finset.sum_cons]
  have hsm_l : ∀ (c : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, Coord5) (c1.endCirc.endMap x')),
      S.g.form (c1.endCirc.endMap x') (c • w₁) w₂ = c * S.g.form (c1.endCirc.endMap x') w₁ w₂ :=
    fun c w₁ w₂ => by rw [map_smul]; rfl
  have hbilin :
      S.g.form (c1.endCirc.endMap x') (F' (L (Pi.single i 1))) (F' (L (Pi.single j 1))) =
      ∑ b : Fin 5, ∑ a : Fin 5,
        Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) b i *
          (Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) a j *
            endCircMetric5 S c1 x' b a) := by
    rw [hF'L i, hF'L j, hsum_l]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsm_l, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  change _ = S.g.form (c1.endCirc.endMap x') (F' (L (Pi.single i 1))) (F' (L (Pi.single j 1)))
  rw [hbilin]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem endCircSlice_mem_regularExterior (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {p q₀ : ℝ} (hp : 0 < p) (hq : 0 < q₀) (hl : c1.endCirc.R_circ < Asymptotics.rad2 p q₀) :
    endCircSlice S c1 (p, q₀) ∈ regularExterior S := by
  let x : Coord5 := Asymptotics.embed4 (Asymptotics.sliceVec p q₀)
  have hx : x ∈ endDomain c1.endCirc.R_circ := by
    change c1.endCirc.R_circ < spatialRadius x
    have hrad : spatialRadius x = Asymptotics.rad2 p q₀ := by
      rw [spatialRadius_eq_asymptotics, Asymptotics.spatialRadius_embed4, Asymptotics.rad4_sliceVec]
    rwa [hrad]
  refine ⟨c1.endCirc.endMap_mem_exterior x hx, fun c hc => ?_⟩
  obtain ⟨_, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S c1.endCirc.endMap_smooth
    c1.endCirc.endMap_station c1.endCirc.endMap_axial hx
  change c 0 • S.Φ₁ (c1.endCirc.endMap x) + c 1 • S.Φ₂ (c1.endCirc.endMap x) = 0 at hc
  rw [hΦ₁, hΦ₂, ← map_smul, ← map_smul, ← map_add] at hc
  have hzero : c 0 • (![0, -x 2, x 1, 0, 0] : Coord5) + c 1 • (![0, 0, 0, -x 4, x 3] : Coord5) = 0 :=
    (c1.endCirc.endMap_diffeo x hx).1 (hc.trans (map_zero _).symm)
  ext i
  fin_cases i
  · have := congrFun hzero 2
    simp [x, Asymptotics.embed4, Asymptotics.sliceVec] at this
    exact this.resolve_right hp.ne'
  · have := congrFun hzero 4
    simp [x, Asymptotics.embed4, Asymptotics.sliceVec] at this
    exact this.resolve_right hq.ne'

theorem endCircSlice_killingGram (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {p q₀ : ℝ} (hl : c1.endCirc.R_circ < Asymptotics.rad2 p q₀) :
    S.killingGram (endCircSlice S c1 (p, q₀)) = Asymptotics.gramPol (endCircMetric4 S c1) p q₀ := by
  let x : Coord5 := Asymptotics.embed4 (Asymptotics.sliceVec p q₀)
  have hx : x ∈ endDomain c1.endCirc.R_circ := by
    change c1.endCirc.R_circ < spatialRadius x
    have hrad : spatialRadius x = Asymptotics.rad2 p q₀ := by
      rw [spatialRadius_eq_asymptotics, Asymptotics.spatialRadius_embed4, Asymptotics.rad4_sliceVec]
    rwa [hrad]
  obtain ⟨hT, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S c1.endCirc.endMap_smooth
    c1.endCirc.endMap_station c1.endCirc.endMap_axial hx
  have hx1 : (![0, -x 2, x 1, 0, 0] : Coord5) = p • Pi.single 2 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [x, Asymptotics.embed4, Asymptotics.sliceVec]
  have hx2 : (![0, 0, 0, -x 4, x 3] : Coord5) = q₀ • Pi.single 4 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [x, Asymptotics.embed4, Asymptotics.sliceVec]
  rw [hx1, map_smul] at hΦ₁
  rw [hx2, map_smul] at hΦ₂
  have hsm_l : ∀ (c : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, Coord5) (c1.endCirc.endMap x)),
      S.g.form (c1.endCirc.endMap x) (c • w₁) w₂ = c * S.g.form (c1.endCirc.endMap x) w₁ w₂ :=
    fun c w₁ w₂ => by rw [map_smul]; rfl
  have hsm_r : ∀ (c : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, Coord5) (c1.endCirc.endMap x)),
      S.g.form (c1.endCirc.endMap x) w₁ (c • w₂) = c * S.g.form (c1.endCirc.endMap x) w₁ w₂ :=
    fun c w₁ w₂ => by rw [map_smul]; rfl
  ext i j
  simp only [Asymptotics.gramPol, Asymptotics.gramS, Asymptotics.symIdx, endCircMetric4,
    endCircMetric5, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, killingGram_apply]
  change S.g.form (c1.endCirc.endMap x)
      (killingVec S i (c1.endCirc.endMap x)) (killingVec S j (c1.endCirc.endMap x)) =
    ![1, p, q₀] i *
      S.g.form (c1.endCirc.endMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x (Pi.single (![0, 2, 4] i) 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap x (Pi.single (![0, 2, 4] j) 1)) *
      ![1, p, q₀] j
  fin_cases i <;> fin_cases j <;>
    simp [killingVec, hT, hΦ₁, hΦ₂, hsm_r] <;>
    ring

theorem endCircSlice_yB (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {p q₀ : ℝ} (hp : 0 < p) (hq : 0 < q₀) (hl : c1.endCirc.R_circ < Asymptotics.rad2 p q₀) :
    yB S c1 (c1.proj (endCircSlice S c1 (p, q₀))) = Asymptotics.areaPol (endCircMetric4 S c1) p q₀ := by
  rw [← yM_eq_yB S c1 (endCircSlice_mem_regularExterior S c1 hp hq hl)]
  simp [yM, Asymptotics.areaPol, endCircSlice_killingGram S c1 hl]

private theorem isConnected_farQuadrant (R : ℝ) (hR : 0 ≤ R) :
    IsConnected {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R < Asymptotics.rad2 z.1 z.2} := by
  let Q : Set Plane := {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R < Asymptotics.rad2 z.1 z.2}
  have hbase : (R + 1, R + 1) ∈ Q :=
    ⟨by linarith, by linarith, lt_of_lt_of_le (by linarith) (Asymptotics.le_rad2_left (by linarith))⟩
  refine IsPathConnected.isConnected ⟨(R + 1, R + 1), hbase, fun z hz => ?_⟩
  let M : ℝ := max (R + 1) (max z.1 z.2) + 1
  have hM_R : R + 1 < M := by dsimp only [M]; linarith [le_max_left (R + 1) (max z.1 z.2)]
  have hM_1 : z.1 < M := by
    dsimp only [M]; linarith [le_trans (le_max_left z.1 z.2) (le_max_right (R + 1) (max z.1 z.2))]
  have hM_2 : z.2 < M := by
    dsimp only [M]; linarith [le_trans (le_max_right z.1 z.2) (le_max_right (R + 1) (max z.1 z.2))]
  have hseg : ∀ (a b : Plane), a ∈ Q → b ∈ Q → a.1 ≤ b.1 → a.2 ≤ b.2 → JoinedIn Q a b := by
    intro a b ha hb h1 h2
    refine ⟨{
      toFun := fun t => ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1, (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hge1 : a.1 ≤ (1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1 := by nlinarith only [h1, ht0, ht1]
    have hge2 : a.2 ≤ (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2 := by nlinarith only [h2, ht0, ht1]
    refine ⟨lt_of_lt_of_le ha.1 hge1, lt_of_lt_of_le ha.2.1 hge2, ?_⟩
    have hrad_le : Asymptotics.rad2 a.1 a.2 ≤
        Asymptotics.rad2 ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1) ((1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2) := by
      apply Real.sqrt_le_sqrt
      nlinarith only [hge1, hge2, ha.1, ha.2.1]
    exact lt_of_lt_of_le ha.2.2 hrad_le
  have hM_mem : (M, M) ∈ Q := ⟨by linarith, by linarith,
    lt_of_lt_of_le (by linarith) (Asymptotics.le_rad2_left (by linarith))⟩
  have hj1 : JoinedIn Q (R + 1, R + 1) (M, M) := hseg _ _ hbase hM_mem hM_R.le hM_R.le
  have hj2 : JoinedIn Q z (M, M) := hseg z (M, M) hz hM_mem hM_1.le hM_2.le
  exact hj1.trans hj2.symm

/-- A globally sign-normalized harmonic conjugate `xB` on `c1.B_reg` together with its matching
`Asymptotics.DoubledCoordHyp` on the far polar quadrant of `c1.endCirc`. -/
structure NormalizedHarmonicConjugate (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) where
  xB : c1.B_reg → ℝ
  chartSign : LocalCircularChart S c1.B_reg c1.proj → ℝ
  xB_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ xB
  chartSign_pm : ∀ lc, chartSign lc = 1 ∨ chartSign lc = -1
  xB_hodge : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (z : Plane), z ∈ lc.chart.target →
    ∀ a : Fin 2, WeylMap.partialP a (fun u => xB (lc.chart.symm u)) z =
      chartSign lc * WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) z a
  R_asymp : ℝ
  R_asymp_ge : max c1.endCirc.R_circ 1 ≤ R_asymp
  H : Asymptotics.DoubledCoordHyp R_asymp c1.endCirc.α_circ
  H_y : H.y = Asymptotics.areaPol (endCircMetric4 S c1)
  H_x : H.x = fun p q₀ => xB (c1.proj (endCircSlice S c1 (p, q₀)))
  H_fderiv : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_asymp < Asymptotics.rad2 p q₀ →
    HasFDerivAt (fun pq : ℝ × ℝ => (H.y pq.1 pq.2, H.x pq.1 pq.2))
      (Asymptotics.lin2 (H.dy_dp p q₀) (H.dy_dq p q₀) (H.dx_dp p q₀) (H.dx_dq p q₀)) (p, q₀)

/-- Existence of a globally sign-normalized harmonic conjugate aligned with `c1.endCirc`. -/
theorem exists_normalizedHarmonicConjugate (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) : Nonempty (NormalizedHarmonicConjugate S c1) := by
  obtain ⟨xB₀, chartSign₀, hxB₀_sm, hsign₀_pm, hxB₀_hodge⟩ :=
    exists_global_harmonic_conjugate S c1
  let g4 := endCircMetric4 S c1
  let R₀ : ℝ := max c1.endCirc.R_circ 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ _
  have hR₀_ge : c1.endCirc.R_circ ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hα : 0 < c1.endCirc.α_circ := c1.endCirc.α_circ_pos
  have hdec := endCircMetric4_decay S c1
  have hinv : ∀ θ₁ θ₂ : ℝ, ∀ Z ∈ Asymptotics.ext4 R₀,
      Asymptotics.orthPull (Asymptotics.blockRot θ₁ θ₂) g4 Z = g4 Z :=
    fun θ₁ θ₂ Z hZ => endCircMetric4_inv S c1 θ₁ θ₂ hZ
  -- Pick `R_pos ≥ R₀` large enough that `q_end` is uniformly pos-def and `y_pol` has `∂_p y > 0`
  obtain ⟨C11, hC11_nn, h11_bd⟩ := (hdec 1 1).2 []
  obtain ⟨C22, hC22_nn, h22_bd⟩ := (hdec 3 3).2 []
  obtain ⟨C12, hC12_nn, h12_bd⟩ := (hdec 1 3).2 []
  -- Also use `y_pol` derivative positivity via `Asymptotics.doubledCoordHyp_of_decay` trick:
  -- simply pick `R_pos` so `|q11 - 1| ≤ 1/4`, `|q22 - 1| ≤ 1/4`, `|q12| ≤ 1/4`, AND
  -- show `∂_p y_pol ≠ 0` at a single large point (in fact everywhere for `l > R_pos`).
  -- Wait: for `q_end` pos-def we only need `C_q := max (max C11 C22) (max C12 1)`.
  let C_q : ℝ := max (max C11 C22) (max C12 1)
  have hCq_pos : 0 < C_q := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Also bound `g4 (sliceVec p q₀) (symIdx i) (symIdx j) - mink3 i j` and their 1st derivs for `∂_p y > 0`
  have hsym3_bd : ∃ R_y ≥ R₀, ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_y < Asymptotics.rad2 p q₀ →
      0 < WeylMap.partialP 0 (fun u => Asymptotics.areaPol g4 u.1 u.2) (p, q₀) := by
    -- Build `D(Z) = -det(gramS Z)` decay to 1 with `D_0 (D - 1)` decaying as `l^{-α - 1}`
    let sub3 : Asymptotics.Vec4 → Matrix (Fin 3) (Fin 3) ℝ := fun Z =>
      Matrix.of fun i j => g4 Z (Asymptotics.symIdx i) (Asymptotics.symIdx j)
    let D : Asymptotics.Vec4 → ℝ := fun Z => -(sub3 Z).det
    have hsub3_dec : ∀ i j : Fin 3,
        Asymptotics.DecayInf (fun Z => sub3 Z i j - Asymptotics.mink3 i j) R₀ c1.endCirc.α_circ := fun i j => by
      have hm : Asymptotics.mink5 (Asymptotics.symIdx i) (Asymptotics.symIdx j) = Asymptotics.mink3 i j := by
        fin_cases i <;> fin_cases j <;> simp [Asymptotics.symIdx, Asymptotics.mink5_apply, Asymptotics.mink3]
      simpa [sub3, hm] using hdec (Asymptotics.symIdx i) (Asymptotics.symIdx j)
    have hsub3_0 : ∀ i j : Fin 3, Asymptotics.DecayInf (fun Z => sub3 Z i j) R₀ 0 := fun i j => by
      convert ((hsub3_dec i j).mono_exp hR₀_ge1 hα.le).add (Asymptotics.DecayInf.const (Asymptotics.mink3 i j) R₀) using 1
      ext Z; ring
    have hD_sub1 : Asymptotics.DecayInf (fun Z => D Z - 1) R₀ c1.endCirc.α_circ := by
      have heq : (fun Z => D Z - 1) = fun Z =>
          -((sub3 Z 0 0 - (-1)) * sub3 Z 1 1 * sub3 Z 2 2 +
            (-1) * (sub3 Z 1 1 - 1) * sub3 Z 2 2 +
            (-1) * 1 * (sub3 Z 2 2 - 1) -
            sub3 Z 0 0 * sub3 Z 1 2 * sub3 Z 2 1 -
            sub3 Z 0 1 * sub3 Z 1 0 * sub3 Z 2 2 +
            sub3 Z 0 1 * sub3 Z 1 2 * sub3 Z 2 0 +
            sub3 Z 0 2 * sub3 Z 1 0 * sub3 Z 2 1 -
            sub3 Z 0 2 * sub3 Z 1 1 * sub3 Z 2 0) := by
        ext Z; simp only [D, Matrix.det_fin_three]; ring
      rw [heq]
      have d00 : Asymptotics.DecayInf (fun Z => sub3 Z 0 0 - (-1)) R₀ c1.endCirc.α_circ := by
        simpa [Asymptotics.mink3] using hsub3_dec 0 0
      have d11 : Asymptotics.DecayInf (fun Z => sub3 Z 1 1 - 1) R₀ c1.endCirc.α_circ := by
        simpa [Asymptotics.mink3] using hsub3_dec 1 1
      have d22 : Asymptotics.DecayInf (fun Z => sub3 Z 2 2 - 1) R₀ c1.endCirc.α_circ := by
        simpa [Asymptotics.mink3] using hsub3_dec 2 2
      have d01 : Asymptotics.DecayInf (fun Z => sub3 Z 0 1) R₀ c1.endCirc.α_circ := by
        simpa [Asymptotics.mink3] using hsub3_dec 0 1
      have d02 : Asymptotics.DecayInf (fun Z => sub3 Z 0 2) R₀ c1.endCirc.α_circ := by
        simpa [Asymptotics.mink3] using hsub3_dec 0 2
      have d12 : Asymptotics.DecayInf (fun Z => sub3 Z 1 2) R₀ c1.endCirc.α_circ := by
        simpa [Asymptotics.mink3] using hsub3_dec 1 2
      have t1 : Asymptotics.DecayInf (fun Z => (sub3 Z 0 0 - (-1)) * sub3 Z 1 1 * sub3 Z 2 2) R₀ c1.endCirc.α_circ := by
        simpa [add_zero] using (d00.mul hR₀_pos (hsub3_0 1 1)).mul hR₀_pos (hsub3_0 2 2)
      have t2 : Asymptotics.DecayInf (fun Z => (-1) * (sub3 Z 1 1 - 1) * sub3 Z 2 2) R₀ c1.endCirc.α_circ := by
        simpa [add_zero] using (d11.const_mul (-1)).mul hR₀_pos (hsub3_0 2 2)
      have t3 : Asymptotics.DecayInf (fun Z => (-1) * 1 * (sub3 Z 2 2 - 1)) R₀ c1.endCirc.α_circ := d22.const_mul _
      have t4 : Asymptotics.DecayInf (fun Z => sub3 Z 0 0 * sub3 Z 1 2 * sub3 Z 2 1) R₀ c1.endCirc.α_circ := by
        simpa [zero_add, add_zero] using ((hsub3_0 0 0).mul hR₀_pos d12).mul hR₀_pos (hsub3_0 2 1)
      have t5 : Asymptotics.DecayInf (fun Z => sub3 Z 0 1 * sub3 Z 1 0 * sub3 Z 2 2) R₀ c1.endCirc.α_circ := by
        simpa [add_zero] using (d01.mul hR₀_pos (hsub3_0 1 0)).mul hR₀_pos (hsub3_0 2 2)
      have t6 : Asymptotics.DecayInf (fun Z => sub3 Z 0 1 * sub3 Z 1 2 * sub3 Z 2 0) R₀ c1.endCirc.α_circ := by
        simpa [add_zero] using (d01.mul hR₀_pos (hsub3_0 1 2)).mul hR₀_pos (hsub3_0 2 0)
      have t7 : Asymptotics.DecayInf (fun Z => sub3 Z 0 2 * sub3 Z 1 0 * sub3 Z 2 1) R₀ c1.endCirc.α_circ := by
        simpa [add_zero] using (d02.mul hR₀_pos (hsub3_0 1 0)).mul hR₀_pos (hsub3_0 2 1)
      have t8 : Asymptotics.DecayInf (fun Z => sub3 Z 0 2 * sub3 Z 1 1 * sub3 Z 2 0) R₀ c1.endCirc.α_circ := by
        simpa [add_zero] using (d02.mul hR₀_pos (hsub3_0 1 1)).mul hR₀_pos (hsub3_0 2 0)
      exact (((((((t1.add t2).add t3).sub t4).sub t5).add t6).add t7).sub t8).neg
    obtain ⟨CD0, hCD0_nn, hD0_bd⟩ := hD_sub1.2 []
    obtain ⟨CD1, hCD1_nn, hD1_bd⟩ := hD_sub1.2 [0]
    let CD : ℝ := max (max CD0 CD1) 1
    have hCD_pos : 0 < CD := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let R_y : ℝ := max R₀ ((8 * CD) ^ (1 / c1.endCirc.α_circ)) + 1
    refine ⟨R_y, by dsimp only [R_y]; linarith [le_max_left R₀ ((8 * CD) ^ (1 / c1.endCirc.α_circ))], fun p q₀ hp hq hl => ?_⟩
    have hl_R0 : R₀ < Asymptotics.rad2 p q₀ := lt_of_le_of_lt
      (by dsimp only [R_y]; linarith [le_max_left R₀ ((8 * CD) ^ (1 / c1.endCirc.α_circ))]) hl
    have hl_pos : 0 < Asymptotics.rad2 p q₀ := lt_trans hR₀_pos hl_R0
    have hl_pow : (8 * CD) ^ (1 / c1.endCirc.α_circ) < Asymptotics.rad2 p q₀ := lt_of_le_of_lt
      (by dsimp only [R_y]; linarith [le_max_right R₀ ((8 * CD) ^ (1 / c1.endCirc.α_circ))]) hl
    have hCD_sm : CD * (Asymptotics.rad2 p q₀) ^ (-c1.endCirc.α_circ) ≤ 1 / 8 := by
      have h1 : 8 * CD ≤ (Asymptotics.rad2 p q₀) ^ c1.endCirc.α_circ := by
        have hp2 := Real.rpow_le_rpow (by positivity) hl_pow.le hα.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hp2
        exact hp2
      rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos _)]
      linarith only [h1]
    have hZ : Asymptotics.sliceVec p q₀ ∈ Asymptotics.ext4 R₀ := by
      show R₀ < Asymptotics.rad4 (Asymptotics.sliceVec p q₀); rwa [Asymptotics.rad4_sliceVec]
    have hD_val : |D (Asymptotics.sliceVec p q₀) - 1| ≤ 1 / 8 := by
      have hb := hD0_bd (Asymptotics.sliceVec p q₀) hZ
      simp only [Asymptotics.partialIter, List.length_nil, Nat.cast_zero, sub_zero,
        Asymptotics.rad4_sliceVec] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
        (Real.rpow_nonneg hl_pos.le _)).trans hCD_sm)
    have hD_pos : 0 < D (Asymptotics.sliceVec p q₀) := by linarith only [(abs_le.mp hD_val).1]
    have hD_lo : 7 / 8 ≤ D (Asymptotics.sliceVec p q₀) := by linarith only [(abs_le.mp hD_val).1]
    have hD_d_val : |Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀)| ≤
        (1 / 8) / Asymptotics.rad2 p q₀ := by
      have hb := hD1_bd (Asymptotics.sliceVec p q₀) hZ
      simp only [Asymptotics.partialIter, List.length_singleton, Nat.cast_one,
        Asymptotics.rad4_sliceVec] at hb
      have hpow : (Asymptotics.rad2 p q₀) ^ (-c1.endCirc.α_circ - 1) =
          (Asymptotics.rad2 p q₀) ^ (-c1.endCirc.α_circ) / Asymptotics.rad2 p q₀ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hl_pos, sub_eq_add_neg]
      rw [hpow] at hb
      calc |Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀)|
          ≤ CD1 * ((Asymptotics.rad2 p q₀) ^ (-c1.endCirc.α_circ) / Asymptotics.rad2 p q₀) := hb
        _ ≤ (CD * (Asymptotics.rad2 p q₀) ^ (-c1.endCirc.α_circ)) / Asymptotics.rad2 p q₀ := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_trans (le_max_right CD0 CD1) (le_max_left (max CD0 CD1) 1))
                (Real.rpow_nonneg hl_pos.le _)) hl_pos.le
        _ ≤ (1 / 8) / Asymptotics.rad2 p q₀ := div_le_div_of_nonneg_right hCD_sm hl_pos.le
    -- Compute `partialP 0 (areaPol g4) (p, q₀)` directly
    have harea_eq : (fun u : Plane => Asymptotics.areaPol g4 u.1 u.2) =ᶠ[𝓝 (p, q₀)]
        fun u => 2 * u.1 * u.2 * Real.sqrt (D (Asymptotics.sliceVec u.1 u.2)) := by
      have hopenQ : IsOpen {u : Plane | 0 < u.1 ∧ 0 < u.2} :=
        (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
      filter_upwards [hopenQ.mem_nhds ⟨hp, hq⟩] with u ⟨hu1, hu2⟩
      unfold Asymptotics.areaPol
      rw [Asymptotics.gramPol_det]
      have hneg : -(u.1 ^ 2 * u.2 ^ 2 * (Asymptotics.gramS g4 u.1 u.2).det) =
          (u.1 * u.2) ^ 2 * D (Asymptotics.sliceVec u.1 u.2) := by
        simp only [D, sub3, Asymptotics.gramS]; ring
      rw [hneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hu1 hu2).le]; ring
    have hD_diff_at : DifferentiableAt ℝ D (Asymptotics.sliceVec p q₀) := by
      have h1 : DifferentiableAt ℝ (fun W => D W - 1) (Asymptotics.sliceVec p q₀) :=
        (hD_sub1.1.differentiableOn (by simp) _ hZ).differentiableAt
          ((Asymptotics.isOpen_ext4 R₀).mem_nhds hZ)
      simpa using h1.add_const (1 : ℝ)
    have hline_s : HasDerivAt (fun s : ℝ => Asymptotics.sliceVec s q₀) (Asymptotics.e4 0) p := by
      have heq : (fun s : ℝ => Asymptotics.sliceVec s q₀) =
          fun s => Asymptotics.sliceVec p q₀ + (s - p) • Asymptotics.e4 0 := by
        ext s i; fin_cases i <;> simp [Asymptotics.sliceVec, Asymptotics.e4]
      rw [heq]
      simpa using ((hasDerivAt_id' p).sub_const p).smul_const (Asymptotics.e4 0) |>.const_add (Asymptotics.sliceVec p q₀)
    have hDs_d : HasDerivAt (fun s : ℝ => D (Asymptotics.sliceVec s q₀))
        (Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀)) p := by
      have h1 := hD_diff_at.hasFDerivAt.comp_hasDerivAt p hline_s
      have hfd : fderiv ℝ D (Asymptotics.sliceVec p q₀) =
          fderiv ℝ (fun W => D W - 1) (Asymptotics.sliceVec p q₀) :=
        (hD_diff_at.hasFDerivAt.sub_const (1 : ℝ)).fderiv.symm
      rwa [hfd] at h1
    have hsqrt_d : HasDerivAt (fun s : ℝ => Real.sqrt (D (Asymptotics.sliceVec s q₀)))
        (Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀) /
          (2 * Real.sqrt (D (Asymptotics.sliceVec p q₀)))) p := by
      exact hDs_d.sqrt hD_pos.ne'
    have hprod_d : HasDerivAt (fun s : ℝ => 2 * s * q₀ * Real.sqrt (D (Asymptotics.sliceVec s q₀)))
        (2 * q₀ * Real.sqrt (D (Asymptotics.sliceVec p q₀)) +
         2 * p * q₀ * (Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀) /
           (2 * Real.sqrt (D (Asymptotics.sliceVec p q₀))))) p := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * s * q₀) (2 * q₀) p := by
        have h1 : HasDerivAt (fun s : ℝ => 2 * q₀ * s) (2 * q₀) p := by
          simpa using (hasDerivAt_id' p).const_mul (2 * q₀)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring)
      exact hlin.mul hsqrt_d
    have hpart_eq : WeylMap.partialP 0 (fun u => Asymptotics.areaPol g4 u.1 u.2) (p, q₀) =
        2 * q₀ * Real.sqrt (D (Asymptotics.sliceVec p q₀)) +
        2 * p * q₀ * (Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀) /
          (2 * Real.sqrt (D (Asymptotics.sliceVec p q₀)))) := by
      rw [WeylMap.partialP_congr harea_eq]
      have hdiff_2d : DifferentiableAt ℝ
          (fun u : Plane => 2 * u.1 * u.2 * Real.sqrt (D (Asymptotics.sliceVec u.1 u.2))) (p, q₀) := by
        have hsl : DifferentiableAt ℝ (fun u : Plane => Asymptotics.sliceVec u.1 u.2) (p, q₀) := by
          rw [differentiableAt_pi]; intro i
          fin_cases i
          · exact differentiableAt_fst
          · exact differentiableAt_const 0
          · exact differentiableAt_snd
          · exact differentiableAt_const 0
        have hDcomp : DifferentiableAt ℝ (fun u : Plane => D (Asymptotics.sliceVec u.1 u.2)) (p, q₀) :=
          DifferentiableAt.comp (g := D) (p, q₀) hD_diff_at hsl
        have hsqcomp : DifferentiableAt ℝ (fun u : Plane => Real.sqrt (D (Asymptotics.sliceVec u.1 u.2))) (p, q₀) :=
          (Real.hasDerivAt_sqrt hD_pos.ne').differentiableAt.comp (p, q₀) hDcomp
        exact (((differentiableAt_const (2 : ℝ)).mul differentiableAt_fst).mul differentiableAt_snd).mul hsqcomp
      have hinl : HasDerivAt (fun s : ℝ => ((s, q₀) : Plane)) (dir 0) p := by
        simpa [dir] using hasDerivAt_plane (hasDerivAt_id' p) (hasDerivAt_const p q₀)
      have hcomp := hdiff_2d.hasFDerivAt.comp_hasDerivAt p hinl
      have heq := hcomp.unique hprod_d
      exact heq
    rw [hpart_eq]
    have hsq_lo : 1 / 2 ≤ Real.sqrt (D (Asymptotics.sliceVec p q₀)) := by
      have : (1 / 2 : ℝ) ^ 2 ≤ D (Asymptotics.sliceVec p q₀) := by linarith only [hD_lo]
      have h := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsq_pos : 0 < Real.sqrt (D (Asymptotics.sliceVec p q₀)) := by linarith only [hsq_lo]
    have hp_le : p ≤ Asymptotics.rad2 p q₀ := Asymptotics.le_rad2_left hp.le
    have hterm2 : |2 * p * q₀ * (Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀) /
        (2 * Real.sqrt (D (Asymptotics.sliceVec p q₀))))| ≤ (1 / 4) * q₀ := by
      have hsimp : 2 * p * q₀ * (Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀) /
          (2 * Real.sqrt (D (Asymptotics.sliceVec p q₀)))) =
          q₀ * (p * Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀) /
            Real.sqrt (D (Asymptotics.sliceVec p q₀))) := by field_simp [hsq_pos.ne']
      rw [hsimp, abs_mul, abs_of_pos hq, abs_div, abs_mul, abs_of_pos hp, abs_of_pos hsq_pos]
      have hnum : p * |Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀)| ≤ 1 / 8 := by
        calc p * |Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀)|
            ≤ Asymptotics.rad2 p q₀ * ((1 / 8) / Asymptotics.rad2 p q₀) :=
              mul_le_mul hp_le hD_d_val (abs_nonneg _) hl_pos.le
          _ = 1 / 8 := by field_simp [hl_pos.ne']
      have hdiv : p * |Asymptotics.D4 0 (fun W => D W - 1) (Asymptotics.sliceVec p q₀)| /
          Real.sqrt (D (Asymptotics.sliceVec p q₀)) ≤ 1 / 4 := by
        rw [div_le_iff₀ hsq_pos]
        linarith only [hnum, hsq_lo]
      nlinarith only [hdiv, hq]
    have hterm1 : q₀ ≤ 2 * q₀ * Real.sqrt (D (Asymptotics.sliceVec p q₀)) := by nlinarith only [hq, hsq_lo]
    linarith only [hterm1, (abs_le.mp hterm2).1, hq]
  obtain ⟨R_y, hRy_ge, hdy_pos⟩ := hsym3_bd
  let R_pos : ℝ := max R_y ((4 * C_q) ^ (1 / c1.endCirc.α_circ)) + 1
  have hRpos_ge_Ry : R_y ≤ R_pos := by
    dsimp only [R_pos]; linarith [le_max_left R_y ((4 * C_q) ^ (1 / c1.endCirc.α_circ))]
  have hRpos_ge_R0 : R₀ ≤ R_pos := le_trans hRy_ge hRpos_ge_Ry
  have hRpos_ge1 : 1 ≤ R_pos := le_trans hR₀_ge1 hRpos_ge_R0
  have hRpos_pos : 0 < R_pos := lt_of_lt_of_le zero_lt_one hRpos_ge1
  let Q_end : Set Plane := {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R_pos < Asymptotics.rad2 z.1 z.2}
  have hQ_open : IsOpen Q_end := by
    have hrad_cont : Continuous (fun z : Plane => Asymptotics.rad2 z.1 z.2) :=
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_const hrad_cont))
  have hQ_conn : IsConnected Q_end := isConnected_farQuadrant R_pos hRpos_pos.le
  -- Base 2×2 metric `q_end` on `Q_end`
  let q_end : Plane → WeylMap.BaseMat := fun z =>
    !![Asymptotics.baseQ11 g4 z.1 z.2, Asymptotics.baseQ12 g4 z.1 z.2;
       Asymptotics.baseQ12 g4 z.1 z.2, Asymptotics.baseQ22 g4 z.1 z.2]
  have hq_end_pos : ∀ z ∈ Q_end, WeylMap.IsPosDef2 (q_end z) := by
    intro z hz
    have hl_R0 : R₀ < Asymptotics.rad2 z.1 z.2 := lt_of_le_of_lt hRpos_ge_R0 hz.2.2
    have hl_pos : 0 < Asymptotics.rad2 z.1 z.2 := lt_trans hR₀_pos hl_R0
    have hl_pow : (4 * C_q) ^ (1 / c1.endCirc.α_circ) < Asymptotics.rad2 z.1 z.2 := lt_of_le_of_lt
      (by dsimp only [R_pos]; linarith [le_max_right R_y ((4 * C_q) ^ (1 / c1.endCirc.α_circ))]) hz.2.2
    have hCq_sm : C_q * (Asymptotics.rad2 z.1 z.2) ^ (-c1.endCirc.α_circ) ≤ 1 / 4 := by
      have h1 : 4 * C_q ≤ (Asymptotics.rad2 z.1 z.2) ^ c1.endCirc.α_circ := by
        have hp2 := Real.rpow_le_rpow (by positivity) hl_pow.le hα.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hp2
        exact hp2
      rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos _)]
      linarith only [h1]
    have hZ : Asymptotics.sliceVec z.1 z.2 ∈ Asymptotics.ext4 R₀ := by
      show R₀ < Asymptotics.rad4 (Asymptotics.sliceVec z.1 z.2); rwa [Asymptotics.rad4_sliceVec]
    have hb11 : |Asymptotics.baseQ11 g4 z.1 z.2 - 1| ≤ 1 / 4 := by
      have h := h11_bd (Asymptotics.sliceVec z.1 z.2) hZ
      simp only [Asymptotics.partialIter, List.length_nil, Nat.cast_zero, sub_zero,
        Asymptotics.rad4_sliceVec, Asymptotics.mink5_apply, ite_true, show (1 : Fin 5) ≠ 0 by decide,
        ite_false] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
        (Real.rpow_nonneg hl_pos.le _)).trans hCq_sm)
    have hb22 : |Asymptotics.baseQ22 g4 z.1 z.2 - 1| ≤ 1 / 4 := by
      have h := h22_bd (Asymptotics.sliceVec z.1 z.2) hZ
      simp only [Asymptotics.partialIter, List.length_nil, Nat.cast_zero, sub_zero,
        Asymptotics.rad4_sliceVec, Asymptotics.mink5_apply, ite_true, show (3 : Fin 5) ≠ 0 by decide,
        ite_false] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
        (Real.rpow_nonneg hl_pos.le _)).trans hCq_sm)
    have hb12 : |Asymptotics.baseQ12 g4 z.1 z.2| ≤ 1 / 4 := by
      have h := h12_bd (Asymptotics.sliceVec z.1 z.2) hZ
      simp only [Asymptotics.partialIter, List.length_nil, Nat.cast_zero, sub_zero,
        Asymptotics.rad4_sliceVec, Asymptotics.mink5_apply, show (1 : Fin 5) ≠ 3 by decide,
        ite_false, sub_zero] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
        (Real.rpow_nonneg hl_pos.le _)).trans hCq_sm)
    refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [q_end], ?_, ?_⟩
    · simp only [q_end, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      linarith only [(abs_le.mp hb11).1]
    · rw [Matrix.det_fin_two]
      simp only [q_end, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := (abs_le.mp hb11).1
      have h2 := (abs_le.mp hb22).1
      have h3 := abs_le.mp hb12
      nlinarith only [h1, h2, h3.1, h3.2]
  -- Smoothness of `endCircSlice` on `Q_end`
  have hslice_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (endCircSlice S c1) Q_end := by
    let emb : Plane → Coord5 := fun z => Asymptotics.embed4 (Asymptotics.sliceVec z.1 z.2)
    have hemb_sm : ContDiff ℝ ∞ emb := by
      rw [contDiff_pi]; intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_fst
      · exact contDiff_const
      · exact contDiff_snd
      · exact contDiff_const
    have hmaps : MapsTo emb Q_end (endDomain c1.endCirc.R_circ) := fun z hz => by
      change c1.endCirc.R_circ < spatialRadius (emb z)
      have hrad : spatialRadius (emb z) = Asymptotics.rad2 z.1 z.2 := by
        rw [spatialRadius_eq_asymptotics, Asymptotics.spatialRadius_embed4, Asymptotics.rad4_sliceVec]
      rw [hrad]
      exact lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) hz.2.2
    exact c1.endCirc.endMap_smooth.comp hemb_sm.contMDiff.contMDiffOn hmaps
  have hslice_reg : ∀ z ∈ Q_end, endCircSlice S c1 z ∈ regularExterior S := fun z hz =>
    endCircSlice_mem_regularExterior S c1 hz.1 hz.2.1
      (lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) hz.2.2)
  -- Pull back `dxB₀ = chartSign₀ lc • *_q dyB` along `endCircSlice` at every `z ∈ Q_end`
  let x_pol0 : Plane → ℝ := fun z => xB₀ (c1.proj (endCircSlice S c1 z))
  let y_pol : Plane → ℝ := fun z => Asymptotics.areaPol g4 z.1 z.2
  have hx0_hodge_pm : ∀ z ∈ Q_end,
      (∀ a : Fin 2, WeylMap.partialP a x_pol0 z = WeylMap.hodgeStar q_end y_pol z a) ∨
      (∀ a : Fin 2, WeylMap.partialP a x_pol0 z = -WeylMap.hodgeStar q_end y_pol z a) := by
    intro z hz
    obtain ⟨lc, hlc_mem⟩ := c1.atlas (c1.proj (endCircSlice S c1 z))
    have hsch := schur_pullback_eq S c1 hQ_open hslice_sm hslice_reg lc hz hlc_mem
    -- Compute `mfderiv (endCircSlice S c1) z (planeBasis a)`
    let emb : Plane → Coord5 := fun u => Asymptotics.embed4 (Asymptotics.sliceVec u.1 u.2)
    have hemb_d : ∀ a : Fin 2,
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) emb z (planeBasis a) =
          Pi.single (if a = 0 then (1 : Fin 5) else 3) 1 := by
      intro a
      let L : Plane →L[ℝ] Coord5 :=
        { toLinearMap :=
            { toFun := emb
              map_add' := fun u v => by ext k; fin_cases k <;> simp [emb, Asymptotics.embed4, Asymptotics.sliceVec]
              map_smul' := fun r u => by ext k; fin_cases k <;> simp [emb, Asymptotics.embed4, Asymptotics.sliceVec] }
          cont := continuous_pi fun k => by
            fin_cases k <;>
              first | exact continuous_const | exact continuous_fst | exact continuous_snd }
      have hfd : fderiv ℝ emb z = L := (L.hasFDerivAt (x := z)).fderiv
      rw [mfderiv_eq_fderiv]; change fderiv ℝ emb z (planeBasis a) = _
      rw [hfd]
      ext k; fin_cases a <;> fin_cases k <;> simp [L, emb, Asymptotics.embed4, Asymptotics.sliceVec, planeBasis]
    have hxz_dom : emb z ∈ endDomain c1.endCirc.R_circ := by
      change c1.endCirc.R_circ < spatialRadius (emb z)
      rw [spatialRadius_eq_asymptotics, Asymptotics.spatialRadius_embed4, Asymptotics.rad4_sliceVec]
      exact lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) hz.2.2
    have hslice_deriv : ∀ a : Fin 2,
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (endCircSlice S c1) z (planeBasis a) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z)
            (Pi.single (if a = 0 then (1 : Fin 5) else 3) 1) := by
      intro a
      have hEC_d := (c1.endCirc.endMap_smooth.contMDiffAt
        ((isOpen_endDomain_local c1.endCirc.R_circ).mem_nhds hxz_dom)).mdifferentiableAt (by simp)
      have hemb_sm : ContDiff ℝ ∞ emb := by
        rw [contDiff_pi]; intro k; fin_cases k <;>
          first | exact contDiff_const | exact contDiff_fst | exact contDiff_snd
      have hcomp := mfderiv_comp z hEC_d (hemb_sm.contMDiff.mdifferentiableAt (by simp))
      have hval := DFunLike.congr_fun hcomp (planeBasis a)
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (endCircSlice S c1) z (planeBasis a) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) emb z (planeBasis a)) at hval
      rw [hemb_d a] at hval
      exact hval
    have hg_base : Matrix.of (fun a b : Fin 2 => S.g.form (endCircSlice S c1 z)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (endCircSlice S c1) z (planeBasis a))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (endCircSlice S c1) z (planeBasis b))) = q_end z := by
      ext a b
      simp only [Matrix.of_apply, hslice_deriv]
      fin_cases a <;> fin_cases b
      · rfl
      · rfl
      · exact S.g.symmetric _ _ _
      · rfl
    have hg_mix : Matrix.of (fun (i : Fin 3) (a : Fin 2) => S.g.form (endCircSlice S c1 z)
        (killingVec S i (endCircSlice S c1 z))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (endCircSlice S c1) z (planeBasis a))) = 0 := by
      obtain ⟨hT, hΦ₁, hΦ₂⟩ := equivariant_endMap_killingVec S c1.endCirc.endMap_smooth
        c1.endCirc.endMap_station c1.endCirc.endMap_axial hxz_dom
      have hx1 : (![0, -(emb z) 2, (emb z) 1, 0, 0] : Coord5) = z.1 • Pi.single 2 (1 : ℝ) := by
        ext k; fin_cases k <;> simp [emb, Asymptotics.embed4, Asymptotics.sliceVec]
      have hx2 : (![0, 0, 0, -(emb z) 4, (emb z) 3] : Coord5) = z.2 • Pi.single 4 (1 : ℝ) := by
        ext k; fin_cases k <;> simp [emb, Asymptotics.embed4, Asymptotics.sliceVec]
      rw [hx1, map_smul] at hΦ₁; rw [hx2, map_smul] at hΦ₂
      have hemb_eq : emb z = ![0, z.1, 0, z.2, 0] := by
        ext k; fin_cases k <;> simp [emb, Asymptotics.embed4, Asymptotics.sliceVec]
      have hcirc_emb : ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
          S.g.form (c1.endCirc.endMap (emb z))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single j 1)) = 0 := by
        rw [hemb_eq]
        exact c1.endCirc.endMap_circular z.1 z.2 hz.1.le hz.2.1.le
          (lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) hz.2.2)
      ext i a
      simp only [Matrix.of_apply, Matrix.zero_apply, hslice_deriv]
      fin_cases i <;> fin_cases a
      · change S.g.form (c1.endCirc.endMap (emb z)) (S.T (c1.endCirc.endMap (emb z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single 1 1)) = 0
        rw [hT]; exact hcirc_emb 0 (by decide) 1 (by decide)
      · change S.g.form (c1.endCirc.endMap (emb z)) (S.T (c1.endCirc.endMap (emb z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single 3 1)) = 0
        rw [hT]; exact hcirc_emb 0 (by decide) 3 (by decide)
      · change S.g.form (c1.endCirc.endMap (emb z)) (S.Φ₁ (c1.endCirc.endMap (emb z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single 1 1)) = 0
        rw [hΦ₁, map_smul, _root_.smul_apply, smul_eq_mul, hcirc_emb 2 (by decide) 1 (by decide), mul_zero]
      · change S.g.form (c1.endCirc.endMap (emb z)) (S.Φ₁ (c1.endCirc.endMap (emb z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single 3 1)) = 0
        rw [hΦ₁, map_smul, _root_.smul_apply, smul_eq_mul, hcirc_emb 2 (by decide) 3 (by decide), mul_zero]
      · change S.g.form (c1.endCirc.endMap (emb z)) (S.Φ₂ (c1.endCirc.endMap (emb z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single 1 1)) = 0
        rw [hΦ₂, map_smul, _root_.smul_apply, smul_eq_mul, hcirc_emb 4 (by decide) 1 (by decide), mul_zero]
      · change S.g.form (c1.endCirc.endMap (emb z)) (S.Φ₂ (c1.endCirc.endMap (emb z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c1.endCirc.endMap (emb z) (Pi.single 3 1)) = 0
        rw [hΦ₂, map_smul, _root_.smul_apply, smul_eq_mul, hcirc_emb 4 (by decide) 3 (by decide), mul_zero]
    let φ : Plane → Plane := fun u => lc.chart (c1.proj (endCircSlice S c1 u))
    have hmet : (planeJac φ z)ᵀ * lc.q (φ z) * planeJac φ z = q_end z := by
      have h2 := hsch.2
      dsimp only at h2
      rw [hg_base, hg_mix] at h2
      simpa [φ] using h2
    have hdet_ne : (planeJac φ z).det ≠ 0 := by
      intro h0
      have hd := congrArg Matrix.det hmet
      simp only [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hd
      exact (hq_end_pos z hz).det_ne_zero hd.symm
    have hφ_diff : DifferentiableAt ℝ φ z := hsch.1.differentiableAt (by simp)
    have hφz_tgt : φ z ∈ lc.chart.target := lc.chart.map_source hlc_mem
    have hy1_diff : DifferentiableAt ℝ (fun u => yB S c1 (lc.chart.symm u)) (φ z) :=
      ((yB_comp_chart_symm_smooth S c1 lc).contDiffAt (lc.chart.open_target.mem_nhds hφz_tgt)).differentiableAt (by simp)
    have hx1_diff : DifferentiableAt ℝ (fun u => xB₀ (lc.chart.symm u)) (φ z) := by
      have hsm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u => xB₀ (lc.chart.symm u)) (φ z) :=
        (hxB₀_sm (lc.chart.symm (φ z))).comp (φ z) (contMDiffAt_symm_of_mem_maximalAtlas lc.chart_mem hφz_tgt)
      exact (contMDiffAt_iff_contDiffAt.mp hsm).differentiableAt (by simp)
    have hopen_pre : IsOpen (Q_end ∩ (fun u => c1.proj (endCircSlice S c1 u)) ⁻¹' lc.chart.source) := by
      have hcont : ContinuousOn (fun u => c1.proj (endCircSlice S c1 u)) Q_end :=
        (c1.proj_smooth.comp hslice_sm hslice_reg).continuousOn
      exact hcont.isOpen_inter_preimage hQ_open lc.chart.open_source
    have hy2_eq : y_pol =ᶠ[𝓝 z] (fun u => yB S c1 (lc.chart.symm (φ u))) := by
      filter_upwards [hopen_pre.mem_nhds ⟨hz, hlc_mem⟩] with u ⟨huQ, hu_src⟩
      simp only [φ, lc.chart.left_inv hu_src, y_pol]
      exact (endCircSlice_yB S c1 huQ.1 huQ.2.1 (lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) huQ.2.2)).symm
    have hx2_eq : x_pol0 =ᶠ[𝓝 z] (fun u => xB₀ (lc.chart.symm (φ u))) := by
      filter_upwards [hopen_pre.mem_nhds ⟨hz, hlc_mem⟩] with u ⟨_, hu_src⟩
      simp only [φ, lc.chart.left_inv hu_src, x_pol0]
    have hpb := hodgeStar_pullback_eq (lc.q_pos (φ z) hφz_tgt) hmet hdet_ne hφ_diff hy1_diff hx1_diff
      hy2_eq hx2_eq (hxB₀_hodge lc (φ z) hφz_tgt)
    rcases hsign₀_pm lc with hsp | hsm_s <;> by_cases hdp : 0 < (planeJac φ z).det
    · exact Or.inl fun a => by simpa [hsp, hdp] using hpb a
    · exact Or.inr fun a => by simpa [hsp, hdp] using hpb a
    · exact Or.inr fun a => by simpa [hsm_s, hdp] using hpb a
    · exact Or.inl fun a => by simpa [hsm_s, hdp] using hpb a
  -- Continuity of `partialP a x_pol0` and `hodgeStar q_end y_pol` on `Q_end`
  have hx0_sm : ContDiffOn ℝ ∞ x_pol0 Q_end := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ x_pol0 Q_end :=
      hxB₀_sm.comp_contMDiffOn (c1.proj_smooth.comp hslice_sm hslice_reg)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hy_sm : ContDiffOn ℝ ∞ y_pol Q_end := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun z => yB S c1 (c1.proj (endCircSlice S c1 z))) Q_end :=
      (yB_smooth S c1).comp_contMDiffOn (c1.proj_smooth.comp hslice_sm hslice_reg)
    have h2 : ContDiffOn ℝ ∞ (fun z => yB S c1 (c1.proj (endCircSlice S c1 z))) Q_end :=
      contMDiffOn_iff_contDiffOn.mp h1
    exact h2.congr fun z hz =>
      (endCircSlice_yB S c1 hz.1 hz.2.1 (lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) hz.2.2)).symm
  have hq_end_sm : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun z => q_end z a b) Q_end := by
    intro a b
    let emb : Plane → Coord5 := fun z => Asymptotics.embed4 (Asymptotics.sliceVec z.1 z.2)
    have hemb_sm : ContDiff ℝ ∞ emb := by
      rw [contDiff_pi]; intro k; fin_cases k <;>
        first | exact contDiff_const | exact contDiff_fst | exact contDiff_snd
    have hmaps : MapsTo emb Q_end (endDomain c1.endCirc.R_circ) := fun z hz => by
      change c1.endCirc.R_circ < spatialRadius (emb z)
      rw [spatialRadius_eq_asymptotics, Asymptotics.spatialRadius_embed4, Asymptotics.rad4_sliceVec]
      exact lt_of_le_of_lt (le_trans hR₀_ge hRpos_ge_R0) hz.2.2
    fin_cases a <;> fin_cases b
    · exact (endCircMetric5_smooth S c1 1 1).comp hemb_sm.contDiffOn hmaps
    · exact (endCircMetric5_smooth S c1 1 3).comp hemb_sm.contDiffOn hmaps
    · exact (endCircMetric5_smooth S c1 1 3).comp hemb_sm.contDiffOn hmaps
    · exact (endCircMetric5_smooth S c1 3 3).comp hemb_sm.contDiffOn hmaps
  have hdx0_cont : ∀ a : Fin 2, ContinuousOn (fun z => WeylMap.partialP a x_pol0 z) Q_end := fun a => by
    intro z hz
    have hfd := ((hx0_sm.contDiffAt (hQ_open.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).continuousAt
    exact (hfd.clm_apply continuousAt_const).continuousWithinAt
  have hhs_cont : ∀ a : Fin 2, ContinuousOn (fun z => WeylMap.hodgeStar q_end y_pol z a) Q_end := fun a => by
    intro z hz
    have hdy_c : ∀ b : Fin 2, ContinuousAt (fun u => WeylMap.partialP b y_pol u) z := fun b =>
      (((hy_sm.contDiffAt (hQ_open.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
    have hq_at : ∀ i j : Fin 2, ContDiffAt ℝ ∞ (fun u => q_end u i j) z :=
      fun i j => (hq_end_sm i j).contDiffAt (hQ_open.mem_nhds hz)
    have hdet_c : ContinuousAt (fun u => (q_end u).det) z := by
      simp_rw [Matrix.det_fin_two]
      exact ((hq_at 0 0).continuousAt.mul (hq_at 1 1).continuousAt).sub
        ((hq_at 0 1).continuousAt.mul (hq_at 1 0).continuousAt)
    have hsq_c : ContinuousAt (fun u => Real.sqrt (q_end u).det) z := Real.continuous_sqrt.continuousAt.comp hdet_c
    have hdet_ne : (q_end z).det ≠ 0 := (hq_end_pos z hz).det_ne_zero
    have hinv_c : ∀ i j : Fin 2, ContinuousAt (fun u => (q_end u)⁻¹ i j) z := by
      intro i j
      have hev : (fun u => (q_end u)⁻¹ i j) =ᶠ[𝓝 z]
          fun u => (q_end u).adjugate i j / (q_end u).det := by
        filter_upwards [hQ_open.mem_nhds hz] with u _
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', inv_mul_eq_div]
      refine ContinuousAt.congr ?_ hev.symm
      have hadj_c : ContinuousAt (fun u => (q_end u).adjugate i j) z := by
        fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
          Matrix.cons_val']
        · exact (hq_at 1 1).continuousAt
        · exact (hq_at 0 1).continuousAt.neg
        · exact (hq_at 1 0).continuousAt.neg
        · exact (hq_at 0 0).continuousAt
      exact hadj_c.div hdet_c hdet_ne
    fin_cases a
    · exact (hsq_c.neg.mul (((hinv_c 1 0).mul (hdy_c 0)).add ((hinv_c 1 1).mul (hdy_c 1)))).continuousWithinAt
    · exact (hsq_c.mul (((hinv_c 0 0).mul (hdy_c 0)).add ((hinv_c 0 1).mul (hdy_c 1)))).continuousWithinAt
  -- Use connectedness of `Q_end` and nonvanishing of `hodgeStar q_end y_pol` on `Q_end` to fix one global sign `σ₀ ∈ {±1}`
  have hhs_ne : ∀ z ∈ Q_end, ∃ a : Fin 2, WeylMap.hodgeStar q_end y_pol z a ≠ 0 := by
    intro z hz
    by_contra h0
    push Not at h0
    have hq_pos := hq_end_pos z hz
    have hsq_ne : Real.sqrt (q_end z).det ≠ 0 := (Real.sqrt_pos.mpr hq_pos.det_pos).ne'
    have hinv_v0 : (q_end z)⁻¹ *ᵥ ![WeylMap.partialP 0 y_pol z, WeylMap.partialP 1 y_pol z] = 0 := by
      ext i; fin_cases i
      · have h1 := h0 1
        simp only [WeylMap.hodgeStar, mul_eq_zero, hsq_ne, false_or] at h1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
      · have h1 := h0 0
        simp only [WeylMap.hodgeStar, neg_mul, neg_eq_zero, mul_eq_zero, hsq_ne, false_or] at h1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hv0 : (![WeylMap.partialP 0 y_pol z, WeylMap.partialP 1 y_pol z] : Fin 2 → ℝ) = 0 := by
      have hmul := congrArg ((q_end z) *ᵥ ·) hinv_v0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq_pos.det_ne_zero),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have hdy0 : WeylMap.partialP 0 y_pol z = 0 := congrFun hv0 0
    have hpos := hdy_pos z.1 z.2 hz.1 hz.2.1 (lt_of_le_of_lt hRpos_ge_Ry hz.2.2)
    linarith only [hdy0, hpos]
  let S_pos : Set Plane := {z ∈ Q_end | ∀ a : Fin 2, WeylMap.partialP a x_pol0 z = WeylMap.hodgeStar q_end y_pol z a}
  let S_neg : Set Plane := {z ∈ Q_end | ∀ a : Fin 2, WeylMap.partialP a x_pol0 z = -WeylMap.hodgeStar q_end y_pol z a}
  have hS_disj : Disjoint S_pos S_neg := by
    rw [Set.disjoint_left]
    intro z hzp hzn
    obtain ⟨a, ha⟩ := hhs_ne z hzp.1
    have h1 := hzp.2 a
    have h2 := hzn.2 a
    apply ha; linarith only [h1, h2]
  have hS_open_pos : IsOpen S_pos := by
    rw [isOpen_iff_mem_nhds]
    intro z hzp
    obtain ⟨a, ha⟩ := hhs_ne z hzp.1
    have hcont_sum : ContinuousAt (fun u => WeylMap.partialP a x_pol0 u + WeylMap.hodgeStar q_end y_pol u a) z :=
      ((hdx0_cont a).continuousAt (hQ_open.mem_nhds hzp.1)).add
        ((hhs_cont a).continuousAt (hQ_open.mem_nhds hzp.1))
    have hne_sum : WeylMap.partialP a x_pol0 z + WeylMap.hodgeStar q_end y_pol z a ≠ 0 := by
      rw [hzp.2 a]; intro h; apply ha; linarith
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_nhds_iff.mp (hcont_sum.eventually_ne hne_sum)
    refine Filter.mem_of_superset ((hQ_open.inter hV_open).mem_nhds ⟨hzp.1, hzV⟩) fun u ⟨huQ, huV⟩ => ?_
    rcases hx0_hodge_pm u huQ with hp_u | hn_u
    · exact ⟨huQ, hp_u⟩
    · exfalso
      have hsum0 : WeylMap.partialP a x_pol0 u + WeylMap.hodgeStar q_end y_pol u a = 0 := by
        rw [hn_u a]; ring
      exact hV_sub huV hsum0
  have hS_open_neg : IsOpen S_neg := by
    rw [isOpen_iff_mem_nhds]
    intro z hzn
    obtain ⟨a, ha⟩ := hhs_ne z hzn.1
    have hcont_diff : ContinuousAt (fun u => WeylMap.partialP a x_pol0 u - WeylMap.hodgeStar q_end y_pol u a) z :=
      ((hdx0_cont a).continuousAt (hQ_open.mem_nhds hzn.1)).sub
        ((hhs_cont a).continuousAt (hQ_open.mem_nhds hzn.1))
    have hne_diff : WeylMap.partialP a x_pol0 z - WeylMap.hodgeStar q_end y_pol z a ≠ 0 := by
      rw [hzn.2 a]; intro h; apply ha; linarith
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_nhds_iff.mp (hcont_diff.eventually_ne hne_diff)
    refine Filter.mem_of_superset ((hQ_open.inter hV_open).mem_nhds ⟨hzn.1, hzV⟩) fun u ⟨huQ, huV⟩ => ?_
    rcases hx0_hodge_pm u huQ with hp_u | hn_u
    · exfalso
      have h0 : WeylMap.partialP a x_pol0 u - WeylMap.hodgeStar q_end y_pol u a = 0 := by rw [hp_u a]; ring
      exact hV_sub huV h0
    · exact ⟨huQ, hn_u⟩
  have hQ_eq : Q_end ⊆ S_pos ∪ S_neg := fun z hz =>
    (hx0_hodge_pm z hz).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)
  have hglobal_sign : ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧
      ∀ z ∈ Q_end, ∀ a : Fin 2, WeylMap.partialP a x_pol0 z = σ₀ * WeylMap.hodgeStar q_end y_pol z a := by
    by_cases hne_pos : (Q_end ∩ S_pos).Nonempty
    · refine ⟨1, Or.inl rfl, fun z hz a => ?_⟩
      have hne_neg : ¬ (Q_end ∩ S_neg).Nonempty := by
        intro hne_neg
        have hnot := hQ_conn.isPreconnected S_pos S_neg hS_open_pos hS_open_neg hQ_eq hne_pos hne_neg
        obtain ⟨u, _, hup, hun⟩ := hnot
        exact Set.disjoint_left.mp hS_disj hup hun
      rcases hx0_hodge_pm z hz with hp | hn
      · simpa using hp a
      · exact (hne_neg ⟨z, hz, hz, hn⟩).elim
    · refine ⟨-1, Or.inr rfl, fun z hz a => ?_⟩
      rcases hx0_hodge_pm z hz with hp | hn
      · exact (hne_pos ⟨z, hz, hz, hp⟩).elim
      · simpa using hn a
  obtain ⟨σ₀, hσ₀_pm, hσ₀_eq⟩ := hglobal_sign
  let xB : c1.B_reg → ℝ := fun b => σ₀ * xB₀ b
  let chartSign : LocalCircularChart S c1.B_reg c1.proj → ℝ := fun lc => σ₀ * chartSign₀ lc
  have hxB_sm : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ xB :=
    (contDiff_const.mul contDiff_id).contMDiff.comp hxB₀_sm
  have hsign_pm : ∀ lc, chartSign lc = 1 ∨ chartSign lc = -1 := fun lc => by
    rcases hσ₀_pm with rfl | rfl <;> rcases hsign₀_pm lc with h | h <;> simp [chartSign, h]
  have hxB_hodge : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (z : Plane), z ∈ lc.chart.target →
      ∀ a : Fin 2, WeylMap.partialP a (fun u => xB (lc.chart.symm u)) z =
        chartSign lc * WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) z a := by
    intro lc z hz a
    have hdiff : DifferentiableAt ℝ (fun u => xB₀ (lc.chart.symm u)) z := by
      have hsm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u => xB₀ (lc.chart.symm u)) z :=
        (hxB₀_sm (lc.chart.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas lc.chart_mem hz)
      exact (contMDiffAt_iff_contDiffAt.mp hsm).differentiableAt (by simp)
    change WeylMap.partialP a (fun u => σ₀ * xB₀ (lc.chart.symm u)) z = _
    rw [WeylMap.partialP_const_mul a σ₀ hdiff, hxB₀_hodge lc z hz a]
    simp only [chartSign]; ring
  -- Now discharge `Asymptotics.doubledCoordHyp_of_decay` on `R_pos`!
  let x_pol : ℝ → ℝ → ℝ := fun p q₀ => xB (c1.proj (endCircSlice S c1 (p, q₀)))
  have hx_eq_scale : ∀ z : Plane, x_pol z.1 z.2 = σ₀ * x_pol0 z := fun _ => rfl
  have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀_pm with rfl | rfl <;> norm_num
  have hx_hodge_pos : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_pos < Asymptotics.rad2 p q₀ →
      ∀ a : Fin 2, WeylMap.partialP a (fun u => x_pol u.1 u.2) (p, q₀) =
        WeylMap.hodgeStar q_end y_pol (p, q₀) a := by
    intro p q₀ hp hq hl a
    have hz : (p, q₀) ∈ Q_end := ⟨hp, hq, hl⟩
    have hdiff : DifferentiableAt ℝ x_pol0 (p, q₀) :=
      (hx0_sm.contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by simp)
    change WeylMap.partialP a (fun u => σ₀ * x_pol0 u) (p, q₀) = _
    rw [WeylMap.partialP_const_mul a σ₀ hdiff, hσ₀_eq (p, q₀) hz a, ← mul_assoc, hσ₀_sq, one_mul]
  have hderiv_p : ∀ (f : Plane → ℝ) (p q₀ : ℝ), DifferentiableAt ℝ f (p, q₀) →
      HasDerivAt (fun s => f (s, q₀)) (WeylMap.partialP 0 f (p, q₀)) p := fun f p q₀ hf => by
    have hinl : HasDerivAt (fun s : ℝ => ((s, q₀) : Plane)) (dir 0) p := by
      simpa [dir] using hasDerivAt_plane (hasDerivAt_id' p) (hasDerivAt_const p q₀)
    exact hf.hasFDerivAt.comp_hasDerivAt p hinl
  have hderiv_q : ∀ (f : Plane → ℝ) (p q₀ : ℝ), DifferentiableAt ℝ f (p, q₀) →
      HasDerivAt (fun t => f (p, t)) (WeylMap.partialP 1 f (p, q₀)) q₀ := fun f p q₀ hf => by
    have hinr : HasDerivAt (fun t : ℝ => ((p, t) : Plane)) (dir 1) q₀ := by
      simpa [dir] using hasDerivAt_plane (hasDerivAt_const q₀ p) (hasDerivAt_id' q₀)
    exact hf.hasFDerivAt.comp_hasDerivAt q₀ hinr
  have hx_dp : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_pos < Asymptotics.rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(Asymptotics.baseQ11 g4 p q₀ * deriv (fun t => Asymptotics.areaPol g4 p t) q₀ -
           Asymptotics.baseQ12 g4 p q₀ * deriv (fun s => Asymptotics.areaPol g4 s q₀) p) /
          Real.sqrt (Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ -
            (Asymptotics.baseQ12 g4 p q₀) ^ 2)) p := by
    intro p q₀ hp hq hl
    have hz : (p, q₀) ∈ Q_end := ⟨hp, hq, hl⟩
    have hxdiff : DifferentiableAt ℝ (fun u : Plane => x_pol u.1 u.2) (p, q₀) :=
      ((contDiffOn_const.mul hx0_sm).contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by simp)
    have hydiff : DifferentiableAt ℝ y_pol (p, q₀) :=
      (hy_sm.contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by simp)
    have hd_x := hderiv_p (fun u => x_pol u.1 u.2) p q₀ hxdiff
    have hd_yp : deriv (fun s => Asymptotics.areaPol g4 s q₀) p = WeylMap.partialP 0 y_pol (p, q₀) :=
      (hderiv_p y_pol p q₀ hydiff).deriv
    have hd_yq : deriv (fun t => Asymptotics.areaPol g4 p t) q₀ = WeylMap.partialP 1 y_pol (p, q₀) :=
      (hderiv_q y_pol p q₀ hydiff).deriv
    rw [hd_yp, hd_yq]
    convert hd_x using 1
    rw [hx_hodge_pos p q₀ hp hq hl 0, WeylMap.hodgeStar]
    have hqp := hq_end_pos (p, q₀) hz
    rw [hqp.inv_entry_10, hqp.inv_entry_11]
    have hdet_eq : (q_end (p, q₀)).det =
        Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ - (Asymptotics.baseQ12 g4 p q₀) ^ 2 := by
      rw [Matrix.det_fin_two]; simp [q_end, sq]
    set d := (q_end (p, q₀)).det
    have hdet_pos : 0 < d := hqp.det_pos
    have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdet_pos
    have hsq_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdet_pos.le
    have hq00 : q_end (p, q₀) 0 0 = Asymptotics.baseQ11 g4 p q₀ := rfl
    have hq01 : q_end (p, q₀) 0 1 = Asymptotics.baseQ12 g4 p q₀ := rfl
    rw [← hdet_eq, hq00, hq01]
    field_simp [hsq_pos.ne', hdet_pos.ne']
    rw [hsq_sq]; ring
  have hx_dq : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_pos < Asymptotics.rad2 p q₀ →
      HasDerivAt (fun t => x_pol p t)
        ((Asymptotics.baseQ22 g4 p q₀ * deriv (fun s => Asymptotics.areaPol g4 s q₀) p -
          Asymptotics.baseQ12 g4 p q₀ * deriv (fun t => Asymptotics.areaPol g4 p t) q₀) /
          Real.sqrt (Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ -
            (Asymptotics.baseQ12 g4 p q₀) ^ 2)) q₀ := by
    intro p q₀ hp hq hl
    have hz : (p, q₀) ∈ Q_end := ⟨hp, hq, hl⟩
    have hxdiff : DifferentiableAt ℝ (fun u : Plane => x_pol u.1 u.2) (p, q₀) :=
      ((contDiffOn_const.mul hx0_sm).contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by simp)
    have hydiff : DifferentiableAt ℝ y_pol (p, q₀) :=
      (hy_sm.contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by simp)
    have hd_x := hderiv_q (fun u => x_pol u.1 u.2) p q₀ hxdiff
    have hd_yp : deriv (fun s => Asymptotics.areaPol g4 s q₀) p = WeylMap.partialP 0 y_pol (p, q₀) :=
      (hderiv_p y_pol p q₀ hydiff).deriv
    have hd_yq : deriv (fun t => Asymptotics.areaPol g4 p t) q₀ = WeylMap.partialP 1 y_pol (p, q₀) :=
      (hderiv_q y_pol p q₀ hydiff).deriv
    rw [hd_yp, hd_yq]
    convert hd_x using 1
    rw [hx_hodge_pos p q₀ hp hq hl 1, WeylMap.hodgeStar]
    have hqp := hq_end_pos (p, q₀) hz
    rw [hqp.inv_entry_00, hqp.inv_entry_01]
    have hdet_eq : (q_end (p, q₀)).det =
        Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ - (Asymptotics.baseQ12 g4 p q₀) ^ 2 := by
      rw [Matrix.det_fin_two]; simp [q_end, sq]
    set d := (q_end (p, q₀)).det
    have hdet_pos : 0 < d := hqp.det_pos
    have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdet_pos
    have hsq_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdet_pos.le
    have hq11 : q_end (p, q₀) 1 1 = Asymptotics.baseQ22 g4 p q₀ := rfl
    have hq01 : q_end (p, q₀) 0 1 = Asymptotics.baseQ12 g4 p q₀ := rfl
    rw [← hdet_eq, hq11, hq01]
    field_simp [hsq_pos.ne', hdet_pos.ne']
    rw [hsq_sq]; ring
  obtain ⟨R₁, hR₁_ge, H, hHy, hHx, hF_diff⟩ := Asymptotics.doubledCoordHyp_of_decay
    hRpos_ge1 hα (fun i j => (hdec i j).mono_R hRpos_ge_R0)
    (fun θ₁ θ₂ Z hZ => hinv θ₁ θ₂ Z (lt_of_le_of_lt hRpos_ge_R0 hZ))
    hx_dp hx_dq
  refine ⟨{
    xB := xB
    chartSign := chartSign
    xB_smooth := hxB_sm
    chartSign_pm := hsign_pm
    xB_hodge := hxB_hodge
    R_asymp := R₁
    R_asymp_ge := le_trans hRpos_ge_R0 hR₁_ge
    H := H
    H_y := hHy
    H_x := hHx
    H_fderiv := fun p q₀ hp hq hl => by
      have h := hF_diff p q₀ hp hq hl
      rw [← hHy, ← hHx] at h
      exact h }⟩

/-! ## 4. Global Weyl Map on `c1.B_reg`, Far-Field Growth, Properness, and Unique Far Preimage -/

/-- The Weyl map `F_B(b) = (yB(b), xB(b))` into the open half-plane `HalfPlane`. -/
def weylMapB {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) (b : c1.B_reg) : WeylMap.HalfPlane :=
  ⟨(yB S c1 b, nhc.xB b), yB_pos S c1 b⟩

theorem weylMapB_continuous {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) : Continuous (weylMapB nhc) :=
  Continuous.subtype_mk ((yB_smooth S c1).continuous.prodMk nhc.xB_smooth.continuous) _

/-- Express `c1.proj (S.endChart x)` as `c1.proj (endCircSlice S c1 (p, q₀))` for any regular
point `S.endChart x` with `c1.endCirc.R_circ < spatialRadius x`. -/
theorem endChart_proj_eq_endCircSlice (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {x : Coord5} (hx : c1.endCirc.R_circ < spatialRadius x)
    (hreg : S.endChart x ∈ regularExterior S) :
    let p := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    let q₀ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
    0 < p ∧ 0 < q₀ ∧ Asymptotics.rad2 p q₀ = spatialRadius x ∧
    c1.proj (S.endChart x) = c1.proj (endCircSlice S c1 (p, q₀)) := by
  intro p q₀
  have hp_pos : 0 < p := by
    apply Real.sqrt_pos.mpr
    by_contra hle
    have h12 : x 1 = 0 ∧ x 2 = 0 := by
      have hsq : x 1 ^ 2 + x 2 ^ 2 ≤ 0 := not_lt.mp hle
      exact ⟨by nlinarith only [hsq, sq_nonneg (x 1), sq_nonneg (x 2)],
        by nlinarith only [hsq, sq_nonneg (x 1), sq_nonneg (x 2)]⟩
    have hx_end : x ∈ endDomain S.R_end := lt_of_le_of_lt c1.endCirc.R_circ_ge hx
    obtain ⟨_, hΦ₁, _⟩ := equivariant_endMap_killingVec S S.endChart_smooth
      S.endChart_station S.endChart_axial hx_end
    have hv0 : (![0, -x 2, x 1, 0, 0] : Coord5) = 0 := by
      ext k; fin_cases k <;> simp [h12.1, h12.2]
    rw [hv0, map_zero] at hΦ₁
    have hc := hreg.2 ![1, 0] (by simp [hΦ₁])
    have := congrFun hc 0; norm_num at this
  have hq_pos : 0 < q₀ := by
    apply Real.sqrt_pos.mpr
    by_contra hle
    have h34 : x 3 = 0 ∧ x 4 = 0 := by
      have hsq : x 3 ^ 2 + x 4 ^ 2 ≤ 0 := not_lt.mp hle
      exact ⟨by nlinarith only [hsq, sq_nonneg (x 3), sq_nonneg (x 4)],
        by nlinarith only [hsq, sq_nonneg (x 3), sq_nonneg (x 4)]⟩
    have hx_end : x ∈ endDomain S.R_end := lt_of_le_of_lt c1.endCirc.R_circ_ge hx
    obtain ⟨_, _, hΦ₂⟩ := equivariant_endMap_killingVec S S.endChart_smooth
      S.endChart_station S.endChart_axial hx_end
    have hv0 : (![0, 0, 0, -x 4, x 3] : Coord5) = 0 := by
      ext k; fin_cases k <;> simp [h34.1, h34.2]
    rw [hv0, map_zero] at hΦ₂
    have hc := hreg.2 ![0, 1] (by simp [hΦ₂])
    have := congrFun hc 1; norm_num at this
  have hrad : Asymptotics.rad2 p q₀ = spatialRadius x := by
    unfold Asymptotics.rad2 spatialRadius
    dsimp only [p, q₀]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    congr 1; ring
  -- Rotate `timeShift5 (-x 0) x` into the slice `![0, p, 0, q₀, 0]`
  have hpolar : ∀ a b : ℝ, 0 < Real.sqrt (a ^ 2 + b ^ 2) →
      ∃ θ : ℝ, Real.cos θ * a - Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
        Real.sin θ * a + Real.cos θ * b = 0 := by
    intro a b hr
    set R := Real.sqrt (a ^ 2 + b ^ 2)
    have hRsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    let c := a / R; let s := -b / R
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      simp only [c, s]; field_simp [hr.ne']; linarith only [hRsq]
    have hc_le : |c| ≤ 1 := by
      have : c ^ 2 ≤ 1 := by nlinarith only [hcs, sq_nonneg s]
      rw [← sq_abs] at this; nlinarith only [this, abs_nonneg c]
    let θ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hcos : Real.cos θ = c := by
      dsimp only [θ]; split_ifs
      · exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    have hsin : Real.sin θ = s := by
      have hs_sq : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
      have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith only [hcs]
      dsimp only [θ]; split_ifs with hs
      · rw [hs_sq, h1mc, Real.sqrt_sq hs]
      · rw [Real.sin_neg, hs_sq, h1mc, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hs), neg_neg]
    refine ⟨θ, ?_, ?_⟩
    · rw [hcos, hsin]; simp only [c, s]; field_simp [hr.ne']; linarith only [hRsq]
    · rw [hcos, hsin]; simp only [c, s]; field_simp [hr.ne']; ring
  obtain ⟨θ₁, hθ₁a, hθ₁b⟩ := hpolar (x 1) (x 2) hp_pos
  obtain ⟨θ₂, hθ₂a, hθ₂b⟩ := hpolar (x 3) (x 4) hq_pos
  have hrot_eq : axialRot5 θ₁ θ₂ (timeShift5 (-x 0) x) =
      Asymptotics.embed4 (Asymptotics.sliceVec p q₀) := by
    ext k; fin_cases k <;> simp [axialRot5, timeShift5, Asymptotics.embed4,
      Asymptotics.sliceVec, hθ₁a, hθ₁b, hθ₂a, hθ₂b, p, q₀]
  obtain ⟨s₀, α₁, α₂, horb⟩ := c1.endCirc.endMap_same_orbit x hx
  have hts_dom : c1.endCirc.R_circ < spatialRadius (timeShift5 (-x 0) x) := by
    rwa [spatialRadius_timeShift5]
  have hec_mem_reg : c1.endCirc.endMap x ∈ regularExterior S := by
    rw [horb]; exact regularExterior_station S s₀ (regularExterior_axial S α₁ α₂ hreg)
  have hproj_eq : c1.proj (S.endChart x) = c1.proj (endCircSlice S c1 (p, q₀)) := by
    have h1 : c1.proj (c1.endCirc.endMap x) = c1.proj (S.endChart x) := by
      rw [horb, c1.proj_station s₀ _ (regularExterior_axial S α₁ α₂ hreg),
        c1.proj_axial α₁ α₂ _ hreg]
    have h2 : endCircSlice S c1 (p, q₀) =
        S.axialFlow θ₁ θ₂ (S.stationFlow (-x 0) (c1.endCirc.endMap x)) := by
      unfold endCircSlice
      rw [← hrot_eq, c1.endCirc.endMap_axial θ₁ θ₂ _ hts_dom, c1.endCirc.endMap_station (-x 0) x hx]
    rw [← h1, h2, c1.proj_axial θ₁ θ₂ _ (regularExterior_station S (-x 0) hec_mem_reg),
      c1.proj_station (-x 0) _ hec_mem_reg]
  exact ⟨hp_pos, hq_pos, hrad, hproj_eq⟩

/-- Far-field radial growth lower bound `rad 0 (F_B(proj (endChart x))) ≥ (spatialRadius x)² / 2`
for all sufficiently far regular points in `S.endChart`. -/
theorem weylMapB_far_rad_ge {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) :
    ∃ R_far : ℝ, max nhc.R_asymp S.R_end ≤ R_far ∧
      ∀ x : Coord5, R_far < spatialRadius x → S.endChart x ∈ regularExterior S →
        (spatialRadius x) ^ 2 / 2 ≤ rad 0 (weylMapB nhc (c1.proj (S.endChart x))).1 := by
  obtain ⟨R₁, hR₁_ge, _, _, C₂, hC₂_nn, hjac⟩ := nhc.H.jacobian_and_coord_asymptotic
  let α := c1.endCirc.α_circ
  let γ := min α (1 / 2)
  have hα : 0 < α := c1.endCirc.α_circ_pos
  have hγ_pos : 0 < γ := lt_min hα (by norm_num)
  have hγ_le_α : γ ≤ α := min_le_left _ _
  let K : ℝ := max (nhc.H.C + C₂) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_far : ℝ := max (max R₁ S.R_end) ((4 * K) ^ (1 / γ)) + 1
  have hRfar_ge_R1 : R₁ ≤ R_far := by
    dsimp only [R_far]; linarith [le_trans (le_max_left R₁ S.R_end) (le_max_left _ ((4 * K) ^ (1 / γ)))]
  have hRfar_ge_asymp : nhc.R_asymp ≤ R_far := le_trans hR₁_ge hRfar_ge_R1
  have hRfar_ge_end : S.R_end ≤ R_far := by
    dsimp only [R_far]; linarith [le_trans (le_max_right R₁ S.R_end) (le_max_left _ ((4 * K) ^ (1 / γ)))]
  refine ⟨R_far, max_le hRfar_ge_asymp hRfar_ge_end, fun x hx hreg => ?_⟩
  have hx_circ : c1.endCirc.R_circ < spatialRadius x :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans nhc.R_asymp_ge hRfar_ge_asymp)) hx
  obtain ⟨hp, hq, hrad, hproj⟩ := endChart_proj_eq_endCircSlice S c1 hx_circ hreg
  set p := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  set q₀ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
  set l := Asymptotics.rad2 p q₀
  have hl_Rfar : R_far < l := by rwa [hrad]
  have hl_R1 : R₁ < l := lt_of_le_of_lt hRfar_ge_R1 hl_Rfar
  have hl_asymp : nhc.R_asymp < l := lt_of_le_of_lt hR₁_ge hl_R1
  have hl_ge1 : 1 ≤ l := le_trans (le_trans (le_max_right _ _) nhc.R_asymp_ge) hl_asymp.le
  have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl_ge1
  have hl_pow : (4 * K) ^ (1 / γ) < l := lt_of_le_of_lt
    (by dsimp only [R_far]; linarith [le_max_right (max R₁ S.R_end) ((4 * K) ^ (1 / γ))]) hl_Rfar
  have hK_sm : K * l ^ (-γ) ≤ 1 / 4 := by
    have h1 : 4 * K ≤ l ^ γ := by
      have hp2 := Real.rpow_le_rpow (by positivity) hl_pow.le hγ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hp2
      exact hp2
    rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos _)]
    linarith only [h1]
  have hl_circ : c1.endCirc.R_circ < Asymptotics.rad2 p q₀ := by
    change c1.endCirc.R_circ < l; rwa [hrad]
  have hy_eq : yB S c1 (c1.proj (S.endChart x)) = nhc.H.y p q₀ := by
    rw [hproj, endCircSlice_yB S c1 hp hq hl_circ, nhc.H_y]
  have hx_eq : nhc.xB (c1.proj (S.endChart x)) = nhc.H.x p q₀ := by
    rw [hproj, nhc.H_x]
  have hye := nhc.H.y_eq p q₀ hp hq hl_asymp
  have hrb := nhc.H.r_bd p q₀ hp hq hl_asymp
  have hxb := (hjac p q₀ hp hq hl_R1).2.2.2.2.2.2.1
  have h2pq_le : 2 * p * q₀ ≤ l ^ 2 := by
    have hsq : l ^ 2 = p ^ 2 + q₀ ^ 2 := Asymptotics.rad2_sq p q₀
    nlinarith only [hsq, sq_nonneg (p - q₀)]
  have hy_diff : |nhc.H.y p q₀ - 2 * p * q₀| ≤ nhc.H.C * l ^ (2 - γ) := by
    have hsp : nhc.H.y p q₀ - 2 * p * q₀ = 2 * p * q₀ * nhc.H.r p q₀ := by rw [hye]; ring
    rw [hsp, abs_mul, abs_of_pos (by positivity : 0 < 2 * p * q₀)]
    have hrp : l ^ (-α) ≤ l ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hγ_le_α)
    have hpow2 : l ^ 2 * l ^ (-γ) = l ^ (2 - γ) := by
      rw [show (2 - γ : ℝ) = (2 : ℝ) + (-γ) by ring, Real.rpow_add hl_pos, Real.rpow_two]
    calc 2 * p * q₀ * |nhc.H.r p q₀|
        ≤ l ^ 2 * (nhc.H.C * l ^ (-γ)) :=
          mul_le_mul h2pq_le (hrb.trans (mul_le_mul_of_nonneg_left hrp nhc.H.hC))
            (abs_nonneg _) (sq_nonneg l)
      _ = nhc.H.C * (l ^ 2 * l ^ (-γ)) := by ring
      _ = nhc.H.C * l ^ (2 - γ) := by rw [hpow2]
  have herr_sum : |nhc.H.y p q₀ - 2 * p * q₀| + |nhc.H.x p q₀ - (q₀ ^ 2 - p ^ 2)| ≤ l ^ 2 / 4 := by
    have hpow2 : l ^ (2 - γ) = l ^ 2 * l ^ (-γ) := by
      rw [show (2 - γ : ℝ) = (2 : ℝ) + (-γ) by ring, Real.rpow_add hl_pos, Real.rpow_two]
    calc |nhc.H.y p q₀ - 2 * p * q₀| + |nhc.H.x p q₀ - (q₀ ^ 2 - p ^ 2)|
        ≤ (nhc.H.C + C₂) * l ^ (2 - γ) := by linarith only [hy_diff, hxb]
      _ ≤ K * (l ^ 2 * l ^ (-γ)) := by
          rw [hpow2]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = l ^ 2 * (K * l ^ (-γ)) := by ring
      _ ≤ l ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hK_sm (sq_nonneg l)
      _ = l ^ 2 / 4 := by ring
  -- Reverse triangle inequality in `ℝ²` comparing `(y, x)` to `(2 p q₀, q₀² - p²)` of norm `l²`
  have hnorm_flat : Real.sqrt ((2 * p * q₀) ^ 2 + (q₀ ^ 2 - p ^ 2) ^ 2) = l ^ 2 := by
    have hsq : (2 * p * q₀) ^ 2 + (q₀ ^ 2 - p ^ 2) ^ 2 = (p ^ 2 + q₀ ^ 2) ^ 2 := by ring
    rw [hsq, ← Asymptotics.rad2_sq p q₀, Real.sqrt_sq (sq_nonneg l)]
  have htri := Asymptotics.abs_sqrt_sum_sq_sub_le (nhc.H.y p q₀) (nhc.H.x p q₀) (2 * p * q₀) (q₀ ^ 2 - p ^ 2)
  rw [hnorm_flat] at htri
  have hrad_weyl : rad 0 (weylMapB nhc (c1.proj (S.endChart x))).1 =
      Real.sqrt (nhc.H.y p q₀ ^ 2 + nhc.H.x p q₀ ^ 2) := by
    simp [weylMapB, rad, hy_eq, hx_eq]
  rw [hrad_weyl, ← hrad]
  linarith only [(abs_le.mp htri).1, herr_sum, sq_nonneg l]

/-- Global properness of the Weyl map `F_B = (yB, xB) : c1.B_reg → HalfPlane`. -/
theorem weylMapB_isProperMap {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) : IsProperMap (weylMapB nhc) := by
  refine WeylMap.isProperMap_of_compactCore (weylMapB_continuous nhc) fun ε R hε hR => ?_
  obtain ⟨R_far, hRfar_ge, hfar⟩ := weylMapB_far_rad_ge nhc
  let R_e : ℝ := max R_far (Real.sqrt (4 * (R + 1))) + 1
  have hRe_ge_far : R_far ≤ R_e := by
    dsimp only [R_e]; linarith [le_max_left R_far (Real.sqrt (4 * (R + 1)))]
  have hRe_ge_end : S.R_end ≤ R_e := le_trans (le_max_right _ _) (le_trans hRfar_ge hRe_ge_far)
  let K_slice : Set S.M :=
    {p ∈ S.slice ∩ S.exterior | ε ≤ yM S p ∧ p ∉ S.endChart '' endDomain R_e}
  have hK_slice_comp : IsCompact K_slice := isCompact_slice_yM_ge_not_far S hε hRe_ge_end
  have hK_slice_reg : K_slice ⊆ regularExterior S := fun p hp =>
    (yM_pos_iff_regular S hp.1.2).mp (lt_of_lt_of_le hε hp.2.1)
  have hK_B_comp : IsCompact (c1.proj '' K_slice) :=
    hK_slice_comp.image_of_continuousOn (c1.proj_smooth.continuousOn.mono hK_slice_reg)
  refine ⟨c1.proj '' K_slice, hK_B_comp, fun b hb => ?_⟩
  obtain ⟨p₀, hp₀_reg, rfl⟩ := c1.proj_surj b
  obtain ⟨s, hs_slice, _⟩ := S.slice_meets_orbits p₀ hp₀_reg.1
  let p := S.stationFlow s p₀
  have hp_reg : p ∈ regularExterior S := regularExterior_station S s hp₀_reg
  have hproj_p : c1.proj p = c1.proj p₀ := c1.proj_station s p₀ hp₀_reg
  have hp_notK : p ∉ K_slice := fun hpK => hb ⟨p, hpK, hproj_p⟩
  by_cases hy : yM S p < ε
  · left
    change yB S c1 (c1.proj p₀) < ε
    rwa [← hproj_p, ← yM_eq_yB S c1 hp_reg]
  · right
    push Not at hy
    have hp_far : p ∈ S.endChart '' endDomain R_e := by
      by_contra hnot
      exact hp_notK ⟨⟨hs_slice, hp_reg.1⟩, hy, hnot⟩
    obtain ⟨x, hx_Re, hx_eq⟩ := hp_far
    rw [← hx_eq] at hp_reg hproj_p
    have hx_far : R_far < spatialRadius x := lt_of_le_of_lt hRe_ge_far hx_Re
    have hrad_ge := hfar x hx_far hp_reg
    have hx_sq : 4 * (R + 1) < (spatialRadius x) ^ 2 := by
      have h1 : Real.sqrt (4 * (R + 1)) < spatialRadius x :=
        lt_of_le_of_lt (by dsimp only [R_e]; linarith [le_max_right R_far (Real.sqrt (4 * (R + 1)))]) hx_Re
      have h2 := mul_lt_mul h1 h1.le (Real.sqrt_pos.mpr (by positivity)) (lt_trans (Real.sqrt_pos.mpr (by positivity)) h1).le
      rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
    have hrad_gt : 2 * (R + 1) < rad 0 (weylMapB nhc (c1.proj p₀)).1 := by
      rw [← hproj_p]; linarith only [hrad_ge, hx_sq]
    -- `rad 0 q ≤ 2 * ‖q‖` since `q.1^2 + q.2^2 ≤ 2 * ‖q‖^2 ≤ (2 * ‖q‖)^2`
    set q := (weylMapB nhc (c1.proj p₀)).1
    have hq_norm : rad 0 q ≤ 2 * ‖q‖ := by
      unfold rad
      have h1 : |q.1| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_fst_le q
      have h2 : |q.2| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le q
      have hsq : q.1 ^ 2 + (q.2 - 0) ^ 2 ≤ (2 * ‖q‖) ^ 2 := by
        rw [sub_zero, ← sq_abs q.1, ← sq_abs q.2]
        nlinarith only [h1, h2, abs_nonneg q.1, abs_nonneg q.2, norm_nonneg q]
      calc Real.sqrt (q.1 ^ 2 + (q.2 - 0) ^ 2) ≤ Real.sqrt ((2 * ‖q‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * ‖q‖ := Real.sqrt_sq (by positivity)
    linarith only [hrad_gt, hq_norm, hR]

/-- Existence of a far regular point `b_* ∈ c1.B_reg` with nonvanishing gradient and singleton
fiber `(weylMapB nhc)⁻¹ {weylMapB nhc b_*} = {b_*}`. -/
theorem exists_unique_far_regular_preimage {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (nhc : NormalizedHarmonicConjugate S c1) :
    ∃ b_star : c1.B_reg,
      (∀ b : c1.B_reg, weylMapB nhc b = weylMapB nhc b_star → b = b_star) ∧
      ∃ lc : LocalCircularChart S c1.B_reg c1.proj, b_star ∈ lc.chart.source ∧
        0 < WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) := by
  obtain ⟨R₁, hR₁_ge, C₁, hC₁_nn, C₂, hC₂_nn, hjac⟩ := nhc.H.jacobian_and_coord_asymptotic
  obtain ⟨R_far, hRfar_ge, _⟩ := weylMapB_far_rad_ge nhc
  let α := c1.endCirc.α_circ
  let γ := min α (1 / 2)
  have hα : 0 < α := c1.endCirc.α_circ_pos
  have hγ_pos : 0 < γ := lt_min hα (by norm_num)
  have hγ_le_α : γ ≤ α := min_le_left _ _
  let K_u : ℝ := max (max C₁ nhc.H.C) (max C₂ 1)
  have hKu_pos : 0 < K_u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  let L_u : ℝ := 2 * max (max (max R₁ R_far) 10) ((16 * K_u) ^ (1 / γ)) + 2
  have hLu_half_gt_R1 : R₁ < L_u / 2 := by
    dsimp only [L_u]
    have h := le_trans (le_trans (le_max_left R₁ R_far) (le_max_left _ 10))
      (le_max_left _ ((16 * K_u) ^ (1 / γ)))
    linarith only [h]
  have hLu_half_gt_10 : 10 < L_u / 2 := by
    dsimp only [L_u]
    have h := le_trans (le_max_right (max R₁ R_far) 10) (le_max_left _ ((16 * K_u) ^ (1 / γ)))
    linarith only [h]
  have hLu_half_gt_pow : (16 * K_u) ^ (1 / γ) < L_u / 2 := by
    dsimp only [L_u]
    have h := le_max_right (max (max R₁ R_far) 10) ((16 * K_u) ^ (1 / γ))
    linarith only [h]
  have hLu_gt_R1 : R₁ < L_u := by linarith only [hLu_half_gt_R1, hLu_half_gt_10]
  have hLu_gt_asymp : nhc.R_asymp < L_u := lt_of_le_of_lt hR₁_ge hLu_gt_R1
  have hLu_gt_end : S.R_end < L_u := by
    dsimp only [L_u]
    have h1 : S.R_end ≤ R_far := le_max_right _ _ |> fun h => h.trans hRfar_ge
    have h2 : R_far ≤ max (max (max R₁ R_far) 10) ((16 * K_u) ^ (1 / γ)) :=
      le_trans (le_trans (le_max_right R₁ R_far) (le_max_left _ 10)) (le_max_left _ _)
    linarith only [h1, h2, S.R_end_pos]
  have hKu_sm : ∀ l : ℝ, L_u / 2 < l → K_u * l ^ (-γ) ≤ 1 / 16 ∧ K_u * l ^ (-α) ≤ 1 / 16 := by
    intro l hl
    have hl_ge1 : 1 ≤ l := by linarith only [hl, hLu_half_gt_10]
    have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one hl_ge1
    have hpow : (16 * K_u) ^ (1 / γ) < l := lt_trans hLu_half_gt_pow hl
    have h1 : 16 * K_u ≤ l ^ γ := by
      have hp2 := Real.rpow_le_rpow (by positivity) hpow.le hγ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hp2
      exact hp2
    have hγ_bd : K_u * l ^ (-γ) ≤ 1 / 16 := by
      rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos _)]
      linarith only [h1]
    have hα_bd : K_u * l ^ (-α) ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl_ge1 (neg_le_neg hγ_le_α)) hKu_pos.le).trans hγ_bd
    exact ⟨hγ_bd, hα_bd⟩
  -- Bound `rad 0 (weylMapB nhc b)` on the compact core `{p ∈ S.slice ∩ S.exterior | 1 ≤ yM ∧ p ∉ endChart '' endDomain L_u}`
  let K₀_slice : Set S.M :=
    {p ∈ S.slice ∩ S.exterior | 1 ≤ yM S p ∧ p ∉ S.endChart '' endDomain L_u}
  have hK₀_comp : IsCompact K₀_slice := isCompact_slice_yM_ge_not_far S zero_lt_one hLu_gt_end.le
  have hK₀_reg : K₀_slice ⊆ regularExterior S := fun p hp =>
    (yM_pos_iff_regular S hp.1.2).mp (lt_of_lt_of_le zero_lt_one hp.2.1)
  have hK₀_B_comp : IsCompact (c1.proj '' K₀_slice) :=
    hK₀_comp.image_of_continuousOn (c1.proj_smooth.continuousOn.mono hK₀_reg)
  have hrad_cont : Continuous (fun b : c1.B_reg => rad 0 (weylMapB nhc b).1) := by
    have h1 : Continuous (fun q : Plane => rad 0 q) := by
      unfold rad; fun_prop
    exact h1.comp (continuous_subtype_val.comp (weylMapB_continuous nhc))
  obtain ⟨M_core, hM_core⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ b ∈ c1.proj '' K₀_slice, rad 0 (weylMapB nhc b).1 ≤ M := by
    rcases (c1.proj '' K₀_slice).eq_empty_or_nonempty with hem | hne
    · exact ⟨1, le_rfl, fun b hb => (hem ▸ hb).elim⟩
    · obtain ⟨bmax, _, hbmax⟩ := hK₀_B_comp.exists_isMaxOn hne hrad_cont.continuousOn
      exact ⟨max (rad 0 (weylMapB nhc bmax).1) 1, le_max_right _ _,
        fun b hb => (hbmax hb).trans (le_max_left _ _)⟩
  obtain ⟨R_W, hRW_ge1, hfar_inv⟩ := nhc.H.exists_far_inverse nhc.H_fderiv L_u
  let R_star : ℝ := max (max L_u 10) (Real.sqrt (max R_W M_core) + 2)
  have hRs_ge_Lu : L_u ≤ R_star := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRs_ge_10 : 10 ≤ R_star := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRs_pos : 0 < R_star := by linarith only [hRs_ge_10]
  have hRs_sq_gt : max R_W M_core < 2 * R_star ^ 2 := by
    have h1 : Real.sqrt (max R_W M_core) + 2 ≤ R_star := le_max_right _ _
    have h2 : Real.sqrt (max R_W M_core) < R_star := by linarith only [h1]
    have h3 : max R_W M_core < R_star ^ 2 := by
      have hnn : 0 ≤ max R_W M_core := le_trans zero_le_one (le_trans hRW_ge1 (le_max_left _ _))
      have hlt : Real.sqrt (max R_W M_core) ^ 2 < R_star ^ 2 := by
        rcases eq_or_lt_of_le (Real.sqrt_nonneg (max R_W M_core)) with h0 | hpos
        · rw [← h0]; nlinarith only [hRs_pos]
        · rw [sq, sq]; exact mul_lt_mul h2 h2.le hpos hRs_pos.le
      rwa [Real.sq_sqrt hnn] at hlt
    nlinarith only [h3, hRs_pos]
  let w_star : Plane := (2 * R_star ^ 2, (0 : ℝ))
  have hw_pos : 0 < w_star.1 := by dsimp only [w_star]; positivity
  have hw_rad : rad 0 w_star = 2 * R_star ^ 2 := by
    simp [rad, w_star, Real.sqrt_sq (by positivity : 0 ≤ 2 * R_star ^ 2)]
  have hw_gt_RW : R_W < rad 0 w_star := by
    rw [hw_rad]; exact lt_of_le_of_lt (le_max_left _ _) hRs_sq_gt
  have hw_gt_M : M_core < rad 0 w_star := by
    rw [hw_rad]; exact lt_of_le_of_lt (le_max_right _ _) hRs_sq_gt
  -- Existence via `exists_far_inverse`
  obtain ⟨p_star, q_star, hps_pos, hqs_pos, hl_star_gt, hys_eq, hxs_eq⟩ :=
    hfar_inv w_star hw_pos hw_gt_RW
  have hl_star_Lu : L_u < Asymptotics.rad2 p_star q_star := lt_of_le_of_lt (le_max_left _ _) hl_star_gt
  have hl_star_circ : c1.endCirc.R_circ < Asymptotics.rad2 p_star q_star :=
    lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) nhc.R_asymp_ge) hLu_gt_asymp) hl_star_Lu
  let b_star : c1.B_reg := c1.proj (endCircSlice S c1 (p_star, q_star))
  have hb_star_val : (weylMapB nhc b_star).1 = w_star := by
    apply Prod.ext
    · change yB S c1 b_star = w_star.1
      rw [endCircSlice_yB S c1 hps_pos hqs_pos hl_star_circ, ← nhc.H_y, hys_eq]
    · change nhc.xB b_star = w_star.2
      have hx : nhc.xB b_star = nhc.H.x p_star q_star := by rw [nhc.H_x]
      rw [hx, hxs_eq]
  -- Helper: any `(p, q₀)` with `L_u < rad2 p q₀` and `(H.y p q₀, H.x p q₀) = w_star` lies in `[0.8 R_*, 1.2 R_*]²`
  have hin_box : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → L_u < Asymptotics.rad2 p q₀ →
      nhc.H.y p q₀ = 2 * R_star ^ 2 → nhc.H.x p q₀ = 0 →
      (4 / 5 : ℝ) * R_star ≤ p ∧ p ≤ (6 / 5 : ℝ) * R_star ∧
      (4 / 5 : ℝ) * R_star ≤ q₀ ∧ q₀ ≤ (6 / 5 : ℝ) * R_star := by
    intro p q₀ hp hq hl hy_eq hx_eq
    set l := Asymptotics.rad2 p q₀
    have hl_half : L_u / 2 < l := by linarith only [hl, hLu_half_gt_10]
    have hl_R1 : R₁ < l := lt_trans hLu_gt_R1 hl
    have hl_asymp : nhc.R_asymp < l := lt_of_le_of_lt hR₁_ge hl_R1
    have hl_pos : 0 < l := by linarith only [hl_half, hLu_half_gt_10]
    have ⟨hKu_γ, hKu_α⟩ := hKu_sm l hl_half
    have hr_bd : |nhc.H.r p q₀| ≤ 1 / 16 :=
      (nhc.H.r_bd p q₀ hp hq hl_asymp).trans
        ((mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
          (Real.rpow_nonneg hl_pos.le _)).trans hKu_α)
    have hx_bd : |q₀ ^ 2 - p ^ 2| ≤ l ^ 2 / 16 := by
      have hb := (hjac p q₀ hp hq hl_R1).2.2.2.2.2.2.1
      rw [hx_eq, zero_sub, abs_neg] at hb
      have hpow2 : l ^ (2 - γ) = l ^ 2 * l ^ (-γ) := by
        rw [show (2 - γ : ℝ) = (2 : ℝ) + (-γ) by ring, Real.rpow_add hl_pos, Real.rpow_two]
      rw [hpow2] at hb
      calc |q₀ ^ 2 - p ^ 2| ≤ C₂ * (l ^ 2 * l ^ (-γ)) := hb
        _ ≤ K_u * (l ^ 2 * l ^ (-γ)) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
        _ = l ^ 2 * (K_u * l ^ (-γ)) := by ring
        _ ≤ l ^ 2 * (1 / 16) := mul_le_mul_of_nonneg_left hKu_γ (sq_nonneg l)
        _ = l ^ 2 / 16 := by ring
    have hye := nhc.H.y_eq p q₀ hp hq hl_asymp
    rw [hy_eq] at hye
    have hr_lo : 15 / 16 ≤ 1 + nhc.H.r p q₀ := by linarith only [(abs_le.mp hr_bd).1]
    have hr_hi : 1 + nhc.H.r p q₀ ≤ 17 / 16 := by linarith only [(abs_le.mp hr_bd).2]
    have hpq_pos : 0 < p * q₀ := mul_pos hp hq
    have hR2_pos : 0 < R_star ^ 2 := sq_pos_of_pos hRs_pos
    have hpq_lo : (16 / 17 : ℝ) * R_star ^ 2 ≤ p * q₀ := by
      have h1 : 2 * R_star ^ 2 ≤ 2 * (p * q₀) * (17 / 16) := by nlinarith only [hye, hr_hi, hpq_pos]
      linarith only [h1]
    have hpq_hi : p * q₀ ≤ (16 / 15 : ℝ) * R_star ^ 2 := by
      have h1 : 2 * (p * q₀) * (15 / 16) ≤ 2 * R_star ^ 2 := by nlinarith only [hye, hr_lo, hpq_pos]
      linarith only [h1]
    have hl2_eq : l ^ 2 = p ^ 2 + q₀ ^ 2 := Asymptotics.rad2_sq p q₀
    have hl2_lo : (9 / 5 : ℝ) * R_star ^ 2 ≤ l ^ 2 := by
      have h1 : 2 * (p * q₀) ≤ l ^ 2 := by nlinarith only [hl2_eq, sq_nonneg (p - q₀)]
      nlinarith only [h1, hpq_lo, hR2_pos]
    have hl2_hi : l ^ 2 ≤ (11 / 5 : ℝ) * R_star ^ 2 := by
      have hid : l ^ 4 = (2 * (p * q₀)) ^ 2 + (q₀ ^ 2 - p ^ 2) ^ 2 := by
        have : l ^ 4 = (l ^ 2) ^ 2 := by ring
        rw [this, hl2_eq]; ring
      have hdiff_sq : (q₀ ^ 2 - p ^ 2) ^ 2 ≤ l ^ 4 / 256 := by
        have h1 : |q₀ ^ 2 - p ^ 2| ^ 2 ≤ (l ^ 2 / 16) ^ 2 := by
          nlinarith only [hx_bd, abs_nonneg (q₀ ^ 2 - p ^ 2), sq_nonneg l]
        rw [sq_abs] at h1
        linarith only [h1, show (l ^ 2 / 16) ^ 2 = l ^ 4 / 256 by ring]
      have h2pq_sq : (2 * (p * q₀)) ^ 2 ≤ ((32 / 15 : ℝ) * R_star ^ 2) ^ 2 := by
        nlinarith only [hpq_hi, hpq_pos, hR2_pos]
      have hconst_le : ((32 / 15 : ℝ) * R_star ^ 2) ^ 2 ≤ (255 / 256 : ℝ) * ((11 / 5 : ℝ) * R_star ^ 2) ^ 2 := by
        have hsq_nn : 0 ≤ (R_star ^ 2) ^ 2 := sq_nonneg _
        nlinarith only [hsq_nn]
      have hl4_le : l ^ 4 ≤ ((11 / 5 : ℝ) * R_star ^ 2) ^ 2 := by
        linarith only [hid, hdiff_sq, h2pq_sq, hconst_le]
      have hl4_sq : (l ^ 2) ^ 2 = l ^ 4 := by ring
      nlinarith only [hl4_le, hl4_sq, sq_nonneg l, hR2_pos]
    have hdiff_abs : |q₀ ^ 2 - p ^ 2| ≤ (1 / 5 : ℝ) * R_star ^ 2 := by
      nlinarith only [hx_bd, hl2_hi, hRs_pos]
    have hda := abs_le.mp hdiff_abs
    have hp2_lo : (4 / 5 : ℝ) * R_star ^ 2 ≤ p ^ 2 := by linarith only [hl2_eq, hl2_lo, hda.2]
    have hp2_hi : p ^ 2 ≤ (6 / 5 : ℝ) * R_star ^ 2 := by linarith only [hl2_eq, hl2_hi, hda.1]
    have hq2_lo : (4 / 5 : ℝ) * R_star ^ 2 ≤ q₀ ^ 2 := by linarith only [hl2_eq, hl2_lo, hda.1]
    have hq2_hi : q₀ ^ 2 ≤ (6 / 5 : ℝ) * R_star ^ 2 := by linarith only [hl2_eq, hl2_hi, hda.2]
    exact ⟨by nlinarith only [hp2_lo, hp, hRs_pos], by nlinarith only [hp2_hi, hp, hRs_pos],
      by nlinarith only [hq2_lo, hq, hRs_pos], by nlinarith only [hq2_hi, hq, hRs_pos]⟩
  -- Uniqueness of fiber over `weylMapB nhc b_star`
  have huniq : ∀ b : c1.B_reg, weylMapB nhc b = weylMapB nhc b_star → b = b_star := by
    intro b hb_eq
    have hb_val : (weylMapB nhc b).1 = w_star := by rw [hb_eq, hb_star_val]
    have hb_notK₀ : b ∉ c1.proj '' K₀_slice := fun hmem => by
      have hle := hM_core.2 b hmem
      rw [hb_val] at hle
      linarith only [hle, hw_gt_M]
    obtain ⟨p₀, hp₀_reg, rfl⟩ := c1.proj_surj b
    obtain ⟨s, hs_slice, _⟩ := S.slice_meets_orbits p₀ hp₀_reg.1
    let p_sl := S.stationFlow s p₀
    have hp_sl_reg : p_sl ∈ regularExterior S := regularExterior_station S s hp₀_reg
    have hproj_sl : c1.proj p_sl = c1.proj p₀ := c1.proj_station s p₀ hp₀_reg
    have hy_sl : 1 ≤ yM S p_sl := by
      rw [yM_eq_yB S c1 hp_sl_reg, hproj_sl]
      have hy1 : yB S c1 (c1.proj p₀) = 2 * R_star ^ 2 := congrArg Prod.fst hb_val
      rw [hy1]; nlinarith only [hRs_ge_10]
    have hp_sl_far : p_sl ∈ S.endChart '' endDomain L_u := by
      by_contra hnot
      exact hb_notK₀ ⟨p_sl, ⟨⟨hs_slice, hp_sl_reg.1⟩, hy_sl, hnot⟩, hproj_sl⟩
    obtain ⟨x_b, hx_b_Lu, hxb_eq⟩ := hp_sl_far
    rw [← hxb_eq] at hp_sl_reg hproj_sl
    have hx_b_circ : c1.endCirc.R_circ < spatialRadius x_b :=
      lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) nhc.R_asymp_ge) hLu_gt_asymp) hx_b_Lu
    obtain ⟨hp, hq, hrad, hproj_b⟩ := endChart_proj_eq_endCircSlice S c1 hx_b_circ hp_sl_reg
    set p := Real.sqrt (x_b 1 ^ 2 + x_b 2 ^ 2)
    set q₀ := Real.sqrt (x_b 3 ^ 2 + x_b 4 ^ 2)
    have hl_Lu : L_u < Asymptotics.rad2 p q₀ := by rwa [hrad]
    have hy_p : nhc.H.y p q₀ = 2 * R_star ^ 2 := by
      have h1 : yB S c1 (c1.proj (S.endChart x_b)) = 2 * R_star ^ 2 := by
        rw [hproj_sl]; exact congrArg Prod.fst hb_val
      rw [hproj_b, endCircSlice_yB S c1 hp hq (by rw [hrad]; exact hx_b_circ), ← nhc.H_y] at h1
      exact h1
    have hx_p : nhc.H.x p q₀ = 0 := by
      have h1 : nhc.xB (c1.proj (S.endChart x_b)) = 0 := by
        rw [hproj_sl]; exact congrArg Prod.snd hb_val
      rw [hproj_b] at h1
      have hx2 : nhc.H.x p q₀ = nhc.xB (c1.proj (endCircSlice S c1 (p, q₀))) := by rw [nhc.H_x]
      rw [hx2, h1]
    obtain ⟨hp1, hp2, hq1, hq2⟩ := hin_box p q₀ hp hq hl_Lu hy_p hx_p
    obtain ⟨hps1, hps2, hqs1, hqs2⟩ := hin_box p_star q_star hps_pos hqs_pos hl_star_Lu hys_eq hxs_eq
    -- Straight-line MVT on `γ(t) = ((1-t) p_* + t p, (1-t) q_* + t q₀)`
    let γ_seg : ℝ → ℝ × ℝ := fun t => (p_star + t * (p - p_star), q_star + t * (q₀ - q_star))
    have hseg_prop : ∀ t ∈ Icc (0 : ℝ) 1,
        0 < (γ_seg t).1 ∧ 0 < (γ_seg t).2 ∧
        L_u / 2 < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 ∧
        R₁ < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 ∧
        nhc.R_asymp < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 ∧
        0 < nhc.H.dy_dp (γ_seg t).1 (γ_seg t).2 ∧
        0 < nhc.H.dy_dq (γ_seg t).1 (γ_seg t).2 ∧
        nhc.H.dx_dp (γ_seg t).1 (γ_seg t).2 < 0 ∧
        0 < nhc.H.dx_dq (γ_seg t).1 (γ_seg t).2 := by
      intro t ht
      have ht1 : (4 / 5 : ℝ) * R_star ≤ (γ_seg t).1 := by
        dsimp only [γ_seg]; nlinarith only [ht.1, ht.2, hp1, hps1]
      have ht2 : (4 / 5 : ℝ) * R_star ≤ (γ_seg t).2 := by
        dsimp only [γ_seg]; nlinarith only [ht.1, ht.2, hq1, hqs1]
      have hp_t : 0 < (γ_seg t).1 := by linarith only [ht1, hRs_pos]
      have hq_t : 0 < (γ_seg t).2 := by linarith only [ht2, hRs_pos]
      have hrad_t : L_u / 2 < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 := by
        have h1 : (4 / 5 : ℝ) * R_star ≤ Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 :=
          ht1.trans (Asymptotics.le_rad2_left hp_t.le)
        nlinarith only [h1, hRs_ge_Lu, hLu_half_gt_10]
      have hl_R1 : R₁ < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 := lt_trans hLu_half_gt_R1 hrad_t
      have hl_asymp : nhc.R_asymp < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 := lt_of_le_of_lt hR₁_ge hl_R1
      have hlt_pos : 0 < Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2 := lt_trans (by linarith only [hLu_half_gt_10]) hrad_t
      have ⟨_, hKu_α⟩ := hKu_sm _ hrad_t
      have hC1_sm : C₁ * (Asymptotics.rad2 (γ_seg t).1 (γ_seg t).2) ^ (-α) ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
          (Real.rpow_nonneg hlt_pos.le _)).trans hKu_α
      obtain ⟨ha1, ha2, ha3, ha4, _⟩ := hjac _ _ hp_t hq_t hl_R1
      have h1 : 1 / 2 ≤ nhc.H.dy_dp (γ_seg t).1 (γ_seg t).2 / (2 * (γ_seg t).2) := by
        linarith only [(abs_le.mp ha1).1, hC1_sm]
      have h2 : 1 / 2 ≤ nhc.H.dy_dq (γ_seg t).1 (γ_seg t).2 / (2 * (γ_seg t).1) := by
        linarith only [(abs_le.mp ha2).1, hC1_sm]
      have h3 : 1 / 2 ≤ nhc.H.dx_dp (γ_seg t).1 (γ_seg t).2 / (-2 * (γ_seg t).1) := by
        linarith only [(abs_le.mp ha3).1, hC1_sm]
      have h4 : 1 / 2 ≤ nhc.H.dx_dq (γ_seg t).1 (γ_seg t).2 / (2 * (γ_seg t).2) := by
        linarith only [(abs_le.mp ha4).1, hC1_sm]
      refine ⟨hp_t, hq_t, hrad_t, hl_R1, hl_asymp, ?_, ?_, ?_, ?_⟩
      · have := (le_div_iff₀ (by positivity : 0 < 2 * (γ_seg t).2)).mp h1; linarith only [this, hq_t]
      · have := (le_div_iff₀ (by positivity : 0 < 2 * (γ_seg t).1)).mp h2; linarith only [this, hp_t]
      · have hneg : -2 * (γ_seg t).1 < 0 := by linarith only [hp_t]
        have := (le_div_iff_of_neg hneg).mp h3; linarith only [this, hp_t]
      · have := (le_div_iff₀ (by positivity : 0 < 2 * (γ_seg t).2)).mp h4; linarith only [this, hq_t]
    have hγ_d : ∀ t : ℝ, HasDerivAt γ_seg (p - p_star, q₀ - q_star) t := fun t =>
      hasDerivAt_plane
        (by simpa using ((hasDerivAt_id' t).mul_const (p - p_star)).const_add p_star)
        (by simpa using ((hasDerivAt_id' t).mul_const (q₀ - q_star)).const_add q_star)
    have hcomp_y : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => nhc.H.y (γ_seg s).1 (γ_seg s).2)
          (nhc.H.dy_dp (γ_seg t).1 (γ_seg t).2 * (p - p_star) +
           nhc.H.dy_dq (γ_seg t).1 (γ_seg t).2 * (q₀ - q_star)) t := fun t ht => by
      obtain ⟨hp_t, hq_t, _, _, hl_a, _⟩ := hseg_prop t ht
      have hF := nhc.H_fderiv (γ_seg t).1 (γ_seg t).2 hp_t hq_t hl_a
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (γ_seg t) hF).comp_hasDerivAt t (hγ_d t)
      have hval : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (Asymptotics.lin2 (nhc.H.dy_dp (γ_seg t).1 (γ_seg t).2) (nhc.H.dy_dq (γ_seg t).1 (γ_seg t).2)
            (nhc.H.dx_dp (γ_seg t).1 (γ_seg t).2) (nhc.H.dx_dq (γ_seg t).1 (γ_seg t).2)))
          (p - p_star, q₀ - q_star) =
          nhc.H.dy_dp (γ_seg t).1 (γ_seg t).2 * (p - p_star) +
          nhc.H.dy_dq (γ_seg t).1 (γ_seg t).2 * (q₀ - q_star) := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Asymptotics.lin2_apply]
        ring
      rw [hval] at h1
      exact h1
    have hcomp_x : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => nhc.H.x (γ_seg s).1 (γ_seg s).2)
          (nhc.H.dx_dp (γ_seg t).1 (γ_seg t).2 * (p - p_star) +
           nhc.H.dx_dq (γ_seg t).1 (γ_seg t).2 * (q₀ - q_star)) t := fun t ht => by
      obtain ⟨hp_t, hq_t, _, _, hl_a, _⟩ := hseg_prop t ht
      have hF := nhc.H_fderiv (γ_seg t).1 (γ_seg t).2 hp_t hq_t hl_a
      have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (γ_seg t) hF).comp_hasDerivAt t (hγ_d t)
      have hval : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (Asymptotics.lin2 (nhc.H.dy_dp (γ_seg t).1 (γ_seg t).2) (nhc.H.dy_dq (γ_seg t).1 (γ_seg t).2)
            (nhc.H.dx_dp (γ_seg t).1 (γ_seg t).2) (nhc.H.dx_dq (γ_seg t).1 (γ_seg t).2)))
          (p - p_star, q₀ - q_star) =
          nhc.H.dx_dp (γ_seg t).1 (γ_seg t).2 * (p - p_star) +
          nhc.H.dx_dq (γ_seg t).1 (γ_seg t).2 * (q₀ - q_star) := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Asymptotics.lin2_apply]
        ring
      rw [hval] at h1
      exact h1
    obtain ⟨t₁, ht₁, hsy⟩ := exists_hasDerivAt_eq_slope (fun s => nhc.H.y (γ_seg s).1 (γ_seg s).2) _
      zero_lt_one (fun t ht => (hcomp_y t ht).continuousAt.continuousWithinAt)
      (fun t ht => hcomp_y t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨t₂, ht₂, hsx⟩ := exists_hasDerivAt_eq_slope (fun s => nhc.H.x (γ_seg s).1 (γ_seg s).2) _
      zero_lt_one (fun t ht => (hcomp_x t ht).continuousAt.continuousWithinAt)
      (fun t ht => hcomp_x t ⟨ht.1.le, ht.2.le⟩)
    have heq_y : nhc.H.dy_dp (γ_seg t₁).1 (γ_seg t₁).2 * (p - p_star) +
        nhc.H.dy_dq (γ_seg t₁).1 (γ_seg t₁).2 * (q₀ - q_star) = 0 := by
      simp only [γ_seg, one_mul, add_sub_cancel, zero_mul, add_zero, sub_zero, div_one,
        hy_p, hys_eq, w_star, sub_self] at hsy
      exact hsy
    have heq_x : nhc.H.dx_dp (γ_seg t₂).1 (γ_seg t₂).2 * (p - p_star) +
        nhc.H.dx_dq (γ_seg t₂).1 (γ_seg t₂).2 * (q₀ - q_star) = 0 := by
      simp only [γ_seg, one_mul, add_sub_cancel, zero_mul, add_zero, sub_zero, div_one,
        hx_p, hxs_eq, w_star, sub_self] at hsx
      exact hsx
    obtain ⟨_, _, _, _, _, ha_pos, hb_pos, _, _⟩ := hseg_prop t₁ ⟨ht₁.1.le, ht₁.2.le⟩
    obtain ⟨_, _, _, _, _, _, _, hc_neg, hd_pos⟩ := hseg_prop t₂ ⟨ht₂.1.le, ht₂.2.le⟩
    set A := nhc.H.dy_dp (γ_seg t₁).1 (γ_seg t₁).2
    set B := nhc.H.dy_dq (γ_seg t₁).1 (γ_seg t₁).2
    set C := nhc.H.dx_dp (γ_seg t₂).1 (γ_seg t₂).2
    set D := nhc.H.dx_dq (γ_seg t₂).1 (γ_seg t₂).2
    have hdet_pos : 0 < A * D - B * C := by nlinarith only [ha_pos, hb_pos, hc_neg, hd_pos]
    have hdp0 : p - p_star = 0 := by
      have h1 : (A * D - B * C) * (p - p_star) = D * (A * (p - p_star) + B * (q₀ - q_star)) -
          B * (C * (p - p_star) + D * (q₀ - q_star)) := by ring
      rw [heq_y, heq_x, mul_zero, mul_zero, sub_self] at h1
      exact (mul_eq_zero.mp h1).resolve_left hdet_pos.ne'
    have hdq0 : q₀ - q_star = 0 := by
      have h1 : (A * D - B * C) * (q₀ - q_star) = A * (C * (p - p_star) + D * (q₀ - q_star)) -
          C * (A * (p - p_star) + B * (q₀ - q_star)) := by ring
      rw [heq_y, heq_x, mul_zero, mul_zero, sub_self] at h1
      exact (mul_eq_zero.mp h1).resolve_left hdet_pos.ne'
    have hp_eq : p = p_star := sub_eq_zero.mp hdp0
    have hq_eq : q₀ = q_star := sub_eq_zero.mp hdq0
    rw [← hproj_sl, hproj_b, hp_eq, hq_eq]
  -- Nonvanishing gradient at `b_star` in some `LocalCircularChart`
  obtain ⟨lc, hlc_mem⟩ := c1.atlas b_star
  refine ⟨b_star, huniq, lc, hlc_mem, ?_⟩
  have hq_inv := (lc.q_pos (lc.chart b_star) (lc.chart.map_source hlc_mem)).inv_posDef
  refine hq_inv.quad_pos ?_
  intro hdy0
  have hdy0_0 : WeylMap.partialP 0 (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) = 0 := congrFun hdy0 0
  have hdy0_1 : WeylMap.partialP 1 (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) = 0 := congrFun hdy0 1
  -- Pull back `dyB` along `p ↦ lc.chart (c1.proj (endCircSlice S c1 (p, q_star)))` to contradict `H.dy_dp > 0`
  let φ : Plane → Plane := fun u => lc.chart (c1.proj (endCircSlice S c1 u))
  let Q_s : Set Plane := {u : Plane | 0 < u.1 ∧ 0 < u.2 ∧ nhc.R_asymp < Asymptotics.rad2 u.1 u.2}
  have hQs_open : IsOpen Q_s := by
    have hr : Continuous (fun u : Plane => Asymptotics.rad2 u.1 u.2) :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_const hr))
  have hz_s : (p_star, q_star) ∈ Q_s := ⟨hps_pos, hqs_pos, lt_trans hLu_gt_asymp hl_star_Lu⟩
  have hslice_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (endCircSlice S c1) Q_s := by
    let emb : Plane → Coord5 := fun u => Asymptotics.embed4 (Asymptotics.sliceVec u.1 u.2)
    have hemb_sm : ContDiff ℝ ∞ emb := by
      rw [contDiff_pi]; intro k; fin_cases k <;>
        first | exact contDiff_const | exact contDiff_fst | exact contDiff_snd
    exact c1.endCirc.endMap_smooth.comp hemb_sm.contMDiff.contMDiffOn fun u hu => by
      change c1.endCirc.R_circ < spatialRadius (emb u)
      rw [spatialRadius_eq_asymptotics, Asymptotics.spatialRadius_embed4, Asymptotics.rad4_sliceVec]
      exact lt_of_le_of_lt (le_trans (le_max_left _ _) nhc.R_asymp_ge) hu.2.2
  have hslice_reg : ∀ u ∈ Q_s, endCircSlice S c1 u ∈ regularExterior S := fun u hu =>
    endCircSlice_mem_regularExterior S c1 hu.1 hu.2.1
      (lt_of_le_of_lt (le_trans (le_max_left _ _) nhc.R_asymp_ge) hu.2.2)
  have hφ_diff : DifferentiableAt ℝ φ (p_star, q_star) := by
    have hsm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ (p_star, q_star) :=
      (contMDiffAt_of_mem_maximalAtlas lc.chart_mem hlc_mem).comp (p_star, q_star)
        ((c1.proj_smooth.comp hslice_sm hslice_reg).contMDiffAt (hQs_open.mem_nhds hz_s))
    exact (contMDiffAt_iff_contDiffAt.mp hsm).differentiableAt (by simp)
  have hy_lc_diff : DifferentiableAt ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) :=
    ((yB_comp_chart_symm_smooth S c1 lc).contDiffAt
      (lc.chart.open_target.mem_nhds (lc.chart.map_source hlc_mem))).differentiableAt (by simp)
  have hy_lc_fderiv0 : fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) = 0 := by
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    have hsp : (v₁, v₂) = v₁ • dir 0 + v₂ • dir 1 := by ext <;> simp [dir]
    rw [hsp, map_add, map_smul, map_smul]
    change v₁ * WeylMap.partialP 0 (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) +
      v₂ * WeylMap.partialP 1 (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b_star) = 0
    rw [hdy0_0, hdy0_1]; ring
  have hcomp_zero : HasFDerivAt (fun u => yB S c1 (lc.chart.symm (φ u))) (0 : Plane →L[ℝ] ℝ) (p_star, q_star) := by
    have h1 : HasFDerivAt (fun u => yB S c1 (lc.chart.symm u)) (0 : Plane →L[ℝ] ℝ) (φ (p_star, q_star)) := by
      change HasFDerivAt (fun u => yB S c1 (lc.chart.symm u)) (0 : Plane →L[ℝ] ℝ) (lc.chart b_star)
      rw [← hy_lc_fderiv0]
      exact hy_lc_diff.hasFDerivAt
    have h2 := h1.comp (p_star, q_star) hφ_diff.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h2
    exact h2
  have hopen_pre : IsOpen (Q_s ∩ (fun u => c1.proj (endCircSlice S c1 u)) ⁻¹' lc.chart.source) :=
    (c1.proj_smooth.comp hslice_sm hslice_reg).continuousOn.isOpen_inter_preimage hQs_open lc.chart.open_source
  have hev_y : (fun u : Plane => nhc.H.y u.1 u.2) =ᶠ[𝓝 (p_star, q_star)]
      (fun u => yB S c1 (lc.chart.symm (φ u))) := by
    filter_upwards [hopen_pre.mem_nhds ⟨hz_s, hlc_mem⟩] with u ⟨huQ, hu_src⟩
    simp only [φ, lc.chart.left_inv hu_src, nhc.H_y]
    exact (endCircSlice_yB S c1 huQ.1 huQ.2.1
      (lt_of_le_of_lt (le_trans (le_max_left _ _) nhc.R_asymp_ge) huQ.2.2)).symm
  have hHy_zero : HasFDerivAt (fun u : Plane => nhc.H.y u.1 u.2) (0 : Plane →L[ℝ] ℝ) (p_star, q_star) :=
    hcomp_zero.congr_of_eventuallyEq hev_y
  have hHy_fd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (p_star, q_star)
    (nhc.H_fderiv p_star q_star hps_pos hqs_pos hz_s.2.2)
  have hlin_eq := hHy_fd.unique hHy_zero
  have hdyp0 : nhc.H.dy_dp p_star q_star = 0 := by
    have h := DFunLike.congr_fun hlin_eq (1, 0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Asymptotics.lin2_apply,
      _root_.zero_apply] at h
    linarith only [h]
  -- Contradict `nhc.H.dy_dp p_star q_star > 0`
  have hl_R1 : R₁ < Asymptotics.rad2 p_star q_star := lt_trans hLu_gt_R1 hl_star_Lu
  have hl_half : L_u / 2 < Asymptotics.rad2 p_star q_star := by linarith only [hl_star_Lu, hLu_half_gt_10]
  have ⟨_, hKu_α⟩ := hKu_sm _ hl_half
  have hC1_sm : C₁ * (Asymptotics.rad2 p_star q_star) ^ (-α) ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
      (Real.rpow_nonneg (lt_trans (by linarith only [hLu_half_gt_10]) hl_half).le _)).trans hKu_α
  have ha1 := (hjac p_star q_star hps_pos hqs_pos hl_R1).1
  rw [hdyp0, zero_div] at ha1
  linarith only [(abs_le.mp ha1).1, hC1_sm]

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
