module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.Common
public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.AsymptoticClosure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Infinity Asymptotics and Far-Field Lapse Control (Seam C3)

Discharges `InfinityAndCornersData.flat` (`c2.w.Asymptotic`) and `InfinityAndCornersData.lapseFar`
from `c1.endCirc`, `S.vacuum`, `c2.hodge_on_chart`, `c2.gram_pullback`, `c2.openRods`, and
`c2.ends_far` via `Asymptotics.weyl_asymptotics_and_far_of_vacuum_end`.

Also exports the reusable `smooth_pullback_form_on` helper (smoothness of metric pullbacks along
any smooth map from a Euclidean domain into `S.M`) used across the Seam C3 submodules.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

open Filter Matrix Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## 1. General Smooth Metric Pullback Helper -/

/-- Applying `mfderiv` on normed spaces evaluates directly to `fderiv`. -/
lemma mfderiv_eq_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v = fderiv ℝ f x v := by
  rw [mfderiv_eq_fderiv]; rfl

/-- Pullback of `S.g.form` along any `C^∞` map `F : E → S.M` on an open set `U ⊆ E` evaluated on
constant coordinate directions `v, w : E` is `C^∞` on `U`. -/
theorem smooth_pullback_form_on (S : SmoothVacuumBlackHoleExterior)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {F : E → S.M}
    (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Coord5) ∞ F U) (v w : E) :
    ContDiffOn ℝ ∞ (fun x =>
      S.g.form (F x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord5) F x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord5) F x w)) U := by
  intro x₀ hx₀
  refine ContDiffAt.contDiffWithinAt ?_
  let e : OpenPartialHomeomorph S.M Coord5 := chartAt Coord5 (F x₀)
  have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas (F x₀)
  have hFx₀_e : F x₀ ∈ e.source := mem_chart_source Coord5 (F x₀)
  let V : Set E := U ∩ F ⁻¹' e.source
  have hV_open : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU e.open_source
  have hx₀_V : x₀ ∈ V := ⟨hx₀, hFx₀_e⟩
  have heF_at : ∀ x ∈ V, ContDiffAt ℝ ∞ (e ∘ F) x := fun x hx => by
    have h1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ e (F x) :=
      contMDiffAt_of_mem_maximalAtlas he_mem hx.2
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Coord5) ∞ F x :=
      hF.contMDiffAt (hU.mem_nhds hx.1)
    exact (contMDiffAt_iff_contDiffAt.mp (h1.comp x h2))
  have heF_on : ContDiffOn ℝ ∞ (e ∘ F) V := fun x hx => (heF_at x hx).contDiffWithinAt
  have hm_sm := AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric e he_mem
  have hm_at : ContDiffAt ℝ ∞ (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric e) (e (F x₀)) :=
    hm_sm.contDiffAt (e.open_target.mem_nhds (e.map_source hFx₀_e))
  have hdv : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (e ∘ F) x v) x₀ :=
    ((heF_at x₀ hx₀_V).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hdw : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (e ∘ F) x w) x₀ :=
    ((heF_at x₀ hx₀_V).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hm_comp : ContDiffAt ℝ ∞
      ((AtlasChart.metricInChart S.g.toPseudoRiemannianMetric e) ∘ (e ∘ F)) x₀ :=
    hm_at.comp x₀ (heF_at x₀ hx₀_V)
  have hcomp_at : ContDiffAt ℝ ∞
      (fun x => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric e (e (F x))
        (fderiv ℝ (e ∘ F) x v) (fderiv ℝ (e ∘ F) x w)) x₀ :=
    (hm_comp.clm_apply hdv).clm_apply hdw
  refine hcomp_at.congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds hx₀_V] with x hx
  have hinv_eq : ∀ u : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord5) F x u =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x)).inverse (fderiv ℝ (e ∘ F) x u) := by
    intro u
    apply (AtlasChart.deriv_invertible e he_mem hx.2).injective
    have hpush : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x)
        ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x)).inverse (fderiv ℝ (e ∘ F) x u)) =
        fderiv ℝ (e ∘ F) x u :=
      AtlasChart.push_field e he_mem (fderiv ℝ (e ∘ F) x u) hx.2
    rw [hpush]
    have hmd1 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x) :=
      (contMDiffAt_of_mem_maximalAtlas he_mem hx.2).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Coord5) F x :=
      (hF.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have hch := congrArg (fun L => L u)
      (mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) x hmd1 hmd2)
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord5) (e ∘ F) x u =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord5) F x u) at hch
    rw [← hch, mfderiv_eq_fderiv]
    rfl
  have hleft : e.symm (e (F x)) = F x := e.left_inv hx.2
  rw [hinv_eq v, hinv_eq w]
  change S.g.form (F x)
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x)).inverse (fderiv ℝ (e ∘ F) x v))
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F x)).inverse (fderiv ℝ (e ∘ F) x w)) =
    S.g.form (e.symm (e (F x)))
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (e.symm (e (F x)))).inverse (fderiv ℝ (e ∘ F) x v))
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (e.symm (e (F x)))).inverse (fderiv ℝ (e ∘ F) x w))
  generalize e.symm (e (F x)) = q at hleft ⊢
  subst hleft
  rfl

/-! ## 2. Isometric Plane-Swap Equivalence on `Coord5` -/

/-- Index permutation swapping `(1, 2)` and `(3, 4)` in `Coord5 = Fin 5 → ℝ`. -/
def swap5Idx : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2

lemma swap5Idx_invol (i : Fin 5) : swap5Idx (swap5Idx i) = i := by
  fin_cases i <;> rfl

lemma swap5Idx_bijective : Function.Bijective swap5Idx :=
  Function.Involutive.bijective swap5Idx_invol

/-- Isometric linear equivalence on `Coord5` swapping the `(x₁, x₂)` and `(x₃, x₄)` planes. -/
def swap5LIE : Coord5 ≃ₗᵢ[ℝ] Coord5 :=
  { toFun := fun x i => x (swap5Idx i)
    invFun := fun x i => x (swap5Idx i)
    left_inv := fun x => by ext i; simp [swap5Idx_invol]
    right_inv := fun x => by ext i; simp [swap5Idx_invol]
    map_add' := fun x y => by ext i; rfl
    map_smul' := fun c x => by ext i; rfl
    norm_map' := fun x => by
      simp only [Pi.norm_def]
      congr 1
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        exact Finset.le_sup (f := fun j : Fin 5 => ‖x j‖₊) (Finset.mem_univ (swap5Idx i))
      · refine Finset.sup_le fun j _ => ?_
        have hle := Finset.le_sup (f := fun i : Fin 5 => ‖x (swap5Idx i)‖₊)
          (Finset.mem_univ (swap5Idx j))
        simpa [swap5Idx_invol] using hle }

lemma swap5LIE_apply (x : Coord5) :
    swap5LIE x = ![x 0, x 3, x 4, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

lemma swap5LIE_single (i : Fin 5) :
    swap5LIE (Pi.single i (1 : ℝ)) = Pi.single (swap5Idx i) (1 : ℝ) := by
  ext j; fin_cases i <;> fin_cases j <;> simp [swap5LIE, swap5Idx]

lemma swap5LIE_spatialRadius (x : Coord5) :
    spatialRadius (swap5LIE x) = spatialRadius x := by
  simp [spatialRadius, swap5LIE_apply]
  congr 1; ring

lemma swap5LIE_timeShift5 (s : ℝ) (x : Coord5) :
    swap5LIE (timeShift5 s x) = timeShift5 s (swap5LIE x) := by
  ext i; fin_cases i <;> simp [swap5LIE_apply, timeShift5]

lemma swap5LIE_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) :
    swap5LIE (axialRot5 θ₁ θ₂ x) = axialRot5 θ₂ θ₁ (swap5LIE x) := by
  ext i; fin_cases i <;> simp [swap5LIE_apply, axialRot5]

lemma mink5_swap5Idx (i j : Fin 5) :
    Asymptotics.mink5 (swap5Idx i) (swap5Idx j) = Asymptotics.mink5 i j := by
  fin_cases i <;> fin_cases j <;> simp [Asymptotics.mink5, swap5Idx]

/-! ## 3. Core Asymptotics Discharge from an Adapted Circularized End Chart -/

/-- The open outer first quadrant `{z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < rad2 z.1 z.2}` is open
and connected for any `0 < R₀`. -/
private lemma isOpen_and_isConnected_outerQuadrant {R₀ : ℝ} (hR₀ : 0 < R₀) :
    let U : Set Plane := {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2}
    IsOpen U ∧ IsConnected U := by
  intro U
  have hrad_cont : Continuous (fun z : Plane => Asymptotics.rad2 z.1 z.2) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const hrad_cont))
  -- Realize `U` as the continuous image of the connected product `(R₀, ∞) × (0, π/2)`
  let D : Set (ℝ × ℝ) := Set.Ioi R₀ ×ˢ Set.Ioo 0 (Real.pi / 2)
  let pol : ℝ × ℝ → Plane := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hD_conn : IsConnected D :=
    (convex_Ioi R₀ |>.isConnected ⟨R₀ + 1, show R₀ < R₀ + 1 by linarith⟩).prod
      ((convex_Ioo (0 : ℝ) (Real.pi / 2)).isConnected
        ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos]⟩)
  have hpol_cont : Continuous pol :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have himg : pol '' D = U := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθ1⟩, rfl⟩
      have hr_pos : 0 < r := lt_trans hR₀ hr
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      refine ⟨mul_pos hr_pos hc, mul_pos hr_pos hs, ?_⟩
      unfold Asymptotics.rad2
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      rw [hsq, Real.sqrt_sq hr_pos.le]
      exact hr
    · rintro ⟨hz1, hz2, hrad⟩
      let r : ℝ := Asymptotics.rad2 z.1 z.2
      have hr_pos : 0 < r := lt_trans hR₀ hrad
      have hr_sq : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      let θ : ℝ := Real.arcsin (z.2 / r)
      have hz2_lt_r : z.2 < r := by
        have h1 : z.2 ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hz1]
        nlinarith [Real.sqrt_nonneg (z.1 ^ 2 + z.2 ^ 2)]
      have hdiv_pos : 0 < z.2 / r := div_pos hz2 hr_pos
      have hdiv_lt : z.2 / r < 1 := (div_lt_one hr_pos).mpr hz2_lt_r
      have hθ0 : 0 < θ := Real.arcsin_pos.mpr hdiv_pos
      have hθ1 : θ < Real.pi / 2 := by
        rw [show Real.pi / 2 = Real.arcsin 1 from Real.arcsin_one.symm]
        exact Real.arcsin_lt_arcsin (by linarith) hdiv_lt le_rfl
      refine ⟨(r, θ), ⟨hrad, hθ0, hθ1⟩, ?_⟩
      have hsin : Real.sin θ = z.2 / r := Real.sin_arcsin (by linarith) hdiv_lt.le
      have hcos : Real.cos θ = z.1 / r := by
        rw [Real.cos_arcsin]
        have h1 : 1 - (z.2 / r) ^ 2 = (z.1 / r) ^ 2 := by
          field_simp [hr_pos.ne']; linarith [hr_sq]
        rw [h1, Real.sqrt_sq (div_nonneg hz1.le hr_pos.le)]
      ext
      · dsimp [pol]; rw [hcos]; field_simp [hr_pos.ne']
      · dsimp [pol]; rw [hsin]; field_simp [hr_pos.ne']
  exact ⟨hopen, himg ▸ hD_conn.image pol hpol_cont.continuousOn⟩

/-- `r ^ (-α) → 0` as `r → ∞` for `0 < α`. -/
private lemma rpow_neg_eventually_le {α : ℝ} (hα : 0 < α) (C ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R < r → C * r ^ (-α) ≤ ε := by
  have ht : Tendsto (fun r : ℝ => C * r ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  have hev := ht.eventually (Iio_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨max R₀ 1, le_max_right _ _, fun r hr => ?_⟩
  exact (hR₀ r (le_trans (le_max_left _ _) hr.le)).le

/-- `End.left` far-negative rods always have kernel `rotation (0, 1) = ![0, 0, 1]`. -/
private lemma pattern_n_far_left {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (c2 : GlobalWeylMapData S c1) {x : ℝ}
    (hx_neg : x < 0) (hx_far : x < c2.e.h - c2.e.left.tip) :
    x ∉ c2.e.endpoints ∧ c2.e.n x = rotation (0, 1) := by
  have hnot_ep : x ∉ c2.e.endpoints := by
    intro hmem
    unfold Pattern.endpoints at hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with hR | hL
    · have hb := (c2.ends_bounds .right x hR).1
      linarith [c2.length]
    · rw [Finset.mem_image] at hL
      obtain ⟨i, hi, hi_eq⟩ := hL
      have hb : i ≤ c2.e.left.tip := (c2.ends_bounds .left i hi).2
      linarith
  have hX : c2.e.left.tip < c2.e.h - x := by linarith
  have hprev : c2.e.left.previous c2.e.h (c2.e.h - x) = c2.e.left.tip := by
    unfold Chain.previous
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rw [Finset.mem_insert, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨hy_mem, _⟩
      · exact (c2.ends_bounds .left c2.e.left.tip (c2.ends_last .left)).1
      · exact (c2.ends_bounds .left y hy_mem).2
    · refine Finset.le_max' _ _ ?_
      rw [Finset.mem_insert, Finset.mem_filter]
      exact Or.inr ⟨c2.ends_last .left, hX⟩
  have hn : c2.e.n x = rotation (0, 1) := by
    unfold Pattern.n
    simp only [hx_neg, ↓reduceIte]
    unfold Chain.direction
    rw [hprev]
    have hfar := c2.ends_far .left
    simpa [Pattern.chain, End.standard] using congrArg rotation hfar
  exact ⟨hnot_ep, hn⟩

/-- Entrywise expansion of `(killingBasisMatrix 1 B)ᵀ * S.killingGram p * killingBasisMatrix 1 B`
for `B ∈ {1, angularSwapMat}` in terms of the rotated Killing triple `(T, Φ_eff₁, Φ_eff₂)`. -/
private lemma killingBasisMatrix_gram_entry (S : SmoothVacuumBlackHoleExterior)
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hB_cases : B = 1 ∨ B = Bridges.angularSwapMat)
    (p : S.M) (i j : Fin 3) :
    ((killingBasisMatrix 1 B)ᵀ * S.killingGram p * killingBasisMatrix 1 B) i j =
      S.g.form p
        (![S.T p,
           (B 0 0 : ℝ) • S.Φ₁ p + (B 1 0 : ℝ) • S.Φ₂ p,
           (B 0 1 : ℝ) • S.Φ₁ p + (B 1 1 : ℝ) • S.Φ₂ p] i)
        (![S.T p,
           (B 0 0 : ℝ) • S.Φ₁ p + (B 1 0 : ℝ) • S.Φ₂ p,
           (B 0 1 : ℝ) • S.Φ₁ p + (B 1 1 : ℝ) • S.Φ₂ p] j) := by
  rcases hB_cases with rfl | rfl
  · fin_cases i <;> fin_cases j <;>
      simp [killingBasisMatrix, SmoothVacuumBlackHoleExterior.killingGram,
        Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;>
      simp [killingBasisMatrix, Bridges.angularSwapMat,
        SmoothVacuumBlackHoleExterior.killingGram, Matrix.mul_apply, Fin.sum_univ_three]

/-- Pullback of the 5D spacetime metric along an end coordinate map. -/
private abbrev endPullbackMetric (S : SmoothVacuumBlackHoleExterior) (endMap : Coord5 → S.M) :
    Coord5 → Asymptotics.Mat5 := fun x i j =>
  S.g.form (endMap x)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single i 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single j 1))

/-- Linear embedding of the polar `(p, q₀)` slice into `Coord5` as `![0, p, 0, q₀, 0]`. -/
private def sliceCLM : Plane →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Asymptotics.embed4 (Asymptotics.sliceVec z.1 z.2)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [Asymptotics.embed4, Asymptotics.sliceVec]
      map_smul' := fun c u => by
        ext i; fin_cases i <;> simp [Asymptotics.embed4, Asymptotics.sliceVec] }

private lemma sliceCLM_rad (z : Plane) : spatialRadius (sliceCLM z) = Asymptotics.rad2 z.1 z.2 := by
  simp [sliceCLM, spatialRadius, Asymptotics.rad2, Asymptotics.embed4, Asymptotics.sliceVec]

private lemma sliceCLM_dir0 : sliceCLM (dir 0) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [sliceCLM, dir, Asymptotics.embed4, Asymptotics.sliceVec]

private lemma sliceCLM_dir1 : sliceCLM (dir 1) = Pi.single 3 1 := by
  ext i; fin_cases i <;> simp [sliceCLM, dir, Asymptotics.embed4, Asymptotics.sliceVec]

/-- Rule out the reversed Hodge orientation `sgn = -1` on `U_inf` by integrating `∂_q x`
along `(ε, t)` and comparing with `c2.ends_far .left` via `c2.openRods`. -/
private lemma hodgeStar_y_ge_t_div_four
    (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    {endMap : Coord5 → S.M} {R_c R₀ : ℝ}
    (hR_c : 0 < R_c) (hR₀_ge_Rc : R_c ≤ R₀) (hR₀_ge_10 : 10 ≤ R₀)
    (hU_open : IsOpen {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2})
    (hsm_R₀ : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun x => endPullbackMetric S endMap x i j) (endDomain R₀))
    (hR₀_bd : ∀ i j : Fin 5, ∀ x : Coord5, R₀ < spatialRadius x →
      |endPullbackMetric S endMap x i j - Asymptotics.mink5 i j| ≤ 1 / 64 ∧
      ‖fderiv ℝ (fun y => endPullbackMetric S endMap y i j) x‖ ≤ (1 / 64) * (spatialRadius x)⁻¹)
    (hy_eq : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      (c2.orbitMap (endMap (sliceCLM z))).1 =
        Asymptotics.areaPol (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2)
    (hschur_eq : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      sectionSchurMetric S (fun z => endMap (sliceCLM z)) z =
        !![Asymptotics.baseQ11 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2,
           Asymptotics.baseQ12 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2;
           Asymptotics.baseQ12 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2,
           Asymptotics.baseQ22 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2])
    (hq_pos : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      WeylMap.IsPosDef2 (sectionSchurMetric S (fun z => endMap (sliceCLM z)) z))
    {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : max R₀ 10 < t) :
    t / 4 ≤ WeylMap.hodgeStar (sectionSchurMetric S (fun z => endMap (sliceCLM z)))
      (fun u => (c2.orbitMap (endMap (sliceCLM u))).1) (ε, t) 1 := by
  let g5 : Coord5 → Asymptotics.Mat5 := endPullbackMetric S endMap
  let g4 : Asymptotics.Vec4 → Asymptotics.Mat5 := fun W => g5 (Asymptotics.embed4 W)
  let σ : Plane → S.M := fun z => endMap (sliceCLM z)
  let U_inf : Set Plane := {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2}
  have hR₀_pos : 0 < R₀ := by linarith
  let R₁ : ℝ := max R₀ 10
  have hR₁_ge_R₀ : R₀ ≤ R₁ := le_max_left _ _
  have hR₁_ge_10 : 10 ≤ R₁ := le_max_right _ _
  have hR₁_pos : 0 < R₁ := by linarith
  have hrad_gt : R₀ < Asymptotics.rad2 ε t := by
    unfold Asymptotics.rad2
    have h1 : t < Real.sqrt (ε ^ 2 + t ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]
      nlinarith [sq_pos_of_pos hε]
    linarith
  have hmem_U : ((ε, t) : Plane) ∈ U_inf := ⟨hε, by linarith, hrad_gt⟩
  have hrad_ge_t : t ≤ spatialRadius (sliceCLM (ε, t)) := by
    rw [sliceCLM_rad]; unfold Asymptotics.rad2
    rw [Real.le_sqrt (by linarith) (by positivity)]
    nlinarith [sq_nonneg ε]
  have hx_R₀ : R₀ < spatialRadius (sliceCLM (ε, t)) := by rw [sliceCLM_rad]; exact hrad_gt
  -- Bounds on `g5` and its derivatives along `sliceCLM` at `(ε, t)`
  have hbd_val : ∀ i j : Fin 5, |g5 (sliceCLM (ε, t)) i j - Asymptotics.mink5 i j| ≤ 1 / 64 :=
    fun i j => (hR₀_bd i j (sliceCLM (ε, t)) hx_R₀).1
  have hbd_dp : ∀ i j : Fin 5,
      |WeylMap.partialP 0 (fun z => g5 (sliceCLM z) i j) (ε, t)| ≤ (1 / 64) / t := by
    intro i j
    have hd_g := ((hsm_R₀ i j).contDiffAt
      ((Asymptotics.isOpen_endDomain R₀).mem_nhds hx_R₀)).differentiableAt (by simp)
    have hcomp := hd_g.hasFDerivAt.comp (ε, t) sliceCLM.hasFDerivAt
    have hpeq : WeylMap.partialP 0 (fun z => g5 (sliceCLM z) i j) (ε, t) =
        fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t)) (Pi.single 1 1) := by
      change (fderiv ℝ ((fun x => endPullbackMetric S endMap x i j) ∘ ⇑sliceCLM) (ε, t)) (dir 0) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, sliceCLM_dir0]
    rw [hpeq]
    have hnorm1 : ‖(Pi.single (1 : Fin 5) (1 : ℝ) : Coord5)‖ = 1 := by
      rw [Pi.norm_def]
      have hle : Finset.univ.sup (fun k : Fin 5 => ‖(Pi.single (1 : Fin 5) (1 : ℝ) : Coord5) k‖₊) = 1 := by
        apply le_antisymm
        · refine Finset.sup_le fun k _ => ?_; fin_cases k <;> simp
        · exact le_trans (by simp) (Finset.le_sup (f := fun k : Fin 5 =>
            ‖(Pi.single (1 : Fin 5) (1 : ℝ) : Coord5) k‖₊) (Finset.mem_univ 1))
      simp [hle]
    have hle1 : |fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t)) (Pi.single 1 1)| ≤
        ‖fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t))‖ := by
      simpa [Real.norm_eq_abs, hnorm1] using
        (fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t))).le_opNorm (Pi.single 1 1)
    have hinv : (spatialRadius (sliceCLM (ε, t)))⁻¹ ≤ t⁻¹ :=
      inv_anti₀ (by linarith) hrad_ge_t
    calc |fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t)) (Pi.single 1 1)|
        ≤ ‖fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t))‖ := hle1
      _ ≤ (1 / 64) * (spatialRadius (sliceCLM (ε, t)))⁻¹ :=
          (hR₀_bd i j (sliceCLM (ε, t)) hx_R₀).2
      _ ≤ (1 / 64) * t⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (1 / 64) / t := by ring
  have hbd_dq : ∀ i j : Fin 5,
      |WeylMap.partialP 1 (fun z => g5 (sliceCLM z) i j) (ε, t)| ≤ (1 / 64) / t := by
    intro i j
    have hd_g := ((hsm_R₀ i j).contDiffAt
      ((Asymptotics.isOpen_endDomain R₀).mem_nhds hx_R₀)).differentiableAt (by simp)
    have hcomp := hd_g.hasFDerivAt.comp (ε, t) sliceCLM.hasFDerivAt
    have hpeq : WeylMap.partialP 1 (fun z => g5 (sliceCLM z) i j) (ε, t) =
        fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t)) (Pi.single 3 1) := by
      change (fderiv ℝ ((fun x => endPullbackMetric S endMap x i j) ∘ ⇑sliceCLM) (ε, t)) (dir 1) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, sliceCLM_dir1]
    rw [hpeq]
    have hnorm3 : ‖(Pi.single (3 : Fin 5) (1 : ℝ) : Coord5)‖ = 1 := by
      rw [Pi.norm_def]
      have hle : Finset.univ.sup (fun k : Fin 5 => ‖(Pi.single (3 : Fin 5) (1 : ℝ) : Coord5) k‖₊) = 1 := by
        apply le_antisymm
        · refine Finset.sup_le fun k _ => ?_; fin_cases k <;> simp
        · exact le_trans (by simp) (Finset.le_sup (f := fun k : Fin 5 =>
            ‖(Pi.single (3 : Fin 5) (1 : ℝ) : Coord5) k‖₊) (Finset.mem_univ 3))
      simp [hle]
    have hle1 : |fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t)) (Pi.single 3 1)| ≤
        ‖fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t))‖ := by
      simpa [Real.norm_eq_abs, hnorm3] using
        (fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t))).le_opNorm (Pi.single 3 1)
    have hinv : (spatialRadius (sliceCLM (ε, t)))⁻¹ ≤ t⁻¹ :=
      inv_anti₀ (by linarith) hrad_ge_t
    calc |fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t)) (Pi.single 3 1)|
        ≤ ‖fderiv ℝ (fun y => g5 y i j) (sliceCLM (ε, t))‖ := hle1
      _ ≤ (1 / 64) * (spatialRadius (sliceCLM (ε, t)))⁻¹ :=
          (hR₀_bd i j (sliceCLM (ε, t)) hx_R₀).2
      _ ≤ (1 / 64) * t⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (1 / 64) / t := by ring
  -- Express `y(z) = 2 * z.1 * z.2 * H(z)` where `H(z) = √(-(gramS g4 z.1 z.2).det)`
  let D_s : Plane → ℝ := fun z => -(Asymptotics.gramS g4 z.1 z.2).det
  let H : Plane → ℝ := fun z => Real.sqrt (D_s z)
  have hDs_val : 1 / 2 ≤ D_s (ε, t) ∧ D_s (ε, t) ≤ 3 / 2 := by
    have h00 := hbd_val 0 0; have h22 := hbd_val 2 2; have h44 := hbd_val 4 4
    have h02 := hbd_val 0 2; have h04 := hbd_val 0 4; have h24 := hbd_val 2 4
    have h20 := hbd_val 2 0; have h40 := hbd_val 4 0; have h42 := hbd_val 4 2
    simp [Asymptotics.mink5, abs_le] at h00 h22 h44 h02 h04 h24 h20 h40 h42
    have hexp : D_s (ε, t) =
        -(g5 (sliceCLM (ε, t)) 0 0 * (g5 (sliceCLM (ε, t)) 2 2 * g5 (sliceCLM (ε, t)) 4 4 -
            g5 (sliceCLM (ε, t)) 2 4 * g5 (sliceCLM (ε, t)) 4 2) -
          g5 (sliceCLM (ε, t)) 0 2 * (g5 (sliceCLM (ε, t)) 2 0 * g5 (sliceCLM (ε, t)) 4 4 -
            g5 (sliceCLM (ε, t)) 2 4 * g5 (sliceCLM (ε, t)) 4 0) +
          g5 (sliceCLM (ε, t)) 0 4 * (g5 (sliceCLM (ε, t)) 2 0 * g5 (sliceCLM (ε, t)) 4 2 -
            g5 (sliceCLM (ε, t)) 2 2 * g5 (sliceCLM (ε, t)) 4 0)) := by
      change -(Asymptotics.gramS g4 ε t).det = _
      simp only [Asymptotics.gramS, Asymptotics.symIdx, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, g4]
      change -(g5 (sliceCLM (ε, t)) 0 0 * g5 (sliceCLM (ε, t)) 2 2 * g5 (sliceCLM (ε, t)) 4 4 -
          g5 (sliceCLM (ε, t)) 0 0 * g5 (sliceCLM (ε, t)) 2 4 * g5 (sliceCLM (ε, t)) 4 2 -
          g5 (sliceCLM (ε, t)) 0 2 * g5 (sliceCLM (ε, t)) 2 0 * g5 (sliceCLM (ε, t)) 4 4 +
          g5 (sliceCLM (ε, t)) 0 2 * g5 (sliceCLM (ε, t)) 2 4 * g5 (sliceCLM (ε, t)) 4 0 +
          g5 (sliceCLM (ε, t)) 0 4 * g5 (sliceCLM (ε, t)) 2 0 * g5 (sliceCLM (ε, t)) 4 2 -
          g5 (sliceCLM (ε, t)) 0 4 * g5 (sliceCLM (ε, t)) 2 2 * g5 (sliceCLM (ε, t)) 4 0) = _
      ring
    rw [hexp]
    set a00 := g5 (sliceCLM (ε, t)) 0 0
    set a22 := g5 (sliceCLM (ε, t)) 2 2
    set a44 := g5 (sliceCLM (ε, t)) 4 4
    set a02 := g5 (sliceCLM (ε, t)) 0 2
    set a04 := g5 (sliceCLM (ε, t)) 0 4
    set a24 := g5 (sliceCLM (ε, t)) 2 4
    set a20 := g5 (sliceCLM (ε, t)) 2 0
    set a40 := g5 (sliceCLM (ε, t)) 4 0
    set a42 := g5 (sliceCLM (ε, t)) 4 2
    have hp1 : 1 - 1 / 16 ≤ a22 * a44 - a24 * a42 ∧ a22 * a44 - a24 * a42 ≤ 1 + 1 / 16 := by
      constructor <;> nlinarith only [h22, h44, h24, h42]
    have hp2 : |a20 * a44 - a24 * a40| ≤ 1 / 16 := by
      rw [abs_le]; constructor <;> nlinarith only [h20, h44, h24, h40]
    have hp3 : |a20 * a42 - a22 * a40| ≤ 1 / 16 := by
      rw [abs_le]; constructor <;> nlinarith only [h20, h42, h22, h40]
    rw [abs_le] at hp2 hp3
    constructor <;> nlinarith only [h00, h02, h04, hp1, hp2, hp3]
  have hH_val : 7 / 10 ≤ H (ε, t) ∧ H (ε, t) ≤ 5 / 4 := by
    constructor
    · rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith [hDs_val.1]
    · rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; linarith [hDs_val.2]
  -- Differentiability of `g5 ∘ sliceCLM`, `D_s`, and `H` at `(ε, t)`
  have hgd : ∀ i j : Fin 5, DifferentiableAt ℝ (fun z => g5 (sliceCLM z) i j) (ε, t) :=
    fun i j =>
      (((hsm_R₀ i j).contDiffAt
        ((Asymptotics.isOpen_endDomain R₀).mem_nhds hx_R₀)).differentiableAt (by simp)).comp
        (ε, t) sliceCLM.differentiableAt
  have hDs_eq : D_s = fun z =>
      -(g5 (sliceCLM z) 0 0 * (g5 (sliceCLM z) 2 2 * g5 (sliceCLM z) 4 4 -
          g5 (sliceCLM z) 2 4 * g5 (sliceCLM z) 4 2) -
        g5 (sliceCLM z) 0 2 * (g5 (sliceCLM z) 2 0 * g5 (sliceCLM z) 4 4 -
          g5 (sliceCLM z) 2 4 * g5 (sliceCLM z) 4 0) +
        g5 (sliceCLM z) 0 4 * (g5 (sliceCLM z) 2 0 * g5 (sliceCLM z) 4 2 -
          g5 (sliceCLM z) 2 2 * g5 (sliceCLM z) 4 0)) := by
    funext z
    simp only [D_s, Asymptotics.gramS, Asymptotics.symIdx, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, g4]
    change -(g5 (sliceCLM z) 0 0 * g5 (sliceCLM z) 2 2 * g5 (sliceCLM z) 4 4 -
        g5 (sliceCLM z) 0 0 * g5 (sliceCLM z) 2 4 * g5 (sliceCLM z) 4 2 -
        g5 (sliceCLM z) 0 2 * g5 (sliceCLM z) 2 0 * g5 (sliceCLM z) 4 4 +
        g5 (sliceCLM z) 0 2 * g5 (sliceCLM z) 2 4 * g5 (sliceCLM z) 4 0 +
        g5 (sliceCLM z) 0 4 * g5 (sliceCLM z) 2 0 * g5 (sliceCLM z) 4 2 -
        g5 (sliceCLM z) 0 4 * g5 (sliceCLM z) 2 2 * g5 (sliceCLM z) 4 0) = _
    ring
  have hDs_diff : DifferentiableAt ℝ D_s (ε, t) := by
    rw [hDs_eq]
    exact (((((hgd 0 0).mul (((hgd 2 2).mul (hgd 4 4)).sub ((hgd 2 4).mul (hgd 4 2)))).sub
      ((hgd 0 2).mul (((hgd 2 0).mul (hgd 4 4)).sub ((hgd 2 4).mul (hgd 4 0))))).add
      ((hgd 0 4).mul (((hgd 2 0).mul (hgd 4 2)).sub ((hgd 2 2).mul (hgd 4 0)))))).neg
  have hH_diff : DifferentiableAt ℝ H (ε, t) :=
    (Real.hasDerivAt_sqrt (by linarith [hDs_val.1])).differentiableAt.comp (ε, t) hDs_diff
  -- Bound `|∂_a D_s (ε, t)| ≤ 2 / t` for `a = 0, 1`
  have hDs_partial : ∀ a : Fin 2, |WeylMap.partialP a D_s (ε, t)| ≤ 2 / t := by
    intro a
    have hbd_a : ∀ i j : Fin 5,
        |WeylMap.partialP a (fun z => g5 (sliceCLM z) i j) (ε, t)| ≤ (1 / 64) / t := by
      fin_cases a
      · exact hbd_dp
      · exact hbd_dq
    have hval_le : ∀ i j : Fin 5, |g5 (sliceCLM (ε, t)) i j| ≤ 2 := fun i j => by
      have h := hbd_val i j
      have hm : |Asymptotics.mink5 i j| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [Asymptotics.mink5]
      have htri := abs_sub_abs_le_abs_sub (g5 (sliceCLM (ε, t)) i j) (Asymptotics.mink5 i j)
      linarith
    have hprod3 : ∀ (i1 j1 i2 j2 i3 j3 : Fin 5),
        |WeylMap.partialP a (fun z => g5 (sliceCLM z) i1 j1 *
          g5 (sliceCLM z) i2 j2 * g5 (sliceCLM z) i3 j3) (ε, t)| ≤ (3 / 16) / t := by
      intro i1 j1 i2 j2 i3 j3
      have hd1 := hgd i1 j1; have hd2 := hgd i2 j2; have hd3 := hgd i3 j3
      have h12 : DifferentiableAt ℝ (fun z => g5 (sliceCLM z) i1 j1 * g5 (sliceCLM z) i2 j2) (ε, t) :=
        hd1.mul hd2
      have heq := WeylMap.partialP_mul a h12 hd3
      have heq12 := WeylMap.partialP_mul a hd1 hd2
      rw [heq, heq12]
      set x1 := g5 (sliceCLM (ε, t)) i1 j1
      set x2 := g5 (sliceCLM (ε, t)) i2 j2
      set x3 := g5 (sliceCLM (ε, t)) i3 j3
      set d1 := WeylMap.partialP a (fun z => g5 (sliceCLM z) i1 j1) (ε, t)
      set d2 := WeylMap.partialP a (fun z => g5 (sliceCLM z) i2 j2) (ε, t)
      set d3 := WeylMap.partialP a (fun z => g5 (sliceCLM z) i3 j3) (ε, t)
      have hx1 : |x1| ≤ 2 := hval_le i1 j1
      have hx2 : |x2| ≤ 2 := hval_le i2 j2
      have hx3 : |x3| ≤ 2 := hval_le i3 j3
      have hd1' : |d1| ≤ (1 / 64) / t := hbd_a i1 j1
      have hd2' : |d2| ≤ (1 / 64) / t := hbd_a i2 j2
      have hd3' : |d3| ≤ (1 / 64) / t := hbd_a i3 j3
      have hrew : (d1 * x2 + x1 * d2) * x3 + x1 * x2 * d3 =
          d1 * x2 * x3 + x1 * d2 * x3 + x1 * x2 * d3 := by ring
      rw [hrew]
      have ht_pos : 0 < t := by linarith
      have ht1 : |d1 * x2 * x3| ≤ (1 / 16) / t := by
        rw [abs_mul, abs_mul]
        have h12' : |d1| * |x2| ≤ ((1 / 64) / t) * 2 :=
          mul_le_mul hd1' hx2 (abs_nonneg _) (by positivity)
        have h123 : |d1| * |x2| * |x3| ≤ (((1 / 64) / t) * 2) * 2 :=
          mul_le_mul h12' hx3 (abs_nonneg _) (by positivity)
        have hconst : (((1 / 64) / t) * 2) * 2 = (1 / 16) / t := by ring
        linarith
      have ht2 : |x1 * d2 * x3| ≤ (1 / 16) / t := by
        rw [abs_mul, abs_mul]
        have h12' : |x1| * |d2| ≤ 2 * ((1 / 64) / t) :=
          mul_le_mul hx1 hd2' (abs_nonneg _) (by norm_num)
        have h123 : |x1| * |d2| * |x3| ≤ (2 * ((1 / 64) / t)) * 2 :=
          mul_le_mul h12' hx3 (abs_nonneg _) (by positivity)
        have hconst : (2 * ((1 / 64) / t)) * 2 = (1 / 16) / t := by ring
        linarith
      have ht3 : |x1 * x2 * d3| ≤ (1 / 16) / t := by
        rw [abs_mul, abs_mul]
        have h12' : |x1| * |x2| ≤ 2 * 2 := mul_le_mul hx1 hx2 (abs_nonneg _) (by norm_num)
        have h123 : |x1| * |x2| * |d3| ≤ (2 * 2) * ((1 / 64) / t) :=
          mul_le_mul h12' hd3' (abs_nonneg _) (by norm_num)
        have hconst : (2 * 2) * ((1 / 64) / t) = (1 / 16) / t := by ring
        linarith
      calc |d1 * x2 * x3 + x1 * d2 * x3 + x1 * x2 * d3|
          ≤ |d1 * x2 * x3 + x1 * d2 * x3| + |x1 * x2 * d3| := abs_add_le _ _
        _ ≤ |d1 * x2 * x3| + |x1 * d2 * x3| + |x1 * x2 * d3| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (1 / 16) / t + (1 / 16) / t + (1 / 16) / t := by linarith
        _ = (3 / 16) / t := by ring
    let p1 : Plane → ℝ := fun z => g5 (sliceCLM z) 0 0 * g5 (sliceCLM z) 2 2 * g5 (sliceCLM z) 4 4
    let p2 : Plane → ℝ := fun z => g5 (sliceCLM z) 0 0 * g5 (sliceCLM z) 2 4 * g5 (sliceCLM z) 4 2
    let p3 : Plane → ℝ := fun z => g5 (sliceCLM z) 0 2 * g5 (sliceCLM z) 2 0 * g5 (sliceCLM z) 4 4
    let p4 : Plane → ℝ := fun z => g5 (sliceCLM z) 0 2 * g5 (sliceCLM z) 2 4 * g5 (sliceCLM z) 4 0
    let p5 : Plane → ℝ := fun z => g5 (sliceCLM z) 0 4 * g5 (sliceCLM z) 2 0 * g5 (sliceCLM z) 4 2
    let p6 : Plane → ℝ := fun z => g5 (sliceCLM z) 0 4 * g5 (sliceCLM z) 2 2 * g5 (sliceCLM z) 4 0
    have hp1 : DifferentiableAt ℝ p1 (ε, t) := ((hgd 0 0).mul (hgd 2 2)).mul (hgd 4 4)
    have hp2 : DifferentiableAt ℝ p2 (ε, t) := ((hgd 0 0).mul (hgd 2 4)).mul (hgd 4 2)
    have hp3 : DifferentiableAt ℝ p3 (ε, t) := ((hgd 0 2).mul (hgd 2 0)).mul (hgd 4 4)
    have hp4 : DifferentiableAt ℝ p4 (ε, t) := ((hgd 0 2).mul (hgd 2 4)).mul (hgd 4 0)
    have hp5 : DifferentiableAt ℝ p5 (ε, t) := ((hgd 0 4).mul (hgd 2 0)).mul (hgd 4 2)
    have hp6 : DifferentiableAt ℝ p6 (ε, t) := ((hgd 0 4).mul (hgd 2 2)).mul (hgd 4 0)
    let q12 : Plane → ℝ := fun z => p2 z - p1 z
    let q34 : Plane → ℝ := fun z => p3 z - p4 z
    let q56 : Plane → ℝ := fun z => p6 z - p5 z
    let q36 : Plane → ℝ := fun z => q34 z + q56 z
    have hq12 : DifferentiableAt ℝ q12 (ε, t) := hp2.sub hp1
    have hq34 : DifferentiableAt ℝ q34 (ε, t) := hp3.sub hp4
    have hq56 : DifferentiableAt ℝ q56 (ε, t) := hp6.sub hp5
    have hq36 : DifferentiableAt ℝ q36 (ε, t) := hq34.add hq56
    have hDs6 : D_s = fun z => q12 z + q36 z := by
      rw [hDs_eq]; funext z; dsimp only [q12, q36, q34, q56, p1, p2, p3, p4, p5, p6]; ring
    have hval_D : WeylMap.partialP a D_s (ε, t) =
        (WeylMap.partialP a p2 (ε, t) - WeylMap.partialP a p1 (ε, t)) +
        ((WeylMap.partialP a p3 (ε, t) - WeylMap.partialP a p4 (ε, t)) +
         (WeylMap.partialP a p6 (ε, t) - WeylMap.partialP a p5 (ε, t))) := by
      rw [hDs6, WeylMap.partialP_add a hq12 hq36, WeylMap.partialP_sub a hp2 hp1,
        WeylMap.partialP_add a hq34 hq56, WeylMap.partialP_sub a hp3 hp4,
        WeylMap.partialP_sub a hp6 hp5]
    rw [hval_D]
    have b1 : |WeylMap.partialP a p1 (ε, t)| ≤ (3 / 16) / t := hprod3 0 0 2 2 4 4
    have b2 : |WeylMap.partialP a p2 (ε, t)| ≤ (3 / 16) / t := hprod3 0 0 2 4 4 2
    have b3 : |WeylMap.partialP a p3 (ε, t)| ≤ (3 / 16) / t := hprod3 0 2 2 0 4 4
    have b4 : |WeylMap.partialP a p4 (ε, t)| ≤ (3 / 16) / t := hprod3 0 2 2 4 4 0
    have b5 : |WeylMap.partialP a p5 (ε, t)| ≤ (3 / 16) / t := hprod3 0 4 2 0 4 2
    have b6 : |WeylMap.partialP a p6 (ε, t)| ≤ (3 / 16) / t := hprod3 0 4 2 2 4 0
    have ht_pos : 0 < t := by linarith
    have hpos_t : 0 < 1 / t := by positivity
    rw [abs_le] at b1 b2 b3 b4 b5 b6 ⊢
    have h6 : 6 * ((3 / 16) / t) ≤ 2 / t := by
      have : 6 * ((3 / 16) / t) = (9 / 8) * (1 / t) := by ring
      have : 2 / t = 2 * (1 / t) := by ring
      linarith
    constructor <;> linarith
  -- Bound `|∂_a H (ε, t)| ≤ 2 / t`
  have hH_partial : ∀ a : Fin 2, |WeylMap.partialP a H (ε, t)| ≤ 2 / t := by
    intro a
    have hchain : WeylMap.partialP a H (ε, t) =
        WeylMap.partialP a D_s (ε, t) / (2 * H (ε, t)) := by
      have hfd := (Real.hasDerivAt_sqrt (by linarith [hDs_val.1])).hasFDerivAt.comp (ε, t)
        hDs_diff.hasFDerivAt
      have h1 := congrArg (fun L => L (dir a)) hfd.fderiv
      change WeylMap.partialP a H (ε, t) = _ at h1
      rw [h1]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, H]
      change WeylMap.partialP a D_s (ε, t) * (1 / (2 * √(D_s (ε, t)))) = _
      ring
    rw [hchain, abs_div, abs_of_pos (by linarith [hH_val.1] : 0 < 2 * H (ε, t))]
    have hden : (1 : ℝ) ≤ 2 * H (ε, t) := by linarith [hH_val.1]
    calc |WeylMap.partialP a D_s (ε, t)| / (2 * H (ε, t))
        ≤ |WeylMap.partialP a D_s (ε, t)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
      _ = |WeylMap.partialP a D_s (ε, t)| := div_one _
      _ ≤ 2 / t := hDs_partial a
  -- Compute `∂_0 y (ε, t)` and `∂_1 y (ε, t)` via `y(z) = 2 * z.1 * z.2 * H(z)` on `U_inf`
  have hy_fac : (fun z => (c2.orbitMap (σ z)).1) =ᶠ[𝓝 (ε, t)]
      (fun z => 2 * z.1 * z.2 * H z) := by
    filter_upwards [hU_open.mem_nhds hmem_U] with z hz
    rw [hy_eq z hz, Asymptotics.areaPol, Asymptotics.gramPol_det]
    have hrew : -(z.1 ^ 2 * z.2 ^ 2 * (Asymptotics.gramS g4 z.1 z.2).det) =
        (z.1 * z.2) ^ 2 * D_s z := by simp only [D_s]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hz.1.le hz.2.1.le)]
    simp only [H]; ring
  have hdy0 : WeylMap.partialP 0 (fun z => (c2.orbitMap (σ z)).1) (ε, t) =
      2 * t * H (ε, t) + 2 * ε * t * WeylMap.partialP 0 H (ε, t) := by
    rw [WeylMap.partialP, hy_fac.fderiv_eq]
    change WeylMap.partialP 0 (fun z : Plane => (2 * z.1 * z.2) * H z) (ε, t) = _
    have hd_p : DifferentiableAt ℝ (fun z : Plane => 2 * z.1 * z.2) (ε, t) :=
      ((differentiableAt_const (2 : ℝ)).mul differentiableAt_fst).mul differentiableAt_snd
    rw [WeylMap.partialP_mul 0 hd_p hH_diff]
    have hdp_lin : WeylMap.partialP 0 (fun z : Plane => 2 * z.1 * z.2) (ε, t) = 2 * t := by
      have h2x : DifferentiableAt ℝ (fun z : Plane => 2 * z.1) (ε, t) :=
        (differentiableAt_const (2 : ℝ)).mul (differentiableAt_fst (p := ((ε, t) : Plane)))
      have h1 := WeylMap.partialP_mul 0 h2x (differentiableAt_snd (p := ((ε, t) : Plane)))
      have h2 := WeylMap.partialP_const_mul 0 (2 : ℝ) (differentiableAt_fst (p := ((ε, t) : Plane)))
      have hfst : WeylMap.partialP 0 (fun z : Plane => z.1) (ε, t) = 1 :=
        congrArg (fun L => L (dir 0)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ε, t))).fderiv
      have hsnd : WeylMap.partialP 0 (fun z : Plane => z.2) (ε, t) = 0 :=
        congrArg (fun L => L (dir 0)) ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (ε, t))).fderiv
      rw [h1, h2, hfst, hsnd]; ring
    rw [hdp_lin]
  have hdy1 : WeylMap.partialP 1 (fun z => (c2.orbitMap (σ z)).1) (ε, t) =
      2 * ε * H (ε, t) + 2 * ε * t * WeylMap.partialP 1 H (ε, t) := by
    rw [WeylMap.partialP, hy_fac.fderiv_eq]
    change WeylMap.partialP 1 (fun z : Plane => (2 * z.1 * z.2) * H z) (ε, t) = _
    have hd_p : DifferentiableAt ℝ (fun z : Plane => 2 * z.1 * z.2) (ε, t) :=
      ((differentiableAt_const (2 : ℝ)).mul differentiableAt_fst).mul differentiableAt_snd
    rw [WeylMap.partialP_mul 1 hd_p hH_diff]
    have hdq_lin : WeylMap.partialP 1 (fun z : Plane => 2 * z.1 * z.2) (ε, t) = 2 * ε := by
      have h2x : DifferentiableAt ℝ (fun z : Plane => 2 * z.1) (ε, t) :=
        (differentiableAt_const (2 : ℝ)).mul (differentiableAt_fst (p := ((ε, t) : Plane)))
      have h1 := WeylMap.partialP_mul 1 h2x (differentiableAt_snd (p := ((ε, t) : Plane)))
      have h2 := WeylMap.partialP_const_mul 1 (2 : ℝ) (differentiableAt_fst (p := ((ε, t) : Plane)))
      have hfst : WeylMap.partialP 1 (fun z : Plane => z.1) (ε, t) = 0 :=
        congrArg (fun L => L (dir 1)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ε, t))).fderiv
      have hsnd : WeylMap.partialP 1 (fun z : Plane => z.2) (ε, t) = 1 :=
        congrArg (fun L => L (dir 1)) ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (ε, t))).fderiv
      rw [h1, h2, hfst, hsnd]; ring
    rw [hdq_lin]
  -- Estimate `∂_0 y ≥ t` and `|∂_1 y| ≤ 7`
  have ht_pos : 0 < t := by linarith
  have hdy0_ge : t ≤ WeylMap.partialP 0 (fun z => (c2.orbitMap (σ z)).1) (ε, t) := by
    rw [hdy0]
    have hp0 := hH_partial 0
    rw [abs_le] at hp0
    have hterm : -4 ≤ 2 * ε * t * WeylMap.partialP 0 H (ε, t) := by
      have h1 : 2 * ε * t * (-(2 / t)) = -4 * ε := by field_simp [ht_pos.ne']; ring
      have h2 : 2 * ε * t * (-(2 / t)) ≤ 2 * ε * t * WeylMap.partialP 0 H (ε, t) :=
        mul_le_mul_of_nonneg_left hp0.1 (by positivity)
      linarith
    nlinarith [hH_val.1]
  have hdy1_le : |WeylMap.partialP 1 (fun z => (c2.orbitMap (σ z)).1) (ε, t)| ≤ 7 := by
    rw [hdy1]
    have hp1 := hH_partial 1
    have hterm1 : |2 * ε * H (ε, t)| ≤ 5 / 2 := by
      rw [abs_of_pos (by linarith [hH_val.1, mul_pos hε (by linarith [hH_val.1] : 0 < H (ε, t))])]
      nlinarith [hH_val.2]
    have hterm2 : |2 * ε * t * WeylMap.partialP 1 H (ε, t)| ≤ 4 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε * t)]
      have h1 : 2 * ε * t * |WeylMap.partialP 1 H (ε, t)| ≤ 2 * ε * t * (2 / t) :=
        mul_le_mul_of_nonneg_left hp1 (by positivity)
      have h2 : 2 * ε * t * (2 / t) = 4 * ε := by field_simp [ht_pos.ne']; ring
      linarith
    exact le_trans (abs_add_le _ _) (by linarith)
  -- Estimate `hodgeStar q y (ε, t) 1 ≥ t / 4`
  have hQ := hq_pos (ε, t) hmem_U
  have hq_at := hschur_eq (ε, t) hmem_U
  rw [WeylMap.hodgeStar, hQ.inv_entry_00, hQ.inv_entry_01]
  have hq11_eq : sectionSchurMetric S σ (ε, t) 0 0 = g5 (sliceCLM (ε, t)) 1 1 := by
    rw [hq_at]; rfl
  have hq22_eq : sectionSchurMetric S σ (ε, t) 1 1 = g5 (sliceCLM (ε, t)) 3 3 := by
    rw [hq_at]; rfl
  have hq12_eq : sectionSchurMetric S σ (ε, t) 0 1 = g5 (sliceCLM (ε, t)) 1 3 := by
    rw [hq_at]; rfl
  have hm11 : Asymptotics.mink5 1 1 = 1 := by simp [Asymptotics.mink5]
  have hm33 : Asymptotics.mink5 3 3 = 1 := by simp [Asymptotics.mink5]
  have hm13 : Asymptotics.mink5 1 3 = 0 := by simp [Asymptotics.mink5]
  have hb11 := hbd_val 1 1
  have hb33 := hbd_val 3 3
  have hb13 := hbd_val 1 3
  rw [hm11, abs_le] at hb11
  rw [hm33, abs_le] at hb33
  rw [hm13, sub_zero, abs_le] at hb13
  have hdet_eq : (sectionSchurMetric S σ (ε, t)).det =
      g5 (sliceCLM (ε, t)) 1 1 * g5 (sliceCLM (ε, t)) 3 3 -
      g5 (sliceCLM (ε, t)) 1 3 ^ 2 := by
    rw [hq_at, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Asymptotics.baseQ11, Asymptotics.baseQ12, Asymptotics.baseQ22, g5, sliceCLM, pow_two]
    rfl
  have hdet_pos : 0 < (sectionSchurMetric S σ (ε, t)).det := hQ.det_pos
  have hdet_le : (sectionSchurMetric S σ (ε, t)).det ≤ 4 := by
    rw [hdet_eq]; nlinarith only [hb11.1, hb11.2, hb33.1, hb33.2, hb13.1, hb13.2]
  have hsqrt_pos : 0 < Real.sqrt (sectionSchurMetric S σ (ε, t)).det :=
    Real.sqrt_pos.mpr hdet_pos
  have hsqrt_le : Real.sqrt (sectionSchurMetric S σ (ε, t)).det ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hrew_hs : Real.sqrt (sectionSchurMetric S σ (ε, t)).det *
      (sectionSchurMetric S σ (ε, t) 1 1 / (sectionSchurMetric S σ (ε, t)).det *
          WeylMap.partialP 0 (fun u => (c2.orbitMap (σ u)).1) (ε, t) +
        -sectionSchurMetric S σ (ε, t) 0 1 / (sectionSchurMetric S σ (ε, t)).det *
          WeylMap.partialP 1 (fun u => (c2.orbitMap (σ u)).1) (ε, t)) =
      (g5 (sliceCLM (ε, t)) 3 3 *
          WeylMap.partialP 0 (fun u => (c2.orbitMap (σ u)).1) (ε, t) -
        g5 (sliceCLM (ε, t)) 1 3 *
          WeylMap.partialP 1 (fun u => (c2.orbitMap (σ u)).1) (ε, t)) /
        Real.sqrt (sectionSchurMetric S σ (ε, t)).det := by
    rw [hq22_eq, hq12_eq]
    have hsq := Real.mul_self_sqrt hdet_pos.le
    have hdiv : Real.sqrt (sectionSchurMetric S σ (ε, t)).det /
        (sectionSchurMetric S σ (ε, t)).det =
        (Real.sqrt (sectionSchurMetric S σ (ε, t)).det)⁻¹ := by
      rw [div_eq_iff hdet_pos.ne']
      calc Real.sqrt (sectionSchurMetric S σ (ε, t)).det
          = (Real.sqrt (sectionSchurMetric S σ (ε, t)).det)⁻¹ *
              (Real.sqrt (sectionSchurMetric S σ (ε, t)).det *
               Real.sqrt (sectionSchurMetric S σ (ε, t)).det) := by
            rw [inv_mul_cancel_left₀ hsqrt_pos.ne']
        _ = (Real.sqrt (sectionSchurMetric S σ (ε, t)).det)⁻¹ *
              (sectionSchurMetric S σ (ε, t)).det := by rw [hsq]
    rw [show Real.sqrt (sectionSchurMetric S σ (ε, t)).det *
        (g5 (sliceCLM (ε, t)) 3 3 / (sectionSchurMetric S σ (ε, t)).det *
            WeylMap.partialP 0 (fun u => (c2.orbitMap (σ u)).1) (ε, t) +
          -g5 (sliceCLM (ε, t)) 1 3 / (sectionSchurMetric S σ (ε, t)).det *
            WeylMap.partialP 1 (fun u => (c2.orbitMap (σ u)).1) (ε, t)) =
        (Real.sqrt (sectionSchurMetric S σ (ε, t)).det /
          (sectionSchurMetric S σ (ε, t)).det) *
          (g5 (sliceCLM (ε, t)) 3 3 *
            WeylMap.partialP 0 (fun u => (c2.orbitMap (σ u)).1) (ε, t) -
          g5 (sliceCLM (ε, t)) 1 3 *
            WeylMap.partialP 1 (fun u => (c2.orbitMap (σ u)).1) (ε, t)) by ring,
      hdiv, div_eq_inv_mul]
  rw [hrew_hs, le_div_iff₀ hsqrt_pos]
  have hnum_ge : t / 2 ≤
      g5 (sliceCLM (ε, t)) 3 3 *
          WeylMap.partialP 0 (fun u => (c2.orbitMap (σ u)).1) (ε, t) -
        g5 (sliceCLM (ε, t)) 1 3 *
          WeylMap.partialP 1 (fun u => (c2.orbitMap (σ u)).1) (ε, t) := by
    have ht1 : (63 / 64 : ℝ) * t ≤ g5 (sliceCLM (ε, t)) 3 3 *
        WeylMap.partialP 0 (fun u => (c2.orbitMap (σ u)).1) (ε, t) := by
      nlinarith only [hb33.1, hdy0_ge, ht_pos]
    have ht2 : |g5 (sliceCLM (ε, t)) 1 3 *
        WeylMap.partialP 1 (fun u => (c2.orbitMap (σ u)).1) (ε, t)| ≤ 7 / 64 := by
      rw [abs_mul]
      have h1 : |g5 (sliceCLM (ε, t)) 1 3| ≤ 1 / 64 := abs_le.mpr hb13
      exact le_trans (mul_le_mul h1 hdy1_le (abs_nonneg _) (by norm_num)) (by norm_num)
    rw [abs_le] at ht2
    linarith
  nlinarith only [hnum_ge, hsqrt_le, hsqrt_pos, ht_pos]

private lemma adapted_end_hodge_pos_sign
    (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1)
    {endMap : Coord5 → S.M} {R_c R₀ sgn : ℝ}
    (hR_c : 0 < R_c) (hR₀_ge_Rc : R_c ≤ R₀) (hR₀_ge_10 : 10 ≤ R₀)
    (hsm_map : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ endMap (endDomain R_c))
    (hmem_ext : ∀ x ∈ endDomain R_c, endMap x ∈ S.exterior)
    (hU_open : IsOpen {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2})
    (hsm_R₀ : ∀ i j : Fin 5,
      ContDiffOn ℝ ∞ (fun x => endPullbackMetric S endMap x i j) (endDomain R₀))
    (hR₀_bd : ∀ i j : Fin 5, ∀ x : Coord5, R₀ < spatialRadius x →
      |endPullbackMetric S endMap x i j - Asymptotics.mink5 i j| ≤ 1 / 64 ∧
      ‖fderiv ℝ (fun y => endPullbackMetric S endMap y i j) x‖ ≤ (1 / 64) * (spatialRadius x)⁻¹)
    (hΦ_vec1 : ∀ z : Plane, R_c < Asymptotics.rad2 z.1 z.2 →
      z.1 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 2 1) =
        (c2.basis 0 0 : ℝ) • S.Φ₁ (endMap (sliceCLM z)) +
        (c2.basis 1 0 : ℝ) • S.Φ₂ (endMap (sliceCLM z)))
    (hgram_match_all : ∀ z : Plane, R_c < Asymptotics.rad2 z.1 z.2 →
      c2.w.g (c2.orbitMap (endMap (sliceCLM z))) =
        Asymptotics.gramPol (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2)
    (hy_eq : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      (c2.orbitMap (endMap (sliceCLM z))).1 =
        Asymptotics.areaPol (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2)
    (hschur_eq : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      sectionSchurMetric S (fun z => endMap (sliceCLM z)) z =
        !![Asymptotics.baseQ11 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2,
           Asymptotics.baseQ12 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2;
           Asymptotics.baseQ12 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2,
           Asymptotics.baseQ22 (fun W => endPullbackMetric S endMap (Asymptotics.embed4 W)) z.1 z.2])
    (hq_pos : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      WeylMap.IsPosDef2 (sectionSchurMetric S (fun z => endMap (sliceCLM z)) z))
    (hcomp_sm : ContDiffOn ℝ ∞ (fun z => c2.orbitMap (endMap (sliceCLM z)))
      {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2})
    (hsgn_pm : sgn = 1 ∨ sgn = -1)
    (hhodge : ∀ z ∈ ({z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2} : Set Plane),
      ∀ a : Fin 2,
        WeylMap.partialP a (fun u => (c2.orbitMap (endMap (sliceCLM u))).2) z =
          sgn * WeylMap.hodgeStar (sectionSchurMetric S (fun z => endMap (sliceCLM z)))
            (fun u => (c2.orbitMap (endMap (sliceCLM u))).1) z a) :
    sgn = 1 := by
  let g5 : Coord5 → Asymptotics.Mat5 := endPullbackMetric S endMap
  let g4 : Asymptotics.Vec4 → Asymptotics.Mat5 := fun W => g5 (Asymptotics.embed4 W)
  let σ : Plane → S.M := fun z => endMap (sliceCLM z)
  let U_inf : Set Plane := {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2}
  let Φ_eff₁ : ∀ p : S.M, TangentSpace 𝓘(ℝ, Coord5) p := fun p =>
    (c2.basis 0 0 : ℝ) • S.Φ₁ p + (c2.basis 1 0 : ℝ) • S.Φ₂ p
  have hopen_Rc : IsOpen (endDomain R_c) := Asymptotics.isOpen_endDomain R_c
  have hR₀_pos : 0 < R₀ := by linarith
  rcases hsgn_pm with h1 | hneg
  · exact h1
  · exfalso
    -- Estimate `hodgeStar (sectionSchurMetric S σ) y_pol (ε, t) 1 ≥ t / 4` for `0 < ε ≤ 1, t ≥ R₁`
    let R₁ : ℝ := max R₀ 10
    have hR₁_ge_R₀ : R₀ ≤ R₁ := le_max_left _ _
    have hR₁_ge_10 : 10 ≤ R₁ := le_max_right _ _
    have hR₁_pos : 0 < R₁ := by linarith
    have hderiv_bound : ∀ ε t : ℝ, 0 < ε → ε ≤ 1 → R₁ < t →
        t / 4 ≤ WeylMap.hodgeStar (sectionSchurMetric S σ)
          (fun u => (c2.orbitMap (σ u)).1) (ε, t) 1 :=
      fun _ _ hε hε1 ht =>
        hodgeStar_y_ge_t_div_four S c1 c2 hR_c hR₀_ge_Rc hR₀_ge_10 hU_open hsm_R₀ hR₀_bd
          hy_eq hschur_eq hq_pos hε hε1 ht
    -- Apply MVT along `t ↦ (c2.orbitMap (σ (ε, t))).2` on `[t₁, T]` and let `ε → 0⁺`
    let t₁ : ℝ := R₁ + 1
    have ht₁_gt : R₁ < t₁ := by linarith
    have ht₁_pos : 0 < t₁ := by linarith
    let f0 : ℝ → ℝ := fun t => (c2.orbitMap (σ (0, t))).2
    let T : ℝ := t₁ + 1 + (4 / t₁) * (|f0 t₁| + |c2.e.h - c2.e.left.tip| + 2)
    have hT_gt : t₁ < T := by
      have hnonneg : 0 ≤ (4 / t₁) * (|f0 t₁| + |c2.e.h - c2.e.left.tip| + 2) :=
        mul_nonneg (div_nonneg (by norm_num) ht₁_pos.le)
          (by linarith [abs_nonneg (f0 t₁), abs_nonneg (c2.e.h - c2.e.left.tip)])
      dsimp only [T]
      linarith only [hnonneg]
    have hdiff_ε : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (c2.orbitMap (σ (ε, T))).2 - (c2.orbitMap (σ (ε, t₁))).2 ≤ -(t₁ / 4) * (T - t₁) := by
      intro ε hε hε1
      let f : ℝ → ℝ := fun t => (c2.orbitMap (σ (ε, t))).2
      have hmem_Icc : ∀ t ∈ Set.Icc t₁ T, ((ε, t) : Plane) ∈ U_inf := fun t ht => by
        refine ⟨hε, by linarith [ht.1], ?_⟩
        unfold Asymptotics.rad2
        have h1 : t < Real.sqrt (ε ^ 2 + t ^ 2) := by
          rw [Real.lt_sqrt (by linarith [ht.1])]
          nlinarith [sq_pos_of_pos hε]
        linarith [ht.1]
      have hf_diff : ∀ t ∈ Set.Icc t₁ T, DifferentiableAt ℝ f t := fun t ht => by
        have hd := ((contDiff_snd.comp_contDiffOn hcomp_sm).contDiffAt
          (hU_open.mem_nhds (hmem_Icc t ht))).differentiableAt (by simp)
        exact hd.comp t ((differentiableAt_const ε).prodMk differentiableAt_id)
      have hf_deriv : ∀ t ∈ Set.Icc t₁ T, deriv f t ≤ -(t₁ / 4) := fun t ht => by
        have hd := ((contDiff_snd.comp_contDiffOn hcomp_sm).contDiffAt
          (hU_open.mem_nhds (hmem_Icc t ht))).differentiableAt (by simp)
        have hγ : HasDerivAt (fun s : ℝ => ((ε, s) : Plane)) (dir 1) t :=
          (hasDerivAt_const t ε).prodMk (hasDerivAt_id t)
        have h1 : HasDerivAt f (WeylMap.partialP 1 (fun z => (c2.orbitMap (σ z)).2) (ε, t)) t :=
          hd.hasFDerivAt.comp_hasDerivAt t hγ
        rw [h1.deriv, hhodge (ε, t) (hmem_Icc t ht) 1, hneg, neg_one_mul]
        have hbd := hderiv_bound ε t hε hε1 (lt_of_lt_of_le ht₁_gt ht.1)
        linarith [ht.1]
      exact (convex_Icc t₁ T).image_sub_le_mul_sub_of_deriv_le
        (fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf_diff t (interior_subset ht)).differentiableWithinAt)
        (fun t ht => hf_deriv t (interior_subset ht))
        t₁ ⟨le_rfl, hT_gt.le⟩ T ⟨hT_gt.le, le_rfl⟩ hT_gt.le
    -- Send `ε → 0⁺` to get `f0 T - f0 t₁ ≤ -(t₁ / 4) * (T - t₁)`
    have hcont_at : ∀ t : ℝ, R_c < t →
        Tendsto (fun ε : ℝ => (c2.orbitMap (σ (ε, t))).2) (𝓝[>] 0) (𝓝 (f0 t)) := by
      intro t ht
      have hmem0 : sliceCLM (0, t) ∈ endDomain R_c := by
        change R_c < spatialRadius (sliceCLM (0, t))
        rw [sliceCLM_rad]; unfold Asymptotics.rad2
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]
        exact ht
      have hσ_cont : ContinuousAt (fun ε : ℝ => σ (ε, t)) 0 := by
        have h1 : ContinuousAt endMap (sliceCLM (0, t)) :=
          (hsm_map.continuousOn.continuousAt (hopen_Rc.mem_nhds hmem0))
        have h2 : ContinuousAt (fun ε : ℝ => sliceCLM (ε, t)) 0 :=
          sliceCLM.continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
        exact ContinuousAt.comp (g := endMap) (f := fun ε : ℝ => sliceCLM (ε, t)) h1 h2
      have hσ_ext : ∀ᶠ ε : ℝ in 𝓝[>] 0, σ (ε, t) ∈ S.exterior := by
        have hopen_pre : IsOpen {ε : ℝ | sliceCLM (ε, t) ∈ endDomain R_c} :=
          hopen_Rc.preimage (sliceCLM.continuous.comp (continuous_id.prodMk continuous_const))
        filter_upwards [nhdsWithin_le_nhds (hopen_pre.mem_nhds hmem0)] with ε hε_dom
        exact hmem_ext (sliceCLM (ε, t)) hε_dom
      have hmap_cont : ContinuousWithinAt (fun p => (c2.orbitMap p).2) S.exterior (σ (0, t)) :=
        continuous_snd.continuousAt.comp_continuousWithinAt
          (c2.orbitMap_continuous (σ (0, t)) (hmem_ext (sliceCLM (0, t)) hmem0))
      exact hmap_cont.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hσ_cont.tendsto.mono_left nhdsWithin_le_nhds) hσ_ext)
    have ht_lim_T := hcont_at T (by linarith)
    have ht_lim_t1 := hcont_at t₁ (by linarith)
    have hdiff_0 : f0 T - f0 t₁ ≤ -(t₁ / 4) * (T - t₁) := by
      refine le_of_tendsto (ht_lim_T.sub ht_lim_t1) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact hdiff_ε ε hε.1 hε.2.le
    have hf0_T_lt : f0 T < 0 ∧ f0 T < c2.e.h - c2.e.left.tip := by
      have hmul : -(t₁ / 4) * (T - t₁) =
          -(t₁ / 4) - (|f0 t₁| + |c2.e.h - c2.e.left.tip| + 2) := by
        dsimp only [T]; field_simp [ht₁_pos.ne']; ring
      rw [hmul] at hdiff_0
      constructor
      · linarith [le_abs_self (f0 t₁), abs_nonneg (c2.e.h - c2.e.left.tip)]
      · linarith [le_abs_self (f0 t₁), neg_abs_le (c2.e.h - c2.e.left.tip)]
    -- At `σ (0, T)`, `y = 0` and `c2.w.g (0, f0 T) *ᵥ ![0, 1, 0] = 0`, contradicting `c2.openRods`
    obtain ⟨hnot_ep, hn_T⟩ := pattern_n_far_left c2 hf0_T_lt.1 hf0_T_lt.2
    have hT_Rc : R_c < Asymptotics.rad2 0 T := by
      unfold Asymptotics.rad2
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]
      linarith
    have hmem_T : σ (0, T) ∈ S.exterior := hmem_ext (sliceCLM (0, T)) (by
      change R_c < spatialRadius (sliceCLM (0, T)); rwa [sliceCLM_rad])
    have hΦ1_zero : Φ_eff₁ (σ (0, T)) = 0 := by
      have h := hΦ_vec1 (0, T) hT_Rc
      simpa using h.symm
    have hy0_T : (c2.orbitMap (σ (0, T))).1 = 0 := by
      have hnonneg := c2.orbitMap_nonneg (σ (0, T)) hmem_T
      by_contra hne
      have hpos : 0 < (c2.orbitMap (σ (0, T))).1 := lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hli := (c2.orbitMap_pos_iff (σ (0, T)) hmem_T).mp hpos
      have hc0 : (![(c2.basis 0 0 : ℝ), (c2.basis 1 0 : ℝ)] : Fin 2 → ℝ) = 0 :=
        hli ![(c2.basis 0 0 : ℝ), (c2.basis 1 0 : ℝ)] (by simpa [Φ_eff₁] using hΦ1_zero)
      rcases c2.basis_std_or_swap with hB | hB
      · have := congrFun hc0 0; simp [hB] at this
      · have := congrFun hc0 1; simp [hB, Bridges.angularSwapMat] at this
    have horb_T : c2.orbitMap (σ (0, T)) = (0, f0 T) := Prod.ext hy0_T rfl
    have hgram_T : c2.w.g (0, f0 T) = Asymptotics.gramPol g4 0 T := by
      rw [← horb_T]; exact hgram_match_all (0, T) hT_Rc
    have hker_e1 : c2.w.g (0, f0 T) *ᵥ (![0, 1, 0] : Vec) = 0 := by
      rw [hgram_T]
      ext i
      fin_cases i <;>
        simp [Asymptotics.gramPol, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.diagonal, Fin.sum_univ_three]
    have hsk := WeylMap.simpleKernel_of_rodFactorization (c2.openRods (f0 T) hnot_ep)
    rw [hn_T] at hsk
    have hdet_zero : (c2.w.g (0, f0 T) +
        vecMulVec (dualVector (rotation (0, 1))) (dualVector (rotation (0, 1)))).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨![0, 1, 0], ?_, ?_⟩
      · intro h0; have := congrFun h0 1; norm_num at this
      · rw [Matrix.add_mulVec, hker_e1, zero_add]
        ext i
        fin_cases i <;>
          simp [vecMulVec, dualVector, rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact hsk.rank hdet_zero

/-- Core spatial infinity discharge for an end diffeomorphism `endMap : Coord5 → S.M` whose
standard `axialRot5` rotations match `c2.basis` (either `1` or `Bridges.angularSwapMat`). -/
private theorem spatial_infinity_of_adapted_end
    (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1)
    {endMap : Coord5 → S.M} {R_c α : ℝ}
    (hR_c : 0 < R_c) (hα : 0 < α)
    (hsm_map : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ endMap (endDomain R_c))
    (hmem_ext : ∀ x ∈ endDomain R_c, endMap x ∈ S.exterior)
    (hstat : ∀ s x, R_c < spatialRadius x → endMap (timeShift5 s x) = S.stationFlow s (endMap x))
    (haxial : ∀ θ₁ θ₂ x, R_c < spatialRadius x →
      endMap (axialRot5 θ₁ θ₂ x) =
        S.axialFlow ((c2.basis 0 0 : ℝ) * θ₁ + (c2.basis 0 1 : ℝ) * θ₂)
          ((c2.basis 1 0 : ℝ) * θ₁ + (c2.basis 1 1 : ℝ) * θ₂) (endMap x))
    (hdiffeo : ∀ x ∈ endDomain R_c,
      Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x))
    (hdec : ∀ i j : Fin 5,
      Asymptotics.SmoothAsymptoticDecay α R_c fun x =>
        S.g.form (endMap x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single j 1))
        - Asymptotics.mink5 i j)
    (hcirc : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R_c < Asymptotics.rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        let x : Coord5 := Asymptotics.embed4 (Asymptotics.sliceVec p q₀)
        S.g.form (endMap x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single j 1)) = 0) :
    c2.w.Asymptotic ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Set.Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → c2.w.lapseSq (Weyl.meridian c2.e.h p) ≤ 1 + ε) := by
  let g5 : Coord5 → Asymptotics.Mat5 := endPullbackMetric S endMap
  let g4 : Asymptotics.Vec4 → Asymptotics.Mat5 := fun W => g5 (Asymptotics.embed4 W)
  have hopen_Rc : IsOpen (endDomain R_c) := Asymptotics.isOpen_endDomain R_c
  -- 1. Smoothness, symmetry, axial invariance, and vacuum Ricci-flatness of `g5` on `endDomain R_c`
  have hsm_Rc : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun x => g5 x i j) (endDomain R_c) :=
    fun i j => smooth_pullback_form_on S hopen_Rc hsm_map (Pi.single i 1) (Pi.single j 1)
  have hsymm_Rc : ∀ x ∈ endDomain R_c, (g5 x)ᵀ = g5 x := fun x _ => by
    ext i j; exact S.g.symmetric _ _ _
  have hinv_Rc : ∀ θ₁ θ₂, ∀ x ∈ endDomain R_c,
      (Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂))ᵀ * g5 (axialRot5 θ₁ θ₂ x) *
        Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) = g5 x := by
    intro θ₁ θ₂ x hx
    let A5 : Asymptotics.Mat5 := Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂)
    let L : Coord5 →L[ℝ] Coord5 := A5.mulVecLin.toContinuousLinearMap
    have hL_eq : ∀ y : Coord5, L y = axialRot5 θ₁ θ₂ y := fun y => by
      ext i
      change (∑ j : Fin 5, A5 i j * y j) = axialRot5 θ₁ θ₂ y i
      rw [Fin.sum_univ_five]
      fin_cases i
      · change 1 * y 0 + 0 * y 1 + 0 * y 2 + 0 * y 3 + 0 * y 4 = y 0; ring
      · change 0 * y 0 + Real.cos θ₁ * y 1 + (-Real.sin θ₁) * y 2 + 0 * y 3 + 0 * y 4 =
          Real.cos θ₁ * y 1 - Real.sin θ₁ * y 2; ring
      · change 0 * y 0 + Real.sin θ₁ * y 1 + Real.cos θ₁ * y 2 + 0 * y 3 + 0 * y 4 =
          Real.sin θ₁ * y 1 + Real.cos θ₁ * y 2; ring
      · change 0 * y 0 + 0 * y 1 + 0 * y 2 + Real.cos θ₂ * y 3 + (-Real.sin θ₂) * y 4 =
          Real.cos θ₂ * y 3 - Real.sin θ₂ * y 4; ring
      · change 0 * y 0 + 0 * y 1 + 0 * y 2 + Real.sin θ₂ * y 3 + Real.cos θ₂ * y 4 =
          Real.sin θ₂ * y 3 + Real.cos θ₂ * y 4; ring
    have hrad_rot : ∀ y : Coord5, spatialRadius (axialRot5 θ₁ θ₂ y) = spatialRadius y := fun y => by
      simp [spatialRadius, axialRot5]
      congr 1
      have h1 := Real.cos_sq_add_sin_sq θ₁
      have h2 := Real.cos_sq_add_sin_sq θ₂
      nlinarith
    let a1 : ℝ := (c2.basis 0 0 : ℝ) * θ₁ + (c2.basis 0 1 : ℝ) * θ₂
    let a2 : ℝ := (c2.basis 1 0 : ℝ) * θ₁ + (c2.basis 1 1 : ℝ) * θ₂
    have heq_nhds : (endMap ∘ L) =ᶠ[𝓝 x] (S.axialFlow a1 a2 ∘ endMap) := by
      filter_upwards [hopen_Rc.mem_nhds hx] with y hy
      change endMap (L y) = S.axialFlow a1 a2 (endMap y)
      rw [hL_eq y]
      exact haxial θ₁ θ₂ y hy
    have hLx_mem : L x ∈ endDomain R_c := by
      change R_c < spatialRadius (L x); rw [hL_eq, hrad_rot]; exact hx
    have hmd_endL : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (L x) :=
      (hsm_map.contMDiffAt (hopen_Rc.mem_nhds hLx_mem)).mdifferentiableAt (by simp)
    have hmd_L : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) L x :=
      L.differentiableAt.mdifferentiableAt
    have hmd_ax : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow a1 a2) (endMap x) :=
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
        (by simp) (endMap x)
    have hmd_endx : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x :=
      (hsm_map.contMDiffAt (hopen_Rc.mem_nhds hx)).mdifferentiableAt (by simp)
    have hL_x : L x = axialRot5 θ₁ θ₂ x := hL_eq x
    have hptL : endMap (L x) = S.axialFlow a1 a2 (endMap x) := by
      rw [hL_x]; exact haxial θ₁ θ₂ x hx
    have hderivL : ∀ v : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (endMap ∘ L) x v =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (L x) (L v) := fun v => by
      have h := congrArg (fun M => M v)
        (mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) x hmd_endL hmd_L)
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (endMap ∘ L) x v =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (L x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) L x v) at h
      rw [mfderiv_eq_fderiv_apply, L.fderiv] at h
      exact h
    have hderivR : ∀ v : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow a1 a2 ∘ endMap) x v =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow a1 a2) (endMap x)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x v) := fun v =>
      congrArg (fun M => M v)
        (mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) x hmd_ax hmd_endx)
    have hm_ev := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) heq_nhds
    have hdeq : ∀ v : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (L x) (L v) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow a1 a2) (endMap x)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x v) := fun v => by
      rw [← hderivL v, ← hderivR v]
      exact congrArg (fun M => M v) hm_ev
    have hL_single : ∀ j : Fin 5, L (Pi.single j 1) = ∑ k : Fin 5, A5 k j • Pi.single k 1 := fun j => by
      ext r
      simp [L, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    ext i j
    have hform : S.g.form (endMap (axialRot5 θ₁ θ₂ x))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x) (L (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x) (L (Pi.single j 1))) =
        g5 x i j := by
      have hiso := S.axial_isom a1 a2 (endMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single j 1))
      have hgoalL : S.g.form (endMap (L x))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (L x) (L (Pi.single i 1)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (L x) (L (Pi.single j 1))) = g5 x i j := by
        rw [hdeq (Pi.single i 1), hdeq (Pi.single j 1)]
        generalize endMap (L x) = q at hptL ⊢
        subst hptL
        exact hiso
      generalize L x = y at hL_x hgoalL
      subst hL_x
      exact hgoalL
    have hsum_d : ∀ c : Fin 5 → ℝ,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x)
          (∑ k : Fin 5, c k • Pi.single k 1) =
        ∑ k : Fin 5, c k •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x) (Pi.single k 1) := fun c => by
      let D := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x)
      change D (∑ k : Fin 5, c k • Pi.single k 1) = ∑ k : Fin 5, c k • D (Pi.single k 1)
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => D.map_smul (c k) (Pi.single k 1)
    have hsi := hsum_d (fun k => A5 k i)
    have hsj := hsum_d (fun k => A5 k j)
    rw [hL_single i, hL_single j] at hform
    have hform2 : S.g.form (endMap (axialRot5 θ₁ θ₂ x))
        (∑ k : Fin 5, A5 k i •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x) (Pi.single k 1))
        (∑ k : Fin 5, A5 k j •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 θ₁ θ₂ x) (Pi.single k 1)) =
        g5 x i j :=
      (congrArg₂ (fun v w => S.g.form (endMap (axialRot5 θ₁ θ₂ x)) v w) hsi hsj).symm.trans hform
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul] at hform2
    rw [← hform2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, g5,
      endPullbackMetric, A5]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have hvac_Rc : ∀ Z ∈ Asymptotics.ext4 R_c, Asymptotics.ricci5 g4 Z = 0 :=
    ricci5_eq_zero_of_vacuum_localDiffeo S hsm_map hstat hdiffeo
  -- 2. Choose `R₀ ≥ max R_c 10` so `|g5 x i j - mink5 i j| ≤ 1/64` and `‖fderiv (g5 · i j) x‖ ≤ 1/(64 * r)`
  have hR_pair : ∀ i j : Fin 5, ∃ R : ℝ, max R_c 10 ≤ R ∧
      ∀ x : Coord5, R < spatialRadius x →
        |g5 x i j - Asymptotics.mink5 i j| ≤ 1 / 64 ∧
        ‖fderiv ℝ (fun y => g5 y i j) x‖ ≤ (1 / 64) * (spatialRadius x)⁻¹ := by
    intro i j
    obtain ⟨C0, hC0⟩ := hdec i j 0
    obtain ⟨C1, hC1⟩ := hdec i j 1
    obtain ⟨R0, hR0_ge, hR0⟩ := rpow_neg_eventually_le hα C0 (1 / 64) (by norm_num)
    obtain ⟨R1, hR1_ge, hR1⟩ := rpow_neg_eventually_le hα C1 (1 / 64) (by norm_num)
    refine ⟨max (max R_c 10) (max R0 R1), le_max_left _ _, fun x hx => ?_⟩
    have hx_Rc : R_c < spatialRadius x :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx_R0 : R0 < spatialRadius x :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx_R1 : R1 < spatialRadius x :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hr_pos : 0 < spatialRadius x := lt_trans hR_c hx_Rc
    refine ⟨?_, ?_⟩
    · have h0 := hC0 x hx_Rc
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      simp only [Nat.cast_zero, sub_zero] at h0
      exact le_trans h0 (hR0 (spatialRadius x) hx_R0)
    · have h1 := hC1 x hx_Rc
      rw [norm_iteratedFDeriv_one] at h1
      have hfd_eq : fderiv ℝ (fun y => g5 y i j - Asymptotics.mink5 i j) x =
          fderiv ℝ (fun y => g5 y i j) x := by
        have hd := ((hsm_Rc i j).contDiffAt (hopen_Rc.mem_nhds hx_Rc)).differentiableAt (by simp)
        exact (hd.hasFDerivAt.sub_const (Asymptotics.mink5 i j)).fderiv
      rw [hfd_eq] at h1
      change ‖fderiv ℝ (fun y => g5 y i j) x‖ ≤ C1 * (spatialRadius x) ^ (-α - (1 : ℕ)) at h1
      have hrpow : (spatialRadius x) ^ (-α - (1 : ℕ)) =
          (spatialRadius x) ^ (-α) * (spatialRadius x)⁻¹ := by
        rw [Nat.cast_one, sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg_one]
      rw [hrpow, ← mul_assoc] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (hR1 (spatialRadius x) hx_R1) (inv_nonneg.mpr hr_pos.le))
  choose R_ij hR_ij_ge hR_ij_bd using hR_pair
  let R₀ : ℝ := max (max R_c 10)
    (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 5 × Fin 5 => R_ij p.1 p.2)
  have hR₀_ge_Rc : R_c ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₀_ge_10 : 10 ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_bd : ∀ i j : Fin 5, ∀ x : Coord5, R₀ < spatialRadius x →
      |g5 x i j - Asymptotics.mink5 i j| ≤ 1 / 64 ∧
      ‖fderiv ℝ (fun y => g5 y i j) x‖ ≤ (1 / 64) * (spatialRadius x)⁻¹ := by
    intro i j x hx
    have hle : R_ij i j ≤ R₀ :=
      le_trans (Finset.le_sup' (fun p : Fin 5 × Fin 5 => R_ij p.1 p.2) (Finset.mem_univ (i, j)))
        (le_max_right _ _)
    exact hR_ij_bd i j x (lt_of_le_of_lt hle hx)
  -- 3. Restrict `hsm`, `hdec`, `hsymm`, `hinv`, `hcirc`, `hvac` to `R₀`
  have hdom_sub : endDomain R₀ ⊆ endDomain R_c := fun x hx => lt_of_le_of_lt hR₀_ge_Rc hx
  have hsm_R₀ : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun x => g5 x i j) (endDomain R₀) :=
    fun i j => (hsm_Rc i j).mono hdom_sub
  have hdec_R₀ : ∀ i j : Fin 5,
      Asymptotics.SmoothAsymptoticDecay α R₀ (fun x => g5 x i j - Asymptotics.mink5 i j) := by
    intro i j k
    obtain ⟨C, hC⟩ := hdec i j k
    exact ⟨C, fun x hx => hC x (lt_of_le_of_lt hR₀_ge_Rc hx)⟩
  have hsymm_R₀ : ∀ x ∈ endDomain R₀, (g5 x)ᵀ = g5 x := fun x hx => hsymm_Rc x (hdom_sub hx)
  have hinv_R₀ : ∀ θ₁ θ₂, ∀ x ∈ endDomain R₀,
      (Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂))ᵀ * g5 (axialRot5 θ₁ θ₂ x) *
        Asymptotics.liftMat4 (Asymptotics.blockRot θ₁ θ₂) = g5 x :=
    fun θ₁ θ₂ x hx => hinv_Rc θ₁ θ₂ x (hdom_sub hx)
  have hcirc_R₀ : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R₀ < Asymptotics.rad2 p q₀ →
      ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
        g5 (Asymptotics.embed4 (Asymptotics.sliceVec p q₀)) i j = 0 :=
    fun p q₀ hp hq hr => hcirc p q₀ hp hq (lt_of_le_of_lt hR₀_ge_Rc hr)
  have hvac_R₀ : ∀ Z ∈ Asymptotics.ext4 R₀, Asymptotics.ricci5 g4 Z = 0 :=
    fun Z hZ => hvac_Rc Z (lt_of_le_of_lt hR₀_ge_Rc hZ)
  -- 4. Define the polar 2D slice `σ(p, q₀) = endMap ![0, p, 0, q₀, 0]` and relate Killing fields
  have hslice_rad : ∀ z : Plane, spatialRadius (sliceCLM z) = Asymptotics.rad2 z.1 z.2 := sliceCLM_rad
  have hslice_dir0 : sliceCLM (dir 0) = Pi.single 1 1 := sliceCLM_dir0
  have hslice_dir1 : sliceCLM (dir 1) = Pi.single 3 1 := sliceCLM_dir1
  let σ : Plane → S.M := fun z => endMap (sliceCLM z)
  let U_inf : Set Plane := {z : Plane | 0 < z.1 ∧ 0 < z.2 ∧ R₀ < Asymptotics.rad2 z.1 z.2}
  obtain ⟨hU_open, hU_conn⟩ := isOpen_and_isConnected_outerQuadrant hR₀_pos
  -- Tangent vectors of `endMap` vs Killing fields `(T, Φ_eff₁, Φ_eff₂)` on `sliceCLM z`
  let Φ_eff₁ : ∀ p : S.M, TangentSpace 𝓘(ℝ, Coord5) p := fun p =>
    (c2.basis 0 0 : ℝ) • S.Φ₁ p + (c2.basis 1 0 : ℝ) • S.Φ₂ p
  let Φ_eff₂ : ∀ p : S.M, TangentSpace 𝓘(ℝ, Coord5) p := fun p =>
    (c2.basis 0 1 : ℝ) • S.Φ₁ p + (c2.basis 1 1 : ℝ) • S.Φ₂ p
  have hT_vec : ∀ z : Plane, R_c < Asymptotics.rad2 z.1 z.2 →
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 0 1) = S.T (σ z) := by
    intro z hz
    have hmem : sliceCLM z ∈ endDomain R_c := by change R_c < spatialRadius (sliceCLM z); rwa [hslice_rad]
    have h1 : (fun s : ℝ => endMap (timeShift5 s (sliceCLM z))) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => S.stationFlow s (σ z)) := by
      filter_upwards with s
      have hsr : spatialRadius (sliceCLM z) = Asymptotics.rad2 z.1 z.2 := hslice_rad z
      exact hstat s (sliceCLM z) (hsr.symm ▸ hz)
    have hmd_end := (hsm_map.contMDiffAt (hopen_Rc.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hts : HasFDerivAt (fun s : ℝ => timeShift5 s (sliceCLM z))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single (0 : Fin 5) (1 : ℝ))) 0 := by
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) (sliceCLM z) (0 : ℝ)).add
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (Pi.single (0 : Fin 5) (1 : ℝ)))
      rwa [zero_add] at h0
    have hmd_ts : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => timeShift5 s (sliceCLM z)) 0 :=
      hts.differentiableAt.mdifferentiableAt
    have hts0 : timeShift5 0 (sliceCLM z) = sliceCLM z := by simp [timeShift5]
    have hchain := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
        (f := fun s : ℝ => timeShift5 s (sliceCLM z)) (g := endMap) 0 (hts0.symm ▸ hmd_end) hmd_ts)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => endMap (timeShift5 s (sliceCLM z))) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (timeShift5 0 (sliceCLM z))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => timeShift5 s (sliceCLM z)) 0 (1 : ℝ)) at hchain
    have h1d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => timeShift5 s (sliceCLM z)) 0 (1 : ℝ) =
        Pi.single 0 1 := by
      rw [mfderiv_eq_fderiv_apply, hts.fderiv]; simp; rfl
    rw [h1d] at hchain
    have hleft : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s : ℝ => endMap (timeShift5 s (sliceCLM z))) 0 (1 : ℝ) =
        S.T (σ z) := by
      have hm := congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) h1)
      have h0 : endMap (timeShift5 0 (sliceCLM z)) = σ z := by rw [hts0]
      have hT := S.T_gen (σ z)
      generalize endMap (timeShift5 0 (sliceCLM z)) = q at h0 hm ⊢
      subst h0
      exact hm.trans hT.symm
    have h2 := hchain.symm.trans hleft
    generalize hq : timeShift5 0 (sliceCLM z) = q at hts0 h2
    subst hts0
    exact h2
  have hΦ_vec1 : ∀ z : Plane, R_c < Asymptotics.rad2 z.1 z.2 →
      z.1 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 2 1) = Φ_eff₁ (σ z) := by
    intro z hz
    have hmem : sliceCLM z ∈ endDomain R_c := by change R_c < spatialRadius (sliceCLM z); rwa [hslice_rad]
    have hrot0 : axialRot5 0 0 (sliceCLM z) = sliceCLM z := by
      ext i; fin_cases i <;> simp [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec]
    have hrot_fd : HasFDerivAt (fun θ : ℝ => axialRot5 θ 0 (sliceCLM z))
        (ContinuousLinearMap.pi fun i =>
          (ContinuousLinearMap.id ℝ ℝ).smulRight ((z.1 • Pi.single (2 : Fin 5) (1 : ℝ)) i)) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · simpa [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec] using
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ))
      · have h := ((Real.hasDerivAt_cos (0 : ℝ)).mul_const z.1).hasFDerivAt
        convert h using 1
        · funext θ; simp [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec]
        · ext; simp
      · have h := ((Real.hasDerivAt_sin (0 : ℝ)).mul_const z.1).hasFDerivAt
        convert h using 1
        · funext θ; simp [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec]
        · ext; simp [mul_comm]
      · simpa [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec] using
          (hasFDerivAt_const (𝕜 := ℝ) z.2 (0 : ℝ))
      · simpa [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec] using
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ))
    have hmd_end := (hsm_map.contMDiffAt (hopen_Rc.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hchain := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
        (f := fun θ : ℝ => axialRot5 θ 0 (sliceCLM z)) (g := endMap) 0
        (hrot0.symm ▸ hmd_end) hrot_fd.differentiableAt.mdifferentiableAt)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => endMap (axialRot5 θ 0 (sliceCLM z))) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 0 0 (sliceCLM z))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 θ 0 (sliceCLM z)) 0 (1 : ℝ)) at hchain
    have h1d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 θ 0 (sliceCLM z)) 0 (1 : ℝ) =
        z.1 • Pi.single (2 : Fin 5) (1 : ℝ) := by
      rw [mfderiv_eq_fderiv_apply, hrot_fd.fderiv]; funext i; simp; rfl
    rw [h1d] at hchain
    have hleft : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => endMap (axialRot5 θ 0 (sliceCLM z))) 0 (1 : ℝ) =
        Φ_eff₁ (σ z) := by
      rcases c2.basis_std_or_swap with hB | hB
      · have h1 : (fun θ : ℝ => endMap (axialRot5 θ 0 (sliceCLM z))) =ᶠ[𝓝 (0 : ℝ)]
            (fun θ : ℝ => S.axialFlow θ 0 (σ z)) := by
          filter_upwards with θ
          simpa [hB] using haxial θ 0 (sliceCLM z) (hslice_rad z ▸ hz)
        have hm := congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) h1)
        have h0 : endMap (axialRot5 0 0 (sliceCLM z)) = σ z := by rw [hrot0]
        have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow θ 0 (σ z)) 0 (1 : ℝ) =
            Φ_eff₁ (σ z) := by
          have hΦ : Φ_eff₁ (σ z) = S.Φ₁ (σ z) := by simp [Φ_eff₁, hB]
          rw [hΦ]
          exact (S.Φ₁_gen (σ z)).symm
        generalize endMap (axialRot5 0 0 (sliceCLM z)) = q at h0 hm ⊢
        subst h0; exact hm.trans hgen
      · have h1 : (fun θ : ℝ => endMap (axialRot5 θ 0 (sliceCLM z))) =ᶠ[𝓝 (0 : ℝ)]
            (fun θ : ℝ => S.axialFlow 0 θ (σ z)) := by
          filter_upwards with θ
          simpa [hB, Bridges.angularSwapMat] using haxial θ 0 (sliceCLM z) (hslice_rad z ▸ hz)
        have hm := congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) h1)
        have h0 : endMap (axialRot5 0 0 (sliceCLM z)) = σ z := by rw [hrot0]
        have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow 0 θ (σ z)) 0 (1 : ℝ) =
            Φ_eff₁ (σ z) := by
          have hΦ : Φ_eff₁ (σ z) = S.Φ₂ (σ z) := by simp [Φ_eff₁, hB, Bridges.angularSwapMat]
          rw [hΦ]
          exact (S.Φ₂_gen (σ z)).symm
        generalize endMap (axialRot5 0 0 (sliceCLM z)) = q at h0 hm ⊢
        subst h0; exact hm.trans hgen
    have hcomb : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (z.1 • Pi.single 2 1) =
        Φ_eff₁ (σ z) := by
      have h2 := hchain.symm.trans hleft
      generalize axialRot5 0 0 (sliceCLM z) = y at hrot0 h2
      subst hrot0
      exact h2
    exact ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)).map_smul z.1 (Pi.single 2 1)).symm.trans hcomb
  have hΦ_vec2 : ∀ z : Plane, R_c < Asymptotics.rad2 z.1 z.2 →
      z.2 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 4 1) = Φ_eff₂ (σ z) := by
    intro z hz
    have hmem : sliceCLM z ∈ endDomain R_c := by change R_c < spatialRadius (sliceCLM z); rwa [hslice_rad]
    have hrot0 : axialRot5 0 0 (sliceCLM z) = sliceCLM z := by
      ext i; fin_cases i <;> simp [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec]
    have hrot_fd : HasFDerivAt (fun θ : ℝ => axialRot5 0 θ (sliceCLM z))
        (ContinuousLinearMap.pi fun i =>
          (ContinuousLinearMap.id ℝ ℝ).smulRight ((z.2 • Pi.single (4 : Fin 5) (1 : ℝ)) i)) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · simpa [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec] using
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ))
      · simpa [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec] using
          (hasFDerivAt_const (𝕜 := ℝ) z.1 (0 : ℝ))
      · simpa [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec] using
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ))
      · have h := ((Real.hasDerivAt_cos (0 : ℝ)).mul_const z.2).hasFDerivAt
        convert h using 1
        · funext θ; simp [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec]
        · ext; simp
      · have h := ((Real.hasDerivAt_sin (0 : ℝ)).mul_const z.2).hasFDerivAt
        convert h using 1
        · funext θ; simp [axialRot5, sliceCLM, Asymptotics.embed4, Asymptotics.sliceVec]
        · ext; simp [mul_comm]
    have hmd_end := (hsm_map.contMDiffAt (hopen_Rc.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hchain := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
        (f := fun θ : ℝ => axialRot5 0 θ (sliceCLM z)) (g := endMap) 0
        (hrot0.symm ▸ hmd_end) hrot_fd.differentiableAt.mdifferentiableAt)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => endMap (axialRot5 0 θ (sliceCLM z))) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (axialRot5 0 0 (sliceCLM z))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 0 θ (sliceCLM z)) 0 (1 : ℝ)) at hchain
    have h1d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => axialRot5 0 θ (sliceCLM z)) 0 (1 : ℝ) =
        z.2 • Pi.single (4 : Fin 5) (1 : ℝ) := by
      rw [mfderiv_eq_fderiv_apply, hrot_fd.fderiv]; funext i; simp; rfl
    rw [h1d] at hchain
    have hleft : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => endMap (axialRot5 0 θ (sliceCLM z))) 0 (1 : ℝ) =
        Φ_eff₂ (σ z) := by
      rcases c2.basis_std_or_swap with hB | hB
      · have h1 : (fun θ : ℝ => endMap (axialRot5 0 θ (sliceCLM z))) =ᶠ[𝓝 (0 : ℝ)]
            (fun θ : ℝ => S.axialFlow 0 θ (σ z)) := by
          filter_upwards with θ
          simpa [hB] using haxial 0 θ (sliceCLM z) (hslice_rad z ▸ hz)
        have hm := congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) h1)
        have h0 : endMap (axialRot5 0 0 (sliceCLM z)) = σ z := by rw [hrot0]
        have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow 0 θ (σ z)) 0 (1 : ℝ) =
            Φ_eff₂ (σ z) := by
          have hΦ : Φ_eff₂ (σ z) = S.Φ₂ (σ z) := by simp [Φ_eff₂, hB]
          rw [hΦ]
          exact (S.Φ₂_gen (σ z)).symm
        generalize endMap (axialRot5 0 0 (sliceCLM z)) = q at h0 hm ⊢
        subst h0; exact hm.trans hgen
      · have h1 : (fun θ : ℝ => endMap (axialRot5 0 θ (sliceCLM z))) =ᶠ[𝓝 (0 : ℝ)]
            (fun θ : ℝ => S.axialFlow θ 0 (σ z)) := by
          filter_upwards with θ
          simpa [hB, Bridges.angularSwapMat] using haxial 0 θ (sliceCLM z) (hslice_rad z ▸ hz)
        have hm := congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) h1)
        have h0 : endMap (axialRot5 0 0 (sliceCLM z)) = σ z := by rw [hrot0]
        have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow θ 0 (σ z)) 0 (1 : ℝ) =
            Φ_eff₂ (σ z) := by
          have hΦ : Φ_eff₂ (σ z) = S.Φ₁ (σ z) := by simp [Φ_eff₂, hB, Bridges.angularSwapMat]
          rw [hΦ]
          exact (S.Φ₁_gen (σ z)).symm
        generalize endMap (axialRot5 0 0 (sliceCLM z)) = q at h0 hm ⊢
        subst h0; exact hm.trans hgen
    have hcomb : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (z.2 • Pi.single 4 1) =
        Φ_eff₂ (σ z) := by
      have h2 := hchain.symm.trans hleft
      generalize axialRot5 0 0 (sliceCLM z) = y at hrot0 h2
      subst hrot0
      exact h2
    exact ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)).map_smul z.2 (Pi.single 4 1)).symm.trans hcomb
  -- 5. Match `c2.w.g (c2.orbitMap (σ z)) = gramPol g4 z.1 z.2` and `σ z ∈ regularExterior S`
  have hgram_match_all : ∀ z : Plane, R_c < Asymptotics.rad2 z.1 z.2 →
      c2.w.g (c2.orbitMap (σ z)) = Asymptotics.gramPol g4 z.1 z.2 := by
    intro z hz
    have hmem_dom : sliceCLM z ∈ endDomain R_c := by
      change R_c < spatialRadius (sliceCLM z); rwa [hslice_rad]
    have hmem_ext_z : σ z ∈ S.exterior := hmem_ext (sliceCLM z) hmem_dom
    rw [c2.gram_pullback (σ z) hmem_ext_z]
    let Keff : Fin 3 → TangentSpace 𝓘(ℝ, Coord5) (σ z) := ![S.T (σ z), Φ_eff₁ (σ z), Φ_eff₂ (σ z)]
    have hP_gram : ∀ i j : Fin 3,
        ((killingBasisMatrix 1 c2.basis)ᵀ * S.killingGram (σ z) * killingBasisMatrix 1 c2.basis) i j =
        S.g.form (σ z) (Keff i) (Keff j) :=
      killingBasisMatrix_gram_entry S c2.basis_std_or_swap (σ z)
    have hT := hT_vec z hz
    have h1 := hΦ_vec1 z hz
    have h2 := hΦ_vec2 z hz
    have hKeff : ∀ i : Fin 3, Keff i =
        (![(1 : ℝ), z.1, z.2] i) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single (Asymptotics.symIdx i) 1) := by
      intro i
      fin_cases i
      · simp [Keff, Asymptotics.symIdx, hT]
      · simp [Keff, Asymptotics.symIdx, h1]
      · simp [Keff, Asymptotics.symIdx, h2]
    ext i j
    rw [hP_gram i j, hKeff i, hKeff j]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    simp only [Asymptotics.gramPol, Asymptotics.gramS, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply]
    change ![1, z.1, z.2] j * (![1, z.1, z.2] i *
      g4 (Asymptotics.sliceVec z.1 z.2) (Asymptotics.symIdx i) (Asymptotics.symIdx j)) = _
    ring
  have hσ_reg : ∀ z ∈ U_inf, σ z ∈ regularExterior S := by
    intro z hz
    have hz_Rc : R_c < Asymptotics.rad2 z.1 z.2 := lt_of_le_of_lt hR₀_ge_Rc hz.2.2
    have hmem_dom : sliceCLM z ∈ endDomain R_c := by
      change R_c < spatialRadius (sliceCLM z); rwa [hslice_rad]
    refine ⟨hmem_ext (sliceCLM z) hmem_dom, fun c hc => ?_⟩
    have h1 := hΦ_vec1 z hz_Rc
    have h2 := hΦ_vec2 z hz_Rc
    let D := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)
    have hinj : Function.Injective D := (hdiffeo (sliceCLM z) hmem_dom).1
    let e2 : TangentSpace 𝓘(ℝ, Coord5) (sliceCLM z) := Pi.single 2 1
    let e4 : TangentSpace 𝓘(ℝ, Coord5) (sliceCLM z) := Pi.single 4 1
    rcases c2.basis_std_or_swap with hB | hB
    · have hΦ1 : S.Φ₁ (σ z) = D (z.1 • e2) := by
        rw [D.map_smul]; simpa [Φ_eff₁, hB, D, e2] using h1.symm
      have hΦ2 : S.Φ₂ (σ z) = D (z.2 • e4) := by
        rw [D.map_smul]; simpa [Φ_eff₂, hB, D, e4] using h2.symm
      have hzero : (c 0 • (z.1 • e2) + c 1 • (z.2 • e4) : TangentSpace 𝓘(ℝ, Coord5) (sliceCLM z)) = 0 := by
        apply hinj
        rw [D.map_add, D.map_smul (c 0), D.map_smul (c 1), D.map_zero, ← hΦ1, ← hΦ2]
        exact hc
      ext k; fin_cases k
      · dsimp
        have h2' : c 0 * z.1 = 0 := by
          have h := congrFun hzero 2
          change c 0 * (z.1 * (Pi.single (2 : Fin 5) (1 : ℝ) : Coord5) 2) +
            c 1 * (z.2 * (Pi.single (4 : Fin 5) (1 : ℝ) : Coord5) 2) = 0 at h
          simpa using h
        exact (mul_eq_zero.mp h2').resolve_right hz.1.ne'
      · dsimp
        have h4' : c 1 * z.2 = 0 := by
          have h := congrFun hzero 4
          change c 0 * (z.1 * (Pi.single (2 : Fin 5) (1 : ℝ) : Coord5) 4) +
            c 1 * (z.2 * (Pi.single (4 : Fin 5) (1 : ℝ) : Coord5) 4) = 0 at h
          simpa using h
        exact (mul_eq_zero.mp h4').resolve_right hz.2.1.ne'
    · have hΦ2 : S.Φ₂ (σ z) = D (z.1 • e2) := by
        rw [D.map_smul]; simpa [Φ_eff₁, hB, Bridges.angularSwapMat, D, e2] using h1.symm
      have hΦ1 : S.Φ₁ (σ z) = D (z.2 • e4) := by
        rw [D.map_smul]; simpa [Φ_eff₂, hB, Bridges.angularSwapMat, D, e4] using h2.symm
      have hzero : (c 0 • (z.2 • e4) + c 1 • (z.1 • e2) : TangentSpace 𝓘(ℝ, Coord5) (sliceCLM z)) = 0 := by
        apply hinj
        rw [D.map_add, D.map_smul (c 0), D.map_smul (c 1), D.map_zero, ← hΦ1, ← hΦ2]
        exact hc
      ext k; fin_cases k
      · dsimp
        have h4' : c 0 * z.2 = 0 := by
          have h := congrFun hzero 4
          change c 0 * (z.2 * (Pi.single (4 : Fin 5) (1 : ℝ) : Coord5) 4) +
            c 1 * (z.1 * (Pi.single (2 : Fin 5) (1 : ℝ) : Coord5) 4) = 0 at h
          simpa using h
        exact (mul_eq_zero.mp h4').resolve_right hz.2.1.ne'
      · dsimp
        have h2' : c 1 * z.1 = 0 := by
          have h := congrFun hzero 2
          change c 0 * (z.2 * (Pi.single (4 : Fin 5) (1 : ℝ) : Coord5) 2) +
            c 1 * (z.1 * (Pi.single (2 : Fin 5) (1 : ℝ) : Coord5) 2) = 0 at h
          simpa using h
        exact (mul_eq_zero.mp h2').resolve_right hz.1.ne'
  have hy_eq : ∀ z ∈ U_inf, (c2.orbitMap (σ z)).1 = Asymptotics.areaPol g4 z.1 z.2 := by
    intro z hz
    have hreg := hσ_reg z hz
    rw [orbitMap_y_eq_doubledArea S c1 c2 hreg, ← det_gram_eq S c1 c2 hreg.1,
      hgram_match_all z (lt_of_le_of_lt hR₀_ge_Rc hz.2.2)]
    rfl
  -- 6. Compute `sectionSchurMetric S σ z` on `U_inf` via circularity `hcirc_R₀`
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ U_inf :=
    hsm_map.comp sliceCLM.contDiff.contMDiff.contMDiffOn fun z hz => by
      change R_c < spatialRadius (sliceCLM z)
      rw [hslice_rad]; exact lt_of_le_of_lt hR₀_ge_Rc hz.2.2
  have hσ_deriv : ∀ z ∈ U_inf, ∀ α : Fin 2,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)
          (Pi.single (if α = 0 then 1 else 3) 1) := by
    intro z hz α
    have hmem : sliceCLM z ∈ endDomain R_c := by
      change R_c < spatialRadius (sliceCLM z); rw [hslice_rad]; exact lt_of_le_of_lt hR₀_ge_Rc hz.2.2
    have hmd1 := (hsm_map.contMDiffAt (hopen_Rc.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hmd2 := sliceCLM.differentiableAt (x := z) |>.mdifferentiableAt
    have hch := congrArg (fun L => L (dir α))
      (mfderiv_comp (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) z hmd1 hmd2)
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) sliceCLM z (dir α)) at hch
    have hlin_s : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) sliceCLM z (dir α) = sliceCLM (dir α) := by
      rw [mfderiv_eq_fderiv_apply, sliceCLM.fderiv]
    rw [hlin_s] at hch
    rw [hch]
    fin_cases α
    · simpa using congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)) hslice_dir0
    · simpa using congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z)) hslice_dir1
  have hschur_eq : ∀ z ∈ U_inf,
      sectionSchurMetric S σ z =
        !![Asymptotics.baseQ11 g4 z.1 z.2, Asymptotics.baseQ12 g4 z.1 z.2;
           Asymptotics.baseQ12 g4 z.1 z.2, Asymptotics.baseQ22 g4 z.1 z.2] := by
    intro z hz
    have hz_Rc : R_c < Asymptotics.rad2 z.1 z.2 := lt_of_le_of_lt hR₀_ge_Rc hz.2.2
    have hC0 : Matrix.of (fun (i : Fin 3) (α : Fin 2) =>
        S.g.form (σ z) (![S.T (σ z), S.Φ₁ (σ z), S.Φ₂ (σ z)] i)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α))) = 0 := by
      have hT := hT_vec z hz_Rc
      have h1 := hΦ_vec1 z hz_Rc
      have h2 := hΦ_vec2 z hz_Rc
      have hc0 : ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
          S.g.form (σ z)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single j 1)) = 0 :=
        hcirc_R₀ z.1 z.2 hz.1.le hz.2.1.le hz.2.2
      ext i α
      simp only [Matrix.of_apply, Matrix.zero_apply]
      rw [hσ_deriv z hz α]
      have hα_mem : (if α = 0 then (1 : Fin 5) else 3) ∈ ({1, 3} : Finset (Fin 5)) := by
        fin_cases α <;> decide
      fin_cases i
      · dsimp; rw [← hT]; exact hc0 0 (by decide) _ hα_mem
      · dsimp
        rcases c2.basis_std_or_swap with hB | hB
        · have hΦ1 : S.Φ₁ (σ z) =
              z.1 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 2 1) := by
            simpa [Φ_eff₁, hB] using h1.symm
          rw [hΦ1, map_smul, _root_.smul_apply, smul_eq_mul, hc0 2 (by decide) _ hα_mem, mul_zero]
        · have hΦ1 : S.Φ₁ (σ z) =
              z.2 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 4 1) := by
            simpa [Φ_eff₂, hB, Bridges.angularSwapMat] using h2.symm
          rw [hΦ1, map_smul, _root_.smul_apply, smul_eq_mul, hc0 4 (by decide) _ hα_mem, mul_zero]
      · dsimp
        rcases c2.basis_std_or_swap with hB | hB
        · have hΦ2 : S.Φ₂ (σ z) =
              z.2 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 4 1) := by
            simpa [Φ_eff₂, hB] using h2.symm
          rw [hΦ2, map_smul, _root_.smul_apply, smul_eq_mul, hc0 4 (by decide) _ hα_mem, mul_zero]
        · have hΦ2 : S.Φ₂ (σ z) =
              z.1 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap (sliceCLM z) (Pi.single 2 1) := by
            simpa [Φ_eff₁, hB, Bridges.angularSwapMat] using h1.symm
          rw [hΦ2, map_smul, _root_.smul_apply, smul_eq_mul, hc0 2 (by decide) _ hα_mem, mul_zero]
    dsimp only [sectionSchurMetric]
    rw [hC0]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    ext α β
    simp only [Matrix.of_apply]
    rw [hσ_deriv z hz α, hσ_deriv z hz β]
    fin_cases α <;> fin_cases β
    · rfl
    · rfl
    · exact S.g.symmetric _ _ _
    · rfl
  have hq_pos : ∀ z ∈ U_inf, WeylMap.IsPosDef2 (sectionSchurMetric S σ z) := by
    intro z hz
    rw [hschur_eq z hz]
    have hx_R₀ : R₀ < spatialRadius (sliceCLM z) := by rw [hslice_rad]; exact hz.2.2
    have h11 := (hR₀_bd 1 1 (sliceCLM z) hx_R₀).1
    have h33 := (hR₀_bd 3 3 (sliceCLM z) hx_R₀).1
    have h13 := (hR₀_bd 1 3 (sliceCLM z) hx_R₀).1
    have hm11 : Asymptotics.mink5 1 1 = 1 := by simp [Asymptotics.mink5]
    have hm33 : Asymptotics.mink5 3 3 = 1 := by simp [Asymptotics.mink5]
    have hm13 : Asymptotics.mink5 1 3 = 0 := by simp [Asymptotics.mink5]
    rw [hm11, abs_le] at h11
    rw [hm33, abs_le] at h33
    rw [hm13, sub_zero, abs_le] at h13
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · change 0 < g5 (sliceCLM z) 1 1; linarith
    · rw [Matrix.det_fin_two]
      change 0 < g5 (sliceCLM z) 1 1 * g5 (sliceCLM z) 3 3 -
        g5 (sliceCLM z) 1 3 * g5 (sliceCLM z) 1 3
      nlinarith
  have hq_cont : ∀ a b : Fin 2, ContinuousOn (fun z => sectionSchurMetric S σ z a b) U_inf := by
    intro a b
    have hbase : ContinuousOn (fun z =>
        (!![Asymptotics.baseQ11 g4 z.1 z.2, Asymptotics.baseQ12 g4 z.1 z.2;
            Asymptotics.baseQ12 g4 z.1 z.2, Asymptotics.baseQ22 g4 z.1 z.2] : WeylMap.BaseMat) a b)
        U_inf := by
      have hg_cont : ∀ i j : Fin 5, ContinuousOn (fun z : Plane => g5 (sliceCLM z) i j) U_inf :=
        fun i j => ((hsm_R₀ i j).continuousOn).comp sliceCLM.continuous.continuousOn fun z hz => by
          change R₀ < spatialRadius (sliceCLM z); rw [hslice_rad]; exact hz.2.2
      fin_cases a <;> fin_cases b
      · exact hg_cont 1 1
      · exact hg_cont 1 3
      · exact hg_cont 1 3
      · exact hg_cont 3 3
    exact hbase.congr fun z hz => by rw [hschur_eq z hz]
  -- 7. Apply `hodge_pullback_general` on `U_inf` to get global constant sign `sgn ∈ {1, -1}`
  obtain ⟨hcomp_sm, sgn, hsgn_pm, hhodge⟩ :=
    hodge_pullback_general S c1 c2 hU_open hU_conn hσ_sm hσ_reg hq_pos hq_cont
  -- 8. Rule out `sgn = -1` via far-left rod `c2.ends_far .left`
  have hsgn_one : sgn = 1 :=
    adapted_end_hodge_pos_sign S c1 c2 hR_c hR₀_ge_Rc hR₀_ge_10 hsm_map hmem_ext hU_open
      hsm_R₀ hR₀_bd hΦ_vec1 hgram_match_all hy_eq hschur_eq hq_pos hcomp_sm hsgn_pm hhodge
  -- 9. Conclude via `Asymptotics.weyl_asymptotics_and_far_of_vacuum_end`
  have haxis_cont : ∀ x : ℝ, (∑ s ∈ c2.e.endpoints, |s|) < |x| → ContinuousAt c2.w.g (0, x) := by
    intro x hx
    have hnot : x ∉ c2.e.endpoints := fun hmem => by
      have hle : |x| ≤ ∑ s ∈ c2.e.endpoints, |s| :=
        Finset.single_le_sum (f := fun s => |s|) (fun _ _ => abs_nonneg _) hmem
      linarith
    exact (WeylMap.simpleKernel_of_rodFactorization (c2.openRods x hnot)).continuous
  let x_pol : ℝ → ℝ → ℝ := fun p q₀ => (c2.orbitMap (σ (p, q₀))).2
  have hx_deriv : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R₀ < Asymptotics.rad2 p q₀ →
      HasDerivAt (fun s => x_pol s q₀)
        (-(Asymptotics.baseQ11 g4 p q₀ * deriv (fun t => Asymptotics.areaPol g4 p t) q₀ -
            Asymptotics.baseQ12 g4 p q₀ * deriv (fun s => Asymptotics.areaPol g4 s q₀) p) /
          Real.sqrt (Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ -
            (Asymptotics.baseQ12 g4 p q₀) ^ 2)) p ∧
      HasDerivAt (fun t => x_pol p t)
        ((Asymptotics.baseQ22 g4 p q₀ * deriv (fun s => Asymptotics.areaPol g4 s q₀) p -
            Asymptotics.baseQ12 g4 p q₀ * deriv (fun t => Asymptotics.areaPol g4 p t) q₀) /
          Real.sqrt (Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ -
            (Asymptotics.baseQ12 g4 p q₀) ^ 2)) q₀ := by
    intro p q₀ hp hq hr
    have hmem : ((p, q₀) : Plane) ∈ U_inf := ⟨hp, hq, hr⟩
    have hdiff_x : DifferentiableAt ℝ (fun z => (c2.orbitMap (σ z)).2) (p, q₀) :=
      ((contDiff_snd.comp_contDiffOn hcomp_sm).contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by simp)
    have hdiff_y : DifferentiableAt ℝ (fun z => (c2.orbitMap (σ z)).1) (p, q₀) :=
      ((contDiff_fst.comp_contDiffOn hcomp_sm).contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by simp)
    have hy_ev : (fun z => (c2.orbitMap (σ z)).1) =ᶠ[𝓝 (p, q₀)] (fun z => Asymptotics.areaPol g4 z.1 z.2) :=
      Filter.mem_of_superset (hU_open.mem_nhds hmem) fun z hz => hy_eq z hz
    let fy : Plane → ℝ := fun z => (c2.orbitMap (σ z)).1
    let fx : Plane → ℝ := fun z => (c2.orbitMap (σ z)).2
    have hdp_y : WeylMap.partialP 0 (fun z => (c2.orbitMap (σ z)).1) (p, q₀) =
        deriv (fun s => Asymptotics.areaPol g4 s q₀) p := by
      have hγ : HasDerivAt (fun s : ℝ => ((s, q₀) : Plane)) (dir 0) p :=
        (hasDerivAt_id p).prodMk (hasDerivAt_const p q₀)
      have h1 : HasDerivAt (fy ∘ fun s : ℝ => ((s, q₀) : Plane))
          (WeylMap.partialP 0 fy (p, q₀)) p :=
        (hdiff_y : DifferentiableAt ℝ fy (p, q₀)).hasFDerivAt.comp_hasDerivAt p hγ
      have h2 : (fy ∘ fun s : ℝ => ((s, q₀) : Plane)) =ᶠ[𝓝 p]
          (fun s : ℝ => Asymptotics.areaPol g4 s q₀) :=
        Filter.mem_of_superset (hγ.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hmem))
          fun s hs => hy_eq (s, q₀) hs
      exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm
    have hdq_y : WeylMap.partialP 1 (fun z => (c2.orbitMap (σ z)).1) (p, q₀) =
        deriv (fun t => Asymptotics.areaPol g4 p t) q₀ := by
      have hγ : HasDerivAt (fun t : ℝ => ((p, t) : Plane)) (dir 1) q₀ :=
        (hasDerivAt_const q₀ p).prodMk (hasDerivAt_id q₀)
      have h1 : HasDerivAt (fy ∘ fun t : ℝ => ((p, t) : Plane))
          (WeylMap.partialP 1 fy (p, q₀)) q₀ :=
        (hdiff_y : DifferentiableAt ℝ fy (p, q₀)).hasFDerivAt.comp_hasDerivAt q₀ hγ
      have h2 : (fun t : ℝ => (c2.orbitMap (σ (p, t))).1) =ᶠ[𝓝 q₀]
          (fun t : ℝ => Asymptotics.areaPol g4 p t) :=
        Filter.mem_of_superset (hγ.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hmem))
          fun t ht => hy_eq (p, t) ht
      exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm
    have hq_at := hschur_eq (p, q₀) hmem
    have hQ := hq_pos (p, q₀) hmem
    have hQ_det_pos : 0 < (sectionSchurMetric S σ (p, q₀)).det := hQ.det_pos
    have hdet_eq : (sectionSchurMetric S σ (p, q₀)).det =
        Asymptotics.baseQ11 g4 p q₀ * Asymptotics.baseQ22 g4 p q₀ -
        (Asymptotics.baseQ12 g4 p q₀) ^ 2 := by
      rw [hq_at, Matrix.det_fin_two]; simp [pow_two]
    have hsqrt_ne : Real.sqrt (sectionSchurMetric S σ (p, q₀)).det ≠ 0 :=
      (Real.sqrt_pos.mpr hQ_det_pos).ne'
    have hdet_ne : (sectionSchurMetric S σ (p, q₀)).det ≠ 0 := hQ_det_pos.ne'
    have hhd0 := hhodge (p, q₀) hmem 0
    have hhd1 := hhodge (p, q₀) hmem 1
    rw [hsgn_one, one_mul] at hhd0 hhd1
    constructor
    · have hγ : HasDerivAt (fun s : ℝ => ((s, q₀) : Plane)) (dir 0) p :=
        (hasDerivAt_id p).prodMk (hasDerivAt_const p q₀)
      have h1 : HasDerivAt (fx ∘ fun s : ℝ => ((s, q₀) : Plane))
          (WeylMap.partialP 0 fx (p, q₀)) p :=
        (hdiff_x : DifferentiableAt ℝ fx (p, q₀)).hasFDerivAt.comp_hasDerivAt p hγ
      change HasDerivAt (fx ∘ fun s : ℝ => ((s, q₀) : Plane)) _ p
      convert h1 using 1
      rw [hhd0, WeylMap.hodgeStar, hQ.inv_entry_10, hQ.inv_entry_11, hdp_y, hdq_y]
      have hq10 : sectionSchurMetric S σ (p, q₀) 0 1 = Asymptotics.baseQ12 g4 p q₀ := by
        rw [hq_at]; simp
      have hq00 : sectionSchurMetric S σ (p, q₀) 0 0 = Asymptotics.baseQ11 g4 p q₀ := by
        rw [hq_at]; simp
      rw [hq10, hq00, ← hdet_eq]
      have hsq : Real.sqrt (sectionSchurMetric S σ (p, q₀)).det ^ 2 =
          (sectionSchurMetric S σ (p, q₀)).det := Real.sq_sqrt hQ_det_pos.le
      field_simp [hsqrt_ne, hdet_ne]
      rw [hsq]
      ring
    · have hγ : HasDerivAt (fun t : ℝ => ((p, t) : Plane)) (dir 1) q₀ :=
        (hasDerivAt_const q₀ p).prodMk (hasDerivAt_id q₀)
      have h1 : HasDerivAt (fx ∘ fun t : ℝ => ((p, t) : Plane))
          (WeylMap.partialP 1 fx (p, q₀)) q₀ :=
        (hdiff_x : DifferentiableAt ℝ fx (p, q₀)).hasFDerivAt.comp_hasDerivAt q₀ hγ
      change HasDerivAt (fx ∘ fun t : ℝ => ((p, t) : Plane)) _ q₀
      convert h1 using 1
      rw [hhd1, WeylMap.hodgeStar, hQ.inv_entry_00, hQ.inv_entry_01, hdp_y, hdq_y]
      have hq01 : sectionSchurMetric S σ (p, q₀) 0 1 = Asymptotics.baseQ12 g4 p q₀ := by
        rw [hq_at]; simp
      have hq11 : sectionSchurMetric S σ (p, q₀) 1 1 = Asymptotics.baseQ22 g4 p q₀ := by
        rw [hq_at]; simp
      rw [hq01, hq11, ← hdet_eq]
      have hsq : Real.sqrt (sectionSchurMetric S σ (p, q₀)).det ^ 2 =
          (sectionSchurMetric S σ (p, q₀)).det := Real.sq_sqrt hQ_det_pos.le
      field_simp [hsqrt_ne, hdet_ne]
      rw [hsq]
      ring
  have hres := Asymptotics.weyl_asymptotics_and_far_of_vacuum_end c2.chart hR₀_pos hα
    hsm_R₀ hdec_R₀ hsymm_R₀ hinv_R₀ hcirc_R₀ hvac_R₀
    (fun p q₀ hp hq hr => (hx_deriv p q₀ hp hq hr).1)
    (fun p q₀ hp hq hr => (hx_deriv p q₀ hp hq hr).2)
    (fun p q₀ hp hq hr => by
      have hmem : ((p, q₀) : Plane) ∈ U_inf := ⟨hp, hq, hr⟩
      have hy := hy_eq (p, q₀) hmem
      have hg := hgram_match_all (p, q₀) (lt_of_le_of_lt hR₀_ge_Rc hr)
      change c2.w.g (Asymptotics.areaPol g4 p q₀, (c2.orbitMap (σ (p, q₀))).2) = _
      rw [← hy]
      simpa using hg)
    haxis_cont
  exact ⟨hres.1, hres.2.1 c2.e.h⟩

/-- **Spatial Infinity Closure (`InfinityAndCornersData.flat` and `lapseFar`)**:
discharges differentiated asymptotic flatness `c2.w.Asymptotic` and far-field lapse control
`lapseFar` from `c1.endCirc`, `S.vacuum`, `c2.hodge_on_chart`, `c2.gram_pullback`, `c2.openRods`,
and `c2.ends_far`. -/
theorem spatial_infinity_asymptotics (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) :
    c2.w.Asymptotic ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Set.Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → c2.w.lapseSq (Weyl.meridian c2.e.h p) ≤ 1 + ε) := by
  let ec := c1.endCirc
  rcases c2.basis_std_or_swap with hB | hB
  · -- Identity angular basis `c2.basis = 1`: apply directly to `ec.endMap`
    refine spatial_infinity_of_adapted_end S c1 c2 ec.R_circ_pos ec.α_circ_pos
      ec.endMap_smooth ec.endMap_mem_exterior ec.endMap_station ?_ ec.endMap_diffeo ?_ ?_
    · intro θ₁ θ₂ x hx
      simpa [hB] using ec.endMap_axial θ₁ θ₂ x hx
    · intro i j
      exact ec.endMap_decay i j
    · intro p q₀ hp hq hr i hi j hj
      have hx : (![0, p, 0, q₀, 0] : Coord5) = Asymptotics.embed4 (Asymptotics.sliceVec p q₀) := by
        ext k; fin_cases k <;> rfl
      exact hx ▸ ec.endMap_circular p q₀ hp hq hr i hi j hj
  · -- Swapped angular basis `c2.basis = angularSwapMat`: precompose with `swap5LIE`
    let endMap' : Coord5 → S.M := fun x => ec.endMap (swap5LIE x)
    have hopen_Rc : IsOpen (endDomain ec.R_circ) := Asymptotics.isOpen_endDomain ec.R_circ
    have hmaps_swap : MapsTo swap5LIE (endDomain ec.R_circ) (endDomain ec.R_circ) := fun x hx => by
      change ec.R_circ < spatialRadius (swap5LIE x)
      rwa [swap5LIE_spatialRadius]
    have hsm' : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ endMap' (endDomain ec.R_circ) :=
      ec.endMap_smooth.comp swap5LIE.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn hmaps_swap
    have hderiv_swap : ∀ x ∈ endDomain ec.R_circ, ∀ v : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' x v =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap (swap5LIE x) (swap5LIE v) := by
      intro x hx v
      have hmd1 := (ec.endMap_smooth.contMDiffAt (hopen_Rc.mem_nhds (hmaps_swap hx))).mdifferentiableAt (by simp)
      have hmd2 := swap5LIE.toContinuousLinearEquiv.differentiableAt (x := x) |>.mdifferentiableAt
      have hch := congrArg (fun L => L v)
        (mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) x hmd1 hmd2)
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' x v =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap (swap5LIE x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) swap5LIE x v) at hch
      have hlin : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) swap5LIE x v = swap5LIE v := by
        rw [mfderiv_eq_fderiv_apply]
        exact congrArg (fun L => L v) swap5LIE.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
      rw [hlin] at hch
      exact hch
    refine spatial_infinity_of_adapted_end S c1 c2 ec.R_circ_pos ec.α_circ_pos hsm' ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx; exact ec.endMap_mem_exterior (swap5LIE x) (hmaps_swap hx)
    · intro s x hx
      change ec.endMap (swap5LIE (timeShift5 s x)) = S.stationFlow s (ec.endMap (swap5LIE x))
      rw [swap5LIE_timeShift5]
      exact ec.endMap_station s (swap5LIE x) (by rwa [swap5LIE_spatialRadius])
    · intro θ₁ θ₂ x hx
      change ec.endMap (swap5LIE (axialRot5 θ₁ θ₂ x)) = _
      rw [swap5LIE_axialRot5]
      have h := ec.endMap_axial θ₂ θ₁ (swap5LIE x) (by rwa [swap5LIE_spatialRadius])
      simpa [hB, Bridges.angularSwapMat] using h
    · intro x hx
      have hbij1 := ec.endMap_diffeo (swap5LIE x) (hmaps_swap hx)
      have hbij2 : Function.Bijective swap5LIE := swap5LIE.bijective
      have hfun : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' x : Coord5 → TangentSpace 𝓘(ℝ, Coord5) (endMap' x)) =
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap (swap5LIE x)) ∘ swap5LIE := by
        funext v; exact hderiv_swap x hx v
      rw [hfun]
      exact hbij1.comp hbij2
    · intro i j k
      obtain ⟨C, hC⟩ := ec.endMap_decay (swap5Idx i) (swap5Idx j) k
      refine ⟨C, fun x hx => ?_⟩
      let f_raw : Coord5 → ℝ := fun y =>
        S.g.form (ec.endMap y)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap y (Pi.single (swap5Idx i) 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap y (Pi.single (swap5Idx j) 1))
        - minkowski5 (swap5Idx i) (swap5Idx j)
      have hev : (fun y =>
          S.g.form (endMap' y)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' y (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' y (Pi.single j 1))
          - Asymptotics.mink5 i j) =ᶠ[𝓝 x] (f_raw ∘ swap5LIE) := by
        filter_upwards [hopen_Rc.mem_nhds hx] with y hy
        change S.g.form (ec.endMap (swap5LIE y))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' y (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' y (Pi.single j 1))
          - Asymptotics.mink5 i j = f_raw (swap5LIE y)
        rw [hderiv_swap y hy, hderiv_swap y hy, swap5LIE_single, swap5LIE_single,
          ← mink5_swap5Idx i j]
        rfl
      have hiteq : iteratedFDeriv ℝ k (fun y =>
          S.g.form (endMap' y)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' y (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap' y (Pi.single j 1))
          - Asymptotics.mink5 i j) x = iteratedFDeriv ℝ k (f_raw ∘ swap5LIE) x :=
        (Filter.EventuallyEq.iteratedFDeriv ℝ hev k).self_of_nhds
      rw [hiteq, swap5LIE.norm_iteratedFDeriv_comp_right f_raw x k]
      change ‖iteratedFDeriv ℝ k f_raw (swap5LIE x)‖ ≤ C * (spatialRadius x) ^ (-ec.α_circ - (k : ℝ))
      rw [← swap5LIE_spatialRadius x]
      exact hC (swap5LIE x) (by rwa [swap5LIE_spatialRadius])
    · intro p q₀ hp hq hr i hi j hj
      let x : Coord5 := Asymptotics.embed4 (Asymptotics.sliceVec p q₀)
      have hx_dom : x ∈ endDomain ec.R_circ := by
        change ec.R_circ < spatialRadius x
        simpa [x, spatialRadius, Asymptotics.rad2, Asymptotics.embed4, Asymptotics.sliceVec] using hr
      dsimp only
      rw [hderiv_swap x hx_dom, hderiv_swap x hx_dom, swap5LIE_single, swap5LIE_single]
      have hswap_x : swap5LIE x = ![0, q₀, 0, p, 0] := by
        ext k; fin_cases k <;> simp [x, swap5LIE_apply, Asymptotics.embed4, Asymptotics.sliceVec]
      have hi' : swap5Idx i ∈ ({0, 2, 4} : Finset (Fin 5)) := by
        fin_cases i <;> simp_all [swap5Idx]
      have hj' : swap5Idx j ∈ ({1, 3} : Finset (Fin 5)) := by
        fin_cases j <;> simp_all [swap5Idx]
      have hr' : ec.R_circ < Real.sqrt (q₀ ^ 2 + p ^ 2) := by
        simpa [Asymptotics.rad2, add_comm] using hr
      have hc := ec.endMap_circular q₀ p hq hp hr' (swap5Idx i) hi' (swap5Idx j) hj'
      change S.g.form (ec.endMap (swap5LIE x))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap (swap5LIE x) (Pi.single (swap5Idx i) 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ec.endMap (swap5LIE x) (Pi.single (swap5Idx j) 1)) = 0
      rw [hswap_x]
      exact hc

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
