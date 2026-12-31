module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.AxisBoundary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Setup for Nondegenerate (`0 < S.κ`) Horizon Boundaries

Establishes the local collar geometry along `S.sliceCollar` around a nondegenerate future Killing
horizon (`0 < S.κ`) without any circularity or Gaussian-null hypotheses:

1. **Collar axial tangency & spacelikeness**: `Φ₁, Φ₂` lie in `range (mfderiv S.sliceCollar.map)`
   at every `(ρ, q)`, hence are orthogonal to `S.sliceCollar.normal`, strictly spacelike when
   nonzero, and force `g(N, T) = g(N, K_H) ≠ 0` at `(0, q)`.
2. **Pole axis invariance & transverse nondegeneracy**: `S¹_{vL}` fixes `σ_ρ(ρ, 0)` and
   `S¹_{vR}` fixes `σ_ρ(ρ, L_H)` for all `ρ ∈ ℝ`; via `c1.horizonHomeoRaw`, the unimodular
   complements `Φ_{uL}(0, 0)` and `Φ_{uR}(0, L_H)` are strictly spacelike (`g > 0`).
3. **Simple-zero pole order (`β_L(0, 0) > 0`, `β_R(0, L_H) > 0`)**: via `π`-rotation reflection
   `A(π) v₀ = -v₀`, spacelikeness of `T_{(0, q)} sliceCollar`, and Clairaut's symmetry of mixed
   partials (`WeylMap.partialP_comm`), `g(Φ_{vL}, Φ_{vL})(ρ, s) = s² β_L(ρ, s)` with `β_L(0, 0) > 0`
   and `g(Φ_{vR}, Φ_{vR})(ρ, L_H - u) = u² β_R(ρ, u)` with `β_R(0, 0) > 0`.
4. **Causal exclusion of `ρ < 0` & exterior collar neighborhood coverage**: proves `μ(q) > 0`,
   excludes small `ρ < 0` from `S.exterior` via future-directed timelike curves along
   `b • K_H - ∂_ρ σ_ρ`, and lifts ambient exterior neighborhoods of `S.horizonEmb q` into
   `(ρ, s) ∈ (0, δ_ρ) × [0, L_H]` modulo `ℝ_t × U(1)²`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Finset Matrix Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 0. Local Manifold & Product Calculus Helpers -/

/-- Constructor for `HorizonCylinder S.H` preserving its `ChartedSpace` / `IsManifold` instance. -/
def hcMk {S : SmoothVacuumBlackHoleExterior} (ρ : ℝ) (q : S.H) : HorizonCylinder S.H :=
  (ρ, q)

lemma sliceCollar_hcMk_zero (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    S.sliceCollar.map (hcMk 0 q) = S.horizonEmb q :=
  S.sliceCollar_zero q

lemma hcMk_eq {S : SmoothVacuumBlackHoleExterior} (ρ : ℝ) (q : S.H) :
    hcMk ρ q = ((ρ, q) : HorizonCylinder S.H) := rfl

private lemma contMDiff_hcMk {S : SmoothVacuumBlackHoleExterior}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {I : ModelWithCorners ℝ E E} {f : X → ℝ} {g : X → S.H}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, Vec3) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℝ × Vec3) ∞ (fun x => hcMk (f x) (g x)) := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma contMDiffAt_hcMk {S : SmoothVacuumBlackHoleExterior}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {I : ModelWithCorners ℝ E E} {f : X → ℝ} {g : X → S.H} {x : X}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt I 𝓘(ℝ, Vec3) ∞ g x) :
    ContMDiffAt I 𝓘(ℝ, ℝ × Vec3) ∞ (fun y => hcMk (f y) (g y)) x := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma contMDiffOn_hcMk {S : SmoothVacuumBlackHoleExterior}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {I : ModelWithCorners ℝ E E} {f : X → ℝ} {g : X → S.H} {s : Set X}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f s) (hg : ContMDiffOn I 𝓘(ℝ, Vec3) ∞ g s) :
    ContMDiffOn I 𝓘(ℝ, ℝ × Vec3) ∞ (fun y => hcMk (f y) (g y)) s := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma mdifferentiableAt_hcMk {S : SmoothVacuumBlackHoleExterior}
    {f : ℝ → ℝ} {g : ℝ → S.H} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s => hcMk (f s) (g s)) t := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma mfderiv_hcMk {S : SmoothVacuumBlackHoleExterior}
    {f : ℝ → ℝ} {g : ℝ → S.H} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g t) (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s => hcMk (f s) (g s)) t v =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g t v) := by
  have h := DFunLike.congr_fun
    (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3)) hf hg) v
  rw [modelWithCornersSelf_prod]
  exact h

private lemma hasDerivAt_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_coord5_nhs {f : ℝ → Coord5} {v : Coord5} {t : ℝ}
    (hf : ∀ i : Fin 5, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]
  intro i
  simpa [Pi.sub_apply, Pi.smul_apply] using (hasDerivAt_iff_tendsto_slope_zero.mp (hf i))

private lemma finrank_collar_dim :
    Module.finrank ℝ (ℝ × ℝ × Vec3) = Module.finrank ℝ Coord5 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin, Module.finrank_fin_fun]

/-! ## 1. Chart-Metric Evaluation & Axial Tangency on `S.sliceCollar` -/

/-- Pullback evaluation of `S.g.form` via `AtlasChart.metricInChart` in any smooth chart `c`. -/
lemma metricInChart_eval (S : SmoothVacuumBlackHoleExterior)
    {c : OpenPartialHomeomorph S.M Coord5}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M)
    {p : S.M} (hp : p ∈ c.source) (u v : TangentSpace 𝓘(ℝ, Coord5) p) :
    AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v) =
    S.g.form p u v := by
  have hfield : ∀ w : TangentSpace 𝓘(ℝ, Coord5) p,
      AtlasChart.field c (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p w) p = w := fun w => by
    apply (AtlasChart.deriv_invertible c hc hp).injective
    exact AtlasChart.push_field c hc (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p w) hp
  have h1 : AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v) =
      S.g.form p
        (AtlasChart.field c (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p u) p)
        (AtlasChart.field c (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v) p) := by
    unfold AtlasChart.metricInChart AtlasChart.field
    rw [c.left_inv hp]; rfl
  rw [h1, hfield u, hfield v]

/-- Injectivity of `S.horizonEmb`. -/
theorem horizonEmb_injective (S : SmoothVacuumBlackHoleExterior) :
    Function.Injective S.horizonEmb := by
  intro q₁ q₂ h
  have h1 : S.sliceCollar.map (0, q₁) = S.sliceCollar.map (0, q₂) := by
    rw [S.sliceCollar_zero, S.sliceCollar_zero, h]
  have h2 := S.sliceCollar.embedded.isEmbedding.injective h1
  exact congrArg Prod.snd h2

/-- At every point `(ρ, q)` of `S.sliceCollar`, every linear combination `a₁ Φ₁ + a₂ Φ₂` lies
in the tangent image of `S.sliceCollar.map`. -/
theorem axial_tangent_in_sliceCollar_range (S : SmoothVacuumBlackHoleExterior)
    (ρ : ℝ) (q₀ : S.H) (a₁ a₂ : ℝ) :
    ∃ v : ℝ × Vec3,
      a₁ • S.Φ₁ (S.sliceCollar.map (hcMk ρ q₀)) + a₂ • S.Φ₂ (S.sliceCollar.map (hcMk ρ q₀)) =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk ρ q₀) v := by
  let x₀ : HorizonCylinder S.H := hcMk ρ q₀
  let p₀ : S.M := S.sliceCollar.map x₀
  let u : OpenPartialHomeomorph (HorizonCylinder S.H) (ℝ × Vec3) := chartAt (ℝ × Vec3) x₀
  let c : OpenPartialHomeomorph S.M Coord5 := chartAt Coord5 p₀
  have hu_atlas : u ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × Vec3) ∞ (HorizonCylinder S.H) :=
    IsManifold.chart_mem_maximalAtlas x₀
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas p₀
  have hx₀_src : x₀ ∈ u.source := mem_chart_source (ℝ × Vec3) x₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  obtain ⟨W, e, hW_open, hux₀_W, _, _, h0_esrc, _, _, _, he_symm_sm, he_val⟩ :=
    S.sliceCollar.local_collar finrank_collar_dim u c hu_atlas hc_atlas hx₀_src hp₀_src
  let γ : ℝ → S.M := fun θ => S.axialFlow (a₁ * θ) (a₂ * θ) p₀
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ :=
    S.axial_smooth.comp
      ((((contDiff_const.mul contDiff_id).contMDiff).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff)).prodMk contMDiff_const)
  have hγ0 : γ 0 = p₀ := by simp [γ, S.axial_zero]
  have hγ_deriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀ :=
    mfderiv_axialFlow_lin S a₁ a₂ p₀
  have hγ_rng : ∀ θ : ℝ, ∃ q' : S.H, γ θ = S.sliceCollar.map (hcMk ρ q') := fun θ => by
    obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S (a₁ * θ) (a₂ * θ) q₀
    exact ⟨q', S.sliceCollar_axial (a₁ * θ) (a₂ * θ) ρ q₀ q' hq'⟩
  choose qγ hqγ using hγ_rng
  let xγ : ℝ → HorizonCylinder S.H := fun θ => hcMk ρ (qγ θ)
  have hxγ_map : ∀ θ : ℝ, S.sliceCollar.map (xγ θ) = γ θ := fun θ => (hqγ θ).symm
  have hxγ0 : xγ 0 = x₀ := S.sliceCollar.embedded.isEmbedding.injective (by rw [hxγ_map 0, hγ0])
  have hxγ_cont : Continuous xγ :=
    S.sliceCollar.embedded.isEmbedding.continuous_iff.mpr
      (by simpa [Function.comp_def, hxγ_map] using hγ_sm.continuous)
  have hpre_e : ∀ᶠ θ in 𝓝 (0 : ℝ),
      xγ θ ∈ u.source ∧ u (xγ θ) ∈ W ∧ (0, u (xγ θ)) ∈ e.source ∧ γ θ ∈ c.source := by
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), xγ θ ∈ u.source :=
      hxγ_cont.continuousAt.preimage_mem_nhds (by rw [hxγ0]; exact u.open_source.mem_nhds hx₀_src)
    have hu_cont : ContinuousAt (fun θ => u (xγ θ)) 0 :=
      (u.continuousOn_toFun.continuousAt (by rw [hxγ0]; exact u.open_source.mem_nhds hx₀_src)).comp
        hxγ_cont.continuousAt
    have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), u (xγ θ) ∈ W :=
      hu_cont.preimage_mem_nhds (by rw [hxγ0]; exact hW_open.mem_nhds hux₀_W)
    have h3 : ∀ᶠ θ in 𝓝 (0 : ℝ), (0, u (xγ θ)) ∈ e.source :=
      (continuousAt_const.prodMk hu_cont).preimage_mem_nhds (by rw [hxγ0]; exact e.open_source.mem_nhds h0_esrc)
    have h4 : ∀ᶠ θ in 𝓝 (0 : ℝ), γ θ ∈ c.source :=
      hγ_sm.continuous.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact c.open_source.mem_nhds hp₀_src)
    filter_upwards [h1, h2, h3, h4] with θ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have he_symm_eq : (fun θ : ℝ => e.symm (c (γ θ))) =ᶠ[𝓝 (0 : ℝ)] fun θ => ((0 : ℝ), u (xγ θ)) := by
    filter_upwards [hpre_e] with θ ⟨h1, h2, h3, _⟩
    have hev : e (0, u (xγ θ)) = c (γ θ) := by
      rw [(he_val (u (xγ θ)) h2).1, SpacelikeMarking.parameter, u.left_inv h1, hxγ_map θ]
    rw [← hev, e.left_inv h3]
  have hcγ_at : ContDiffAt ℝ ∞ (fun θ => c (γ θ)) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rwa [hγ0])).comp (0 : ℝ) (hγ_sm 0)).contDiffAt
  have he0_tgt : c (γ 0) ∈ e.target := by
    have hev : e (0, u x₀) = c p₀ := by
      rw [(he_val (u x₀) hux₀_W).1, SpacelikeMarking.parameter, u.left_inv hx₀_src]
    rw [hγ0, ← hev]; exact e.map_source h0_esrc
  have hcomp_at : ContDiffAt ℝ ∞ (fun θ => e.symm (c (γ θ))) 0 :=
    (he_symm_sm.contDiffAt (e.open_target.mem_nhds he0_tgt)).comp (0 : ℝ) hcγ_at
  have hux_d : DifferentiableAt ℝ (fun θ => u (xγ θ)) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun θ : ℝ => ((0 : ℝ), u (xγ θ))) 0 :=
      hcomp_at.congr_of_eventuallyEq he_symm_eq.symm
    exact ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3)).contDiff.contDiffAt.comp (0 : ℝ) h1).differentiableAt (by simp)
  let w₀ : ℝ × Vec3 := deriv (fun θ => u (xγ θ)) 0
  have hpar_eq : (fun θ : ℝ => c (γ θ)) =ᶠ[𝓝 (0 : ℝ)] fun θ => S.sliceCollar.parameter u c (u (xγ θ)) := by
    filter_upwards [hpre_e] with θ ⟨h1, _, _, _⟩
    simp [SpacelikeMarking.parameter, u.left_inv h1, hxγ_map θ]
  have hcoord := S.sliceCollar.coordinates_smooth u c hu_atlas hc_atlas
    (u.map_source hx₀_src) (by rw [u.left_inv hx₀_src]; exact hp₀_src)
  have hcoord_fd : HasFDerivAt (S.sliceCollar.parameter u c)
      (fderiv ℝ (S.sliceCollar.parameter u c) (u x₀)) (u (xγ 0)) := by
    rw [hxγ0]; exact (hcoord.1.differentiableAt (by simp)).hasFDerivAt
  have hderiv_par := hcoord_fd.comp_hasDerivAt (0 : ℝ) hux_d.hasDerivAt
  change HasDerivAt (fun θ => S.sliceCollar.parameter u c (u (xγ θ)))
    (fderiv ℝ (S.sliceCollar.parameter u c) (u x₀) w₀) 0 at hderiv_par
  have hderiv_cγ : HasDerivAt (fun θ => c (γ θ))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ))) 0 := by
    have hc_m := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ)
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rwa [hγ0])).mdifferentiableAt (by simp))
        ((hγ_sm 0).mdifferentiableAt (by simp))) (1 : ℝ)
    rw [mfderiv_eq_fderiv, hγ0] at hc_m
    have hd : HasDerivAt (fun θ => c (γ θ)) (fderiv ℝ (fun θ => c (γ θ)) 0 (1 : ℝ)) 0 :=
      (hcγ_at.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    exact hd.congr_deriv hc_m
  have hmvf_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) u.symm (u x₀) w₀)) := by
    have huniq := hderiv_cγ.unique (hderiv_par.congr_of_eventuallyEq hpar_eq)
    rw [hγ_deriv] at huniq
    rw [huniq, hcoord.2.2 w₀]
    have hux : u.symm (u x₀) = x₀ := u.left_inv hx₀_src
    have htr : ∀ (x' : HorizonCylinder S.H) (_ : x' = x₀) (v : ℝ × Vec3),
        mvfderiv 𝓘(ℝ, Coord5) c (S.sliceCollar.map x')
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x' v) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) := by
      rintro _ rfl _; rfl
    exact htr (u.symm (u x₀)) hux _
  have hinv_c : ∀ v : TangentSpace 𝓘(ℝ, Coord5) p₀,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm (c p₀) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ v) = v := by
    intro v
    have hev : (c.symm : Coord5 → S.M) ∘ (c : S.M → Coord5) =ᶠ[𝓝 p₀] id :=
      Filter.mem_of_superset (c.open_source.mem_nhds hp₀_src) (fun z hz => c.left_inv hz)
    have hc1 := mfderiv_comp p₀
      ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp₀_src)).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src).mdifferentiableAt (by simp))
    have hv := DFunLike.congr_fun hc1 v
    rw [hev.mfderiv_eq, mfderiv_id] at hv
    exact hv.symm
  refine ⟨mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) u.symm (u x₀) w₀, ?_⟩
  have h1 := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm (c p₀)) hmvf_eq
  rw [hinv_c, hinv_c] at h1
  exact h1

/-- Any nonzero linear combination of `Φ₁, Φ₂` on `S.sliceCollar` is strictly spacelike. -/
theorem axial_tangent_spacelike_on_sliceCollar (S : SmoothVacuumBlackHoleExterior)
    (ρ : ℝ) (q₀ : S.H) (a₁ a₂ : ℝ)
    (hV_ne : a₁ • S.Φ₁ (S.sliceCollar.map (ρ, q₀)) + a₂ • S.Φ₂ (S.sliceCollar.map (ρ, q₀)) ≠ 0) :
    0 < S.g.form (S.sliceCollar.map (ρ, q₀))
      (a₁ • S.Φ₁ (S.sliceCollar.map (ρ, q₀)) + a₂ • S.Φ₂ (S.sliceCollar.map (ρ, q₀)))
      (a₁ • S.Φ₁ (S.sliceCollar.map (ρ, q₀)) + a₂ • S.Φ₂ (S.sliceCollar.map (ρ, q₀))) := by
  obtain ⟨v, hv⟩ := axial_tangent_in_sliceCollar_range S ρ q₀ a₁ a₂
  have hv_ne : v ≠ 0 := by
    intro h0; apply hV_ne; rw [hcMk_eq] at hv; rw [hv, h0, map_zero]
  have hpos := S.sliceCollar.spacelike (hcMk ρ q₀) v hv_ne
  unfold LorentzianMetric.sliceFlat at hpos
  rw [hcMk_eq] at hv hpos
  rwa [hv]

/-- On `S.sliceCollar`, `Φ₁` and `Φ₂` are orthogonal to `S.sliceCollar.normal`. -/
theorem sliceCollar_normal_orth_axial (S : SmoothVacuumBlackHoleExterior) (ρ : ℝ) (q₀ : S.H) :
    S.g.form (S.sliceCollar.map (ρ, q₀)) (S.sliceCollar.normal (ρ, q₀))
      (S.Φ₁ (S.sliceCollar.map (ρ, q₀))) = 0 ∧
    S.g.form (S.sliceCollar.map (ρ, q₀)) (S.sliceCollar.normal (ρ, q₀))
      (S.Φ₂ (S.sliceCollar.map (ρ, q₀))) = 0 := by
  constructor
  · obtain ⟨v, hv⟩ := axial_tangent_in_sliceCollar_range S ρ q₀ 1 0
    simp only [hcMk_eq, one_smul, zero_smul, add_zero] at hv
    rw [hv]; exact S.sliceCollar.orth (ρ, q₀) v
  · obtain ⟨v, hv⟩ := axial_tangent_in_sliceCollar_range S ρ q₀ 0 1
    simp only [hcMk_eq, zero_smul, one_smul, zero_add] at hv
    rw [hv]; exact S.sliceCollar.orth (ρ, q₀) v

/-- At every point `(0, q)` of the horizon cross-section, `S.T (S.horizonEmb q)` is transverse to
`S.sliceCollar` (`g(N, T) ≠ 0`), so `(t, ρ, q') ↦ S.stationFlow t (S.sliceCollar.map (ρ, q'))`
has bijective differential at `(0, 0, q)`. -/
theorem sliceCollar_normal_T_ne_zero (S : SmoothVacuumBlackHoleExterior) (q₀ : S.H) :
    S.g.form (S.sliceCollar.map (0, q₀)) (S.sliceCollar.normal (0, q₀))
      (S.T (S.sliceCollar.map (0, q₀))) ≠ 0 := by
  let x₀ : HorizonCylinder S.H := (0, q₀)
  let p₀ : S.M := S.sliceCollar.map x₀
  let N := S.sliceCollar.normal x₀
  have hp₀_eq : p₀ = S.horizonEmb q₀ := S.sliceCollar_zero q₀
  have hhor_eq : S.horizon.map x₀ = p₀ := by
    rw [S.horizon_map_eq, S.station_zero, hp₀_eq]
  obtain ⟨hN1, hN2⟩ := sliceCollar_normal_orth_axial S 0 q₀
  have hNT_eq : S.g.form p₀ N (S.T p₀) = S.g.form p₀ N (S.horizon.generator p₀) := by
    rw [S.horizon_generator_eq p₀, map_add, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hN1, hN2, mul_zero, mul_zero, add_zero, add_zero]
  rw [hNT_eq]
  intro h0
  -- Compare dimensions: `range (mfderiv S.sliceCollar.map x₀) = ker (S.g.form p₀ N)`
  let L : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord5) p₀ :=
    (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀).toLinearMap
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hv
    by_contra hne
    have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := S.sliceCollar.spacelike x₀ (v₁ - v₂) hsub
    unfold LorentzianMetric.sliceFlat at hpos
    change 0 < S.g.form p₀ (L (v₁ - v₂)) (L (v₁ - v₂)) at hpos
    rw [map_sub, hv, sub_self, map_zero] at hpos
    exact lt_irrefl 0 hpos
  let fN : TangentSpace 𝓘(ℝ, Coord5) p₀ →ₗ[ℝ] ℝ := (S.g.form p₀ N).toLinearMap
  have hfN_surj : Function.Surjective fN := by
    intro r
    refine ⟨(-r) • N, ?_⟩
    change S.g.form p₀ N ((-r) • N) = r
    rw [map_smul, smul_eq_mul, S.sliceCollar.unit x₀]; ring
  have hle : LinearMap.range L ≤ LinearMap.ker fN := by
    rintro _ ⟨v, rfl⟩
    exact S.sliceCollar.orth x₀ v
  have hfr_dom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀) = 4 := by
    change Module.finrank ℝ (ℝ × Vec3) = 4
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hfr_cod : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) = 5 := by
    change Module.finrank ℝ (Fin 5 → ℝ) = 5
    exact Module.finrank_fin_fun ℝ
  have hfr_rng : Module.finrank ℝ (LinearMap.range L) = 4 := by
    rw [LinearMap.finrank_range_of_inj hL_inj, hfr_dom]
  have hfr_ker : Module.finrank ℝ (LinearMap.ker fN) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker fN
    rw [LinearMap.range_eq_top.mpr hfN_surj, finrank_top, Module.finrank_self, hfr_cod] at hrn
    omega
  have heq_sub : LinearMap.range L = LinearMap.ker fN :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr_rng, hfr_ker])
  have hKH_mem : S.horizon.generator p₀ ∈ LinearMap.range L := by
    rw [heq_sub]; exact h0
  obtain ⟨v, hv⟩ := hKH_mem
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hne := S.horizon.generator_ne_zero x₀
    rw [hhor_eq] at hne
    apply hne; rw [← hv, hv0, map_zero]
  have hpos := S.sliceCollar.spacelike x₀ v hv_ne
  unfold LorentzianMetric.sliceFlat at hpos
  change 0 < S.g.form p₀ (L v) (L v) at hpos
  rw [hv] at hpos
  have hnull := S.horizon.generator_null x₀
  rw [hhor_eq] at hnull
  linarith

/-! ## 2. Zero-Derivative Fixed Points, Pole Axis Invariance & Transverse Positivity -/

/-- If `(v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p = 0`, then `p` is fixed by the entire
1-parameter subgroup `S¹_v`. -/
theorem axialFlow_fixed_of_vec_zero (S : SmoothVacuumBlackHoleExterior) (p : S.M) (v : ℤ × ℤ)
    (h0 : (v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p = 0) :
    ∀ θ : ℝ, S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) p = p := by
  let f : ℝ → S.M := fun θ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) p
  have hf_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ f :=
    S.axial_smooth.comp
      ((((contDiff_const.mul contDiff_id).contMDiff).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff)).prodMk contMDiff_const)
  have hf_vel : ∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f θ (1 : ℝ) = 0 := by
    intro θ
    let Φθ : S.M → S.M := S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)
    have hΦθ_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Φθ :=
      S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
    have hshift : (fun t : ℝ => f (θ + t)) = Φθ ∘ f := by
      funext t; simp only [Function.comp_apply, f, Φθ]
      rw [← S.axial_add]; ring_nf
    have hadd_d : HasDerivAt (fun t : ℝ => θ + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) θ).fun_add (hasDerivAt_id' (0 : ℝ))
    have h1 := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) (by simpa using (hf_sm θ).mdifferentiableAt (by simp))
        hadd_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => θ + t) 0 (1 : ℝ) = (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun t : ℝ => θ + t) 0 (1 : ℝ) = 1
      rw [hadd_d.hasFDerivAt.fderiv]; simp
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => f (θ + t)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f (θ + 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => θ + t) 0 (1 : ℝ)) at h1
    have htr_f : ∀ (a : ℝ) (_ : a = θ),
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f a (1 : ℝ) : Coord5) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f θ (1 : ℝ) : Coord5) := by rintro _ rfl; rfl
    have h1' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Φθ ∘ f) 0 (1 : ℝ) : Coord5) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f θ (1 : ℝ) : Coord5) := by
      calc (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Φθ ∘ f) 0 (1 : ℝ) : Coord5)
          = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => f (θ + t)) 0 (1 : ℝ) : Coord5) :=
            congrArg (fun (g : ℝ → S.M) => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g 0 (1 : ℝ) : Coord5)) hshift.symm
        _ = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f (θ + 0)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => θ + t) 0 (1 : ℝ)) : Coord5) := h1
        _ = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f (θ + 0) (1 : ℝ) : Coord5) := by rw [hlin]
        _ = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f θ (1 : ℝ) : Coord5) := htr_f (θ + 0) (add_zero θ)
    have h2 := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) ((hΦθ_sm (f 0)).mdifferentiableAt (by simp))
        ((hf_sm 0).mdifferentiableAt (by simp))) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Φθ ∘ f) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φθ (f 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ)) at h2
    have hf0 : f 0 = p := by simp [f, S.axial_zero]
    have hfd0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ) = 0 := by
      rw [mfderiv_axialFlow_lin S (v.1 : ℝ) (v.2 : ℝ) p, h0]
    rw [hfd0, map_zero] at h2
    exact h1'.symm.trans h2
  -- `{θ | f θ = p}` is clopen in `ℝ` and contains `0`
  let A : Set ℝ := {θ : ℝ | f θ = p}
  have hA_closed : IsClosed A := isClosed_eq hf_sm.continuous continuous_const
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro θ₀ hθ₀
    let c := chartAt Coord5 p
    have hp_src : p ∈ c.source := mem_chart_source Coord5 p
    have hc_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coord5)) (n := ∞) p
    have hpre_open : IsOpen (f ⁻¹' c.source) := c.open_source.preimage hf_sm.continuous
    have hθ₀_pre : θ₀ ∈ f ⁻¹' c.source := by change f θ₀ ∈ c.source; rw [hθ₀]; exact hp_src
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open θ₀ hθ₀_pre
    refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
    have hcf_d : ∀ t ∈ Metric.ball θ₀ δ, HasDerivAt (fun s => c (f s)) 0 t := by
      intro t ht
      have hft_src : f t ∈ c.source := hball ht
      have hcf_at : ContDiffAt ℝ ∞ (fun s => c (f s)) t :=
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas hft_src).comp t (hf_sm t)).contDiffAt
      have hm := DFunLike.congr_fun
        (mfderiv_comp t
          ((contMDiffAt_of_mem_maximalAtlas hc_atlas hft_src).mdifferentiableAt (by simp))
          ((hf_sm t).mdifferentiableAt (by simp))) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at hm
      change fderiv ℝ (fun s => c (f s)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (f t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f t (1 : ℝ)) at hm
      rw [hf_vel t, map_zero] at hm
      exact ((hcf_at.differentiableAt (by simp)).hasFDerivAt.hasDerivAt).congr_deriv hm
    have hconst : c (f θ) = c (f θ₀) :=
      (convex_ball θ₀ δ).is_const_of_fderivWithin_eq_zero
        (fun t ht => ((hcf_d t ht).hasFDerivAt.hasFDerivWithinAt).differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (hcf_d t ht).hasFDerivAt.fderiv]
          ext; simp)
        hθ (Metric.mem_ball_self hδ_pos)
    have hinv := congrArg c.symm hconst
    rw [c.left_inv (hball hθ), c.left_inv hθ₀_pre, hθ₀] at hinv
    exact hinv
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨0, by simp [A, f, S.axial_zero]⟩
  intro θ
  have : θ ∈ A := by rw [hA_univ]; trivial
  exact this

/-- Pole axis invariance on `S.sliceCollar` at both `s = 0` (`vL_hor`) and `s = L_H` (`vR_hor`). -/
theorem sliceCollar_poles_invariant {S : SmoothVacuumBlackHoleExterior} (c1 : OrbitManifoldData S) :
    (∀ θ ρ : ℝ,
      S.axialFlow ((c1.vL_hor.1 : ℝ) * θ) ((c1.vL_hor.2 : ℝ) * θ)
        (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0)) =
      S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0)) ∧
    (∀ ρ : ℝ,
      (c1.vL_hor.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0)) +
      (c1.vL_hor.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0)) = 0) ∧
    (∀ θ ρ : ℝ,
      S.axialFlow ((c1.vR_hor.1 : ℝ) * θ) ((c1.vR_hor.2 : ℝ) * θ)
        (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H)) =
      S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H)) ∧
    (∀ ρ : ℝ,
      (c1.vR_hor.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H)) +
      (c1.vR_hor.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H)) = 0) := by
  let hm := c1.horizonMeridian
  have hfixL0 : ∀ θ : ℝ,
      S.axialFlow ((c1.vL_hor.1 : ℝ) * θ) ((c1.vL_hor.2 : ℝ) * θ) (S.horizonEmb (hm.γ 0)) =
      S.horizonEmb (hm.γ 0) :=
    axialFlow_fixed_of_vec_zero S _ c1.vL_hor
      (hm.s_pole_left (hm.γ 0) (hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩))
  have hfixR0 : ∀ θ : ℝ,
      S.axialFlow ((c1.vR_hor.1 : ℝ) * θ) ((c1.vR_hor.2 : ℝ) * θ) (S.horizonEmb (hm.γ hm.L_H)) =
      S.horizonEmb (hm.γ hm.L_H) :=
    axialFlow_fixed_of_vec_zero S _ c1.vR_hor
      (hm.s_pole_right (hm.γ hm.L_H) (hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩))
  have hfixL : ∀ θ ρ : ℝ,
      S.axialFlow ((c1.vL_hor.1 : ℝ) * θ) ((c1.vL_hor.2 : ℝ) * θ) (S.sliceCollar.map (ρ, hm.γ 0)) =
      S.sliceCollar.map (ρ, hm.γ 0) := fun θ ρ =>
    S.sliceCollar_axial _ _ ρ (hm.γ 0) (hm.γ 0) (hfixL0 θ)
  have hfixR : ∀ θ ρ : ℝ,
      S.axialFlow ((c1.vR_hor.1 : ℝ) * θ) ((c1.vR_hor.2 : ℝ) * θ) (S.sliceCollar.map (ρ, hm.γ hm.L_H)) =
      S.sliceCollar.map (ρ, hm.γ hm.L_H) := fun θ ρ =>
    S.sliceCollar_axial _ _ ρ (hm.γ hm.L_H) (hm.γ hm.L_H) (hfixR0 θ)
  refine ⟨hfixL, fun ρ => ?_, hfixR, fun ρ => ?_⟩
  · rw [← mfderiv_axialFlow_lin S (c1.vL_hor.1 : ℝ) (c1.vL_hor.2 : ℝ) (S.sliceCollar.map (ρ, hm.γ 0))]
    have hfun : (fun θ : ℝ => S.axialFlow ((c1.vL_hor.1 : ℝ) * θ) ((c1.vL_hor.2 : ℝ) * θ)
        (S.sliceCollar.map (ρ, hm.γ 0))) = fun _ => S.sliceCollar.map (ρ, hm.γ 0) :=
      funext (fun θ => hfixL θ ρ)
    rw [hfun, mfderiv_const]; rfl
  · rw [← mfderiv_axialFlow_lin S (c1.vR_hor.1 : ℝ) (c1.vR_hor.2 : ℝ) (S.sliceCollar.map (ρ, hm.γ hm.L_H))]
    have hfun : (fun θ : ℝ => S.axialFlow ((c1.vR_hor.1 : ℝ) * θ) ((c1.vR_hor.2 : ℝ) * θ)
        (S.sliceCollar.map (ρ, hm.γ hm.L_H))) = fun _ => S.sliceCollar.map (ρ, hm.γ hm.L_H) :=
      funext (fun θ => hfixR θ ρ)
    rw [hfun, mfderiv_const]; rfl

/-- Bézout unimodular complement for any primitive integer vector `v ∈ ℤ²`. -/
theorem exists_unimodular_complement {v : ℤ × ℤ} (hv : PrimitiveLatticeVec v) :
    ∃ u : ℤ × ℤ, v.1 * u.2 - v.2 * u.1 = 1 := by
  refine ⟨(-Int.gcdB v.1 v.2, Int.gcdA v.1 v.2), ?_⟩
  have hg := Int.gcd_eq_gcd_ab v.1 v.2
  rw [hv] at hg
  push_cast at hg
  linarith

/-- No point of the horizon cross-section `S.H` is fixed by the entire `U(1)²` action, hence
`Φ₁` and `Φ₂` cannot simultaneously vanish on `S.horizonEmb q`. -/
theorem horizon_no_torus_fixed_point {S : SmoothVacuumBlackHoleExterior} (c1 : OrbitManifoldData S)
    (q : S.H) : ¬ (S.Φ₁ (S.horizonEmb q) = 0 ∧ S.Φ₂ (S.horizonEmb q) = 0) := by
  rintro ⟨h1, h2⟩
  have hfix1 : ∀ θ : ℝ, S.axialFlow θ 0 (S.horizonEmb q) = S.horizonEmb q := fun θ => by
    have h := axialFlow_fixed_of_vec_zero S (S.horizonEmb q) (1, 0) (by simp [h1]) θ
    simpa using h
  have hfix2 : ∀ θ : ℝ, S.axialFlow 0 θ (S.horizonEmb q) = S.horizonEmb q := fun θ => by
    have h := axialFlow_fixed_of_vec_zero S (S.horizonEmb q) (0, 1) (by simp [h2]) θ
    simpa using h
  have hfix_all : ∀ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q := fun θ₁ θ₂ => by
    have h : S.axialFlow (θ₁ + 0) (0 + θ₂) (S.horizonEmb q) = S.horizonEmb q := by
      rw [S.axial_add, hfix2 θ₂, hfix1 θ₁]
    simpa using h
  have hact_fix : ∀ θ₁ θ₂ : ℝ,
      torusGluedAct c1.vL_hor c1.vR_hor θ₁ θ₂ (c1.horizonHomeoRaw q) = c1.horizonHomeoRaw q := by
    intro θ₁ θ₂
    apply c1.horizonHomeoRaw.symm.injective
    apply horizonEmb_injective S
    rw [c1.horizonHomeoRaw_equiv θ₁ θ₂ q, hfix_all θ₁ θ₂, c1.horizonHomeoRaw.symm_apply_apply]
  -- Unpack `c1.horizonHomeoRaw q = Quotient.mk _ (s₀, φ₀)` and derive a contradiction
  obtain ⟨⟨s₀, φ₀⟩, hrep⟩ := Quotient.exists_rep (c1.horizonHomeoRaw q)
  have hrel : ∀ θ₁ θ₂ : ℝ,
      (torusGluedSetoid c1.vL_hor c1.vR_hor).r
        (s₀, (φ₀.1 + (θ₁ : S1), φ₀.2 + (θ₂ : S1))) (s₀, φ₀) := fun θ₁ θ₂ => by
    have h := hact_fix θ₁ θ₂
    rw [← hrep] at h
    exact Quotient.exact h
  have hnot_in_circle : ∀ (v : ℤ × ℤ), PrimitiveLatticeVec v →
      ∃ θ₁ θ₂ : ℝ, ¬ InCircleSubgroup v (φ₀.1 + (θ₁ : S1), φ₀.2 + (θ₂ : S1)) φ₀ := by
    intro v hv
    obtain ⟨u, hu⟩ := exists_unimodular_complement hv
    refine ⟨(u.1 : ℝ) * Real.pi, (u.2 : ℝ) * Real.pi, ?_⟩
    rintro ⟨t, he1, he2⟩
    have h1' : (((u.1 : ℝ) * Real.pi + (v.1 : ℝ) * t : ℝ) : S1) = (0 : S1) := by
      have := congrArg (· - φ₀.1) he1
      simp only [sub_self, add_assoc, add_sub_cancel_left, ← QuotientAddGroup.mk_add] at this
      exact this.symm
    have h2' : (((u.2 : ℝ) * Real.pi + (v.2 : ℝ) * t : ℝ) : S1) = (0 : S1) := by
      have := congrArg (· - φ₀.2) he2
      simp only [sub_self, add_assoc, add_sub_cancel_left, ← QuotientAddGroup.mk_add] at this
      exact this.symm
    rw [QuotientAddGroup.eq_zero_iff] at h1' h2'
    obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp h1'
    obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp h2'
    simp only [zsmul_eq_mul] at hk₁ hk₂
    have hcomb : ((v.2 * u.1 - v.1 * u.2 : ℤ) : ℝ) * Real.pi =
        ((v.2 * k₁ - v.1 * k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination (v.2 : ℝ) * hk₁.symm - (v.1 : ℝ) * hk₂.symm
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hreal : ((v.2 * u.1 - v.1 * u.2 : ℤ) : ℝ) = ((2 * (v.2 * k₁ - v.1 * k₂) : ℤ) : ℝ) := by
      push_cast at hcomb ⊢
      exact mul_right_cancel₀ hpi (by linarith)
    have hint : v.2 * u.1 - v.1 * u.2 = 2 * (v.2 * k₁ - v.1 * k₂) := Int.cast_injective hreal
    omega
  by_cases hs0 : s₀.1 = 0
  · obtain ⟨θ₁, θ₂, hnot⟩ := hnot_in_circle c1.vL_hor c1.vL_hor_prim
    rcases (hrel θ₁ θ₂).2 with ⟨_, hL⟩ | ⟨h1, _⟩ | heq
    · exact hnot hL
    · linarith
    · exact hnot ⟨0, by simpa using congrArg Prod.fst heq.symm, by simpa using congrArg Prod.snd heq.symm⟩
  · by_cases hs1 : s₀.1 = 1
    · obtain ⟨θ₁, θ₂, hnot⟩ := hnot_in_circle c1.vR_hor c1.vR_hor_prim
      rcases (hrel θ₁ θ₂).2 with ⟨h0, _⟩ | ⟨_, hR⟩ | heq
      · linarith
      · exact hnot hR
      · exact hnot ⟨0, by simpa using congrArg Prod.fst heq.symm, by simpa using congrArg Prod.snd heq.symm⟩
    · rcases (hrel Real.pi 0).2 with ⟨h0, _⟩ | ⟨h1, _⟩ | heq
      · exact hs0 h0
      · exact hs1 h1
      · have hpi0 : ((Real.pi : ℝ) : S1) = (0 : S1) := by
          have := congrArg (fun p : Torus2 => p.1 - φ₀.1) heq
          simpa using this
        rw [QuotientAddGroup.eq_zero_iff] at hpi0
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hpi0
        simp only [zsmul_eq_mul] at hk
        have hreal : (2 * k : ℤ) = (1 : ℤ) := Int.cast_injective (α := ℝ) (by
          push_cast; exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith))
        omega

/-- At the left and right horizon poles, any unimodular complement `u` of `vL_hor` / `vR_hor`
yields a strictly spacelike Killing vector `u.1 • Φ₁ + u.2 • Φ₂`. -/
theorem horizon_pole_transverse_pos {S : SmoothVacuumBlackHoleExterior} (c1 : OrbitManifoldData S)
    {uL uR : ℤ × ℤ}
    (huL : c1.vL_hor.1 * uL.2 - c1.vL_hor.2 * uL.1 = 1)
    (huR : c1.vR_hor.1 * uR.2 - c1.vR_hor.2 * uR.1 = 1) :
    0 < S.g.form (S.horizonEmb (c1.horizonMeridian.γ 0))
      ((uL.1 : ℝ) • S.Φ₁ (S.horizonEmb (c1.horizonMeridian.γ 0)) +
        (uL.2 : ℝ) • S.Φ₂ (S.horizonEmb (c1.horizonMeridian.γ 0)))
      ((uL.1 : ℝ) • S.Φ₁ (S.horizonEmb (c1.horizonMeridian.γ 0)) +
        (uL.2 : ℝ) • S.Φ₂ (S.horizonEmb (c1.horizonMeridian.γ 0))) ∧
    0 < S.g.form (S.horizonEmb (c1.horizonMeridian.γ c1.horizonMeridian.L_H))
      ((uR.1 : ℝ) • S.Φ₁ (S.horizonEmb (c1.horizonMeridian.γ c1.horizonMeridian.L_H)) +
        (uR.2 : ℝ) • S.Φ₂ (S.horizonEmb (c1.horizonMeridian.γ c1.horizonMeridian.L_H)))
      ((uR.1 : ℝ) • S.Φ₁ (S.horizonEmb (c1.horizonMeridian.γ c1.horizonMeridian.L_H)) +
        (uR.2 : ℝ) • S.Φ₂ (S.horizonEmb (c1.horizonMeridian.γ c1.horizonMeridian.L_H))) := by
  let hm := c1.horizonMeridian
  have haux : ∀ (q : S.H) (v u : ℤ × ℤ),
      v.1 * u.2 - v.2 * u.1 = 1 →
      (v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q) = 0 →
      0 < S.g.form (S.horizonEmb q)
        ((u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q))
        ((u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) := by
    intro q v u hdet hv0
    have hu_ne : (u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q) ≠ 0 := by
      intro hu0
      apply horizon_no_torus_fixed_point c1 q
      have hdetR : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hdet
      constructor
      · have h := congrArg ((u.2 : ℝ) • ·) hv0
        have h' := congrArg ((v.2 : ℝ) • ·) hu0
        have hsub : (u.2 : ℝ) • ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) -
            (v.2 : ℝ) • ((u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) = 0 := by
          rw [h, h', smul_zero, smul_zero, sub_self]
        have hsim : ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • S.Φ₁ (S.horizonEmb q) = 0 := by
          calc ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • S.Φ₁ (S.horizonEmb q)
              = (u.2 : ℝ) • ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) -
                (v.2 : ℝ) • ((u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) := by
                  module
            _ = 0 := hsub
        rwa [hdetR, one_smul] at hsim
      · have h := congrArg ((v.1 : ℝ) • ·) hu0
        have h' := congrArg ((u.1 : ℝ) • ·) hv0
        have hsub : (v.1 : ℝ) • ((u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) -
            (u.1 : ℝ) • ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) = 0 := by
          rw [h, h', smul_zero, smul_zero, sub_self]
        have hsim : ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • S.Φ₂ (S.horizonEmb q) = 0 := by
          calc ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • S.Φ₂ (S.horizonEmb q)
              = (v.1 : ℝ) • ((u.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) -
                (u.1 : ℝ) • ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) := by
                  module
            _ = 0 := hsub
        rwa [hdetR, one_smul] at hsim
    have hpos := axial_tangent_spacelike_on_sliceCollar S 0 q (u.1 : ℝ) (u.2 : ℝ)
      (by rwa [S.sliceCollar_zero])
    rwa [S.sliceCollar_zero] at hpos
  exact ⟨haux (hm.γ 0) c1.vL_hor uL huL (hm.s_pole_left _ (hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩)),
    haux (hm.γ hm.L_H) c1.vR_hor uR huR (hm.s_pole_right _ (hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩))⟩

/-! ## 3. Simple-Zero Pole Order via `π`-Rotation Reflection & Clairaut Symmetry -/

/-- If `α : ℝ → S.M` is smooth near `0`, stays in `range S.horizonEmb`, and passes through
`S.horizonEmb q₀` at `0`, then its chart velocity `c'(p₀)(α'(0))` lies in the range of
`c' ∘ S.sliceCollar.map'`. -/
private lemma curve_horizon_velocity_mem_collar_range (S : SmoothVacuumBlackHoleExterior)
    {ε : ℝ} (hε : 0 < ε) {q₀ : S.H} {α : ℝ → S.M}
    (hα_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ α (Ioo (-ε) ε))
    (hα_0 : α 0 = S.horizonEmb q₀)
    (hα_mem : ∀ t : ℝ, ∃ q' : S.H, α t = S.horizonEmb q')
    {c : OpenPartialHomeomorph S.M Coord5}
    (hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M)
    (hp₀_src : S.horizonEmb q₀ ∈ c.source) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.horizonEmb q₀)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ)) ∈
    LinearMap.range
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.sliceCollar.map (hcMk 0 q₀))).comp
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀))).toLinearMap := by
  let p₀ : S.M := S.horizonEmb q₀
  let x₀ : HorizonCylinder S.H := hcMk 0 q₀
  have hmap_x0 : S.sliceCollar.map x₀ = p₀ := S.sliceCollar_zero q₀
  have hα_rng : ∀ t : ℝ, ∃ q' : S.H, α t = S.sliceCollar.map (hcMk 0 q') := fun t => by
    obtain ⟨q', hq'⟩ := hα_mem t
    exact ⟨q', hq'.trans (S.sliceCollar_zero q').symm⟩
  choose qα hqα using hα_rng
  let xα : ℝ → HorizonCylinder S.H := fun t => hcMk 0 (qα t)
  have hxα_map : ∀ t, S.sliceCollar.map (xα t) = α t := fun t => (hqα t).symm
  have hxα0 : xα 0 = x₀ :=
    S.sliceCollar.embedded.isEmbedding.injective (by rw [hxα_map 0, hα_0, hmap_x0])
  have hxα_cont : ContinuousAt xα 0 := by
    rw [S.sliceCollar.embedded.isEmbedding.continuousAt_iff]
    change ContinuousAt (fun t => S.sliceCollar.map (xα t)) 0
    simpa only [hxα_map] using (hα_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).continuousAt
  let uChart := chartAt (ℝ × Vec3) x₀
  have hu_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ × Vec3)) (n := ∞) x₀
  have hx0_src : x₀ ∈ uChart.source := mem_chart_source _ _
  obtain ⟨W, e, hW_open, hux_W, _, _, h0_esrc, _, _, _, he_symm_sm, he_val⟩ :=
    S.sliceCollar.local_collar finrank_collar_dim uChart c hu_atlas hc_atlas
      hx0_src (by rw [hmap_x0]; exact hp₀_src)
  have hpre : ∀ᶠ t in 𝓝 (0 : ℝ),
      xα t ∈ uChart.source ∧ uChart (xα t) ∈ W ∧ (0, uChart (xα t)) ∈ e.source := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), xα t ∈ uChart.source :=
      hxα_cont.preimage_mem_nhds (by rw [hxα0]; exact uChart.open_source.mem_nhds hx0_src)
    have hu_cont : ContinuousAt (fun t => uChart (xα t)) 0 :=
      (uChart.continuousOn_toFun.continuousAt (by rw [hxα0]; exact uChart.open_source.mem_nhds hx0_src)).comp hxα_cont
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), uChart (xα t) ∈ W :=
      hu_cont.preimage_mem_nhds (by rw [hxα0]; exact hW_open.mem_nhds hux_W)
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (0, uChart (xα t)) ∈ e.source :=
      (continuousAt_const.prodMk hu_cont).preimage_mem_nhds (by rw [hxα0]; exact e.open_source.mem_nhds h0_esrc)
    filter_upwards [h1, h2, h3] with t h1 h2 h3 using ⟨h1, h2, h3⟩
  have he_eq : (fun t : ℝ => e.symm (c (α t))) =ᶠ[𝓝 (0 : ℝ)] fun t => ((0 : ℝ), uChart (xα t)) := by
    filter_upwards [hpre] with t ⟨h1, h2, h3⟩
    have hev : e (0, uChart (xα t)) = c (α t) := by
      rw [(he_val (uChart (xα t)) h2).1, SpacelikeMarking.parameter, uChart.left_inv h1, hxα_map t]
    rw [← hev, e.left_inv h3]
  have hcα_at : ContDiffAt ℝ ∞ (fun t => c (α t)) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rw [hα_0]; exact hp₀_src)).comp
      (0 : ℝ) (hα_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩))).contDiffAt
  have he0_tgt : c (α 0) ∈ e.target := by
    have hev : e (0, uChart x₀) = c p₀ := by
      rw [(he_val (uChart x₀) hux_W).1, SpacelikeMarking.parameter, uChart.left_inv hx0_src, hmap_x0]
    rw [hα_0, ← hev]; exact e.map_source h0_esrc
  have huα_d : DifferentiableAt ℝ (fun t => uChart (xα t)) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun t => ((0 : ℝ), uChart (xα t))) 0 :=
      ((he_symm_sm.contDiffAt (e.open_target.mem_nhds he0_tgt)).comp (0 : ℝ) hcα_at).congr_of_eventuallyEq he_eq.symm
    exact ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Vec3)).contDiff.contDiffAt.comp (0 : ℝ) h1).differentiableAt (by simp)
  have hcoord := S.sliceCollar.coordinates_smooth uChart c hu_atlas hc_atlas
    (uChart.map_source hx0_src) (by rw [uChart.left_inv hx0_src, hmap_x0]; exact hp₀_src)
  have hpar_eq : (fun t => c (α t)) =ᶠ[𝓝 (0 : ℝ)] fun t => S.sliceCollar.parameter uChart c (uChart (xα t)) := by
    filter_upwards [hpre] with t ⟨h1, _, _⟩
    simp [SpacelikeMarking.parameter, uChart.left_inv h1, hxα_map t]
  have hcoord_fd : HasFDerivAt (S.sliceCollar.parameter uChart c)
      (fderiv ℝ (S.sliceCollar.parameter uChart c) (uChart x₀)) (uChart (xα 0)) := by
    rw [hxα0]; exact (hcoord.1.differentiableAt (by simp)).hasFDerivAt
  have hd_par : HasDerivAt (fun t => c (α t))
      (fderiv ℝ (S.sliceCollar.parameter uChart c) (uChart x₀) (deriv (fun t => uChart (xα t)) 0)) 0 := by
    have hcomp_par := hcoord_fd.comp_hasDerivAt (0 : ℝ) huα_d.hasDerivAt
    change HasDerivAt (fun t => S.sliceCollar.parameter uChart c (uChart (xα t))) _ 0 at hcomp_par
    exact hcomp_par.congr_of_eventuallyEq hpar_eq
  have hd_cα : HasDerivAt (fun t => c (α t))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ))) 0 := by
    have hm := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ)
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rw [hα_0]; exact hp₀_src)).mdifferentiableAt (by simp))
        ((hα_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).mdifferentiableAt (by simp))) (1 : ℝ)
    have htr_c : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ w := by
      rintro _ rfl _; rfl
    rw [mfderiv_eq_fderiv] at hm
    change fderiv ℝ (fun t => c (α t)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (α 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ)) at hm
    rw [htr_c (α 0) hα_0] at hm
    exact ((hcα_at.differentiableAt (by simp)).hasFDerivAt.hasDerivAt).congr_deriv hm
  have heq := hd_cα.unique hd_par
  refine ⟨mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) uChart.symm (uChart x₀) (deriv (fun t => uChart (xα t)) 0), ?_⟩
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.sliceCollar.map x₀)
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ _) = _
  rw [heq, hcoord.2.2]
  have hux : uChart.symm (uChart x₀) = x₀ := uChart.left_inv hx0_src
  have htr2 : ∀ (x' : HorizonCylinder S.H) (_ : x' = x₀) (w : ℝ × Vec3),
      mvfderiv 𝓘(ℝ, Coord5) c (S.sliceCollar.map x')
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x' w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.sliceCollar.map x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ w) := by
    rintro _ rfl _; rfl
  exact (htr2 (uChart.symm (uChart x₀)) hux _).symm

/-- First part of the simple-zero pole order proof: differentiating the rotated horizon velocity
curve `θ ↦ (R θ)'(p₀)(γM'(0))` at `θ = 0` yields a strictly spacelike tangent vector `u` whose
chart coordinates match the mixed partial `∂_θ ∂_t φ(0, 0)`. -/
private lemma pole_rot_velocity_nonzero_spacelike (S : SmoothVacuumBlackHoleExterior)
    {ε : ℝ} (hε : 0 < ε) (v : ℤ × ℤ) (γ_s : ℝ → S.H)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_s (Ioo (-ε) ε))
    (hγ_unit : S.g.form (S.horizonEmb (γ_s 0))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_s) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_s) 0 (1 : ℝ)) = 1)
    (hv_zero : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_s 0)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_s 0)) = 0)
    (hrefl : ∀ t, |t| < ε →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_s t)) =
      S.horizonEmb (γ_s (-t))) :
    ∃ u : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (γ_s 0)),
      0 < S.g.form (S.horizonEmb (γ_s 0)) u u ∧
      ∀ i : Fin 5,
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (chartAt Coord5 (S.horizonEmb (γ_s 0)))
          (S.horizonEmb (γ_s 0)) u) i =
        WeylMap.partialP 0 (WeylMap.partialP 1
          (fun z : Plane => chartAt Coord5 (S.horizonEmb (γ_s 0))
            (S.axialFlow ((v.1 : ℝ) * z.1) ((v.2 : ℝ) * z.1) (S.horizonEmb (γ_s z.2))) i)) (0, 0) := by
  let q₀ : S.H := γ_s 0
  let p₀ : S.M := S.horizonEmb q₀
  have hfix : ∀ θ : ℝ, S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) p₀ = p₀ :=
    axialFlow_fixed_of_vec_zero S p₀ v hv_zero
  let γM : ℝ → S.M := S.horizonEmb ∘ γ_s
  have hγM_eq : ∀ t, γM t = S.sliceCollar.map (hcMk 0 (γ_s t)) := fun t => (S.sliceCollar_zero (γ_s t)).symm
  have hγM_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γM (Ioo (-ε) ε) :=
    (S.sliceCollar.embedded.contMDiff.comp_contMDiffOn
      (contMDiffOn_hcMk contMDiffOn_const hγ_sm)).congr fun t _ => hγM_eq t
  let F : Plane → S.M := fun u => S.axialFlow ((v.1 : ℝ) * u.1) ((v.2 : ℝ) * u.1) (γM u.2)
  let U_F : Set Plane := Set.univ ×ˢ Ioo (-ε) ε
  have hU_F_open : IsOpen U_F := isOpen_univ.prod isOpen_Ioo
  have hF_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ F U_F := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u : Plane => (v.1 : ℝ) * u.1) U_F :=
      (contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u : Plane => (v.2 : ℝ) * u.1) U_F :=
      (contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (fun u : Plane => γM u.2) U_F :=
      hγM_sm.comp contDiff_snd.contMDiff.contMDiffOn (fun u hu => hu.2)
    exact S.axial_smooth.comp_contMDiffOn ((h1.prodMk h2).prodMk h3)
  let c : OpenPartialHomeomorph S.M Coord5 := chartAt Coord5 p₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas p₀
  let φ : Plane → Coord5 := fun u => c (F u)
  have hF_θ0 : ∀ θ : ℝ, F (θ, 0) = p₀ := fun θ => hfix θ
  have hφ_at : ∀ θ : ℝ, ContDiffAt ℝ ∞ φ (θ, 0) := fun θ => by
    have hθ0_U : (θ, (0 : ℝ)) ∈ U_F := ⟨trivial, ⟨by linarith, hε⟩⟩
    have hF_at := hF_sm.contMDiffAt (hU_F_open.mem_nhds hθ0_U)
    have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (F (θ, 0)) := by
      rw [hF_θ0 θ]; exact contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src
    exact (hc_at.comp (θ, (0 : ℝ)) hF_at).contDiffAt
  let v₀ : TangentSpace 𝓘(ℝ, Coord5) p₀ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γM 0 (1 : ℝ)
  let R : ℝ → S.M → S.M := fun θ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)
  have hR_sm : ∀ θ, ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (R θ) := fun θ =>
    S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  let vCurve : ℝ → Coord5 := fun θ => mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R θ) p₀ v₀
  have hvCurve_eq_partial : ∀ θ : ℝ,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (vCurve θ) =
      (fun i => WeylMap.partialP 1 (fun u => φ u i) (θ, 0) : Coord5) := by
    intro θ
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ)
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by change R θ p₀ ∈ c.source; rw [show R θ p₀ = p₀ from hfix θ]; exact hp₀_src)).mdifferentiableAt (by simp))
        (((hR_sm θ p₀).mdifferentiableAt (by simp)).comp (0 : ℝ)
          ((hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).mdifferentiableAt (by simp)))) (1 : ℝ)
    have hcomp2 := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) ((hR_sm θ p₀).mdifferentiableAt (by simp))
        ((hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).mdifferentiableAt (by simp))) (1 : ℝ)
    have htr : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ w := by
      rintro _ rfl _; rfl
    have hcd : fderiv ℝ (fun t : ℝ => φ (θ, t)) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (vCurve θ) := by
      rw [mfderiv_eq_fderiv] at hcomp
      change fderiv ℝ (fun t : ℝ => φ (θ, t)) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (F (θ, 0))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (R θ ∘ γM) 0 (1 : ℝ)) at hcomp
      rw [hcomp, htr (F (θ, 0)) (hF_θ0 θ), hcomp2]; rfl
    rw [← hcd]
    funext i
    have hφ_i := ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).contDiffAt.comp (θ, (0 : ℝ)) (hφ_at θ))
    have hline : HasDerivAt (fun t : ℝ => (θ, t)) (dir 1) 0 :=
      hasDerivAt_pair (hasDerivAt_const (0 : ℝ) θ) (hasDerivAt_id (0 : ℝ))
    have h1 := (hφ_i.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ => φ (θ, t) i) ((fderiv ℝ (fun t => φ (θ, t)) 0 (1 : ℝ)) i) 0 := by
      have hφt : ContDiffAt ℝ ∞ (fun t : ℝ => φ (θ, t)) 0 :=
        (hφ_at θ).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
      have hp : HasFDerivAt (fun x : Coord5 => x i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) (φ (θ, 0)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt
      exact (hp.comp_hasDerivAt (0 : ℝ) (hφt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt)
    exact (h2.unique h1)
  let wCurve : ℝ → Coord5 := fun θ => mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (vCurve θ)
  have hwCurve_sm : ContDiff ℝ ∞ wCurve := by
    rw [contDiff_pi]; intro i
    have hfun : (fun θ : ℝ => wCurve θ i) = fun θ => WeylMap.partialP 1 (fun u => φ u i) (θ, 0) := by
      funext θ; exact congrFun (hvCurve_eq_partial θ) i
    rw [hfun, contDiff_iff_contDiffAt]
    intro θ
    have hφi := (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).contDiffAt.comp (θ, (0 : ℝ)) (hφ_at θ)
    have hp1 : ContDiffAt ℝ ∞ (WeylMap.partialP 1 (fun u => φ u i)) (θ, 0) :=
      (hφi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hp1.comp θ (contDiffAt_id.prodMk contDiffAt_const)
  have hv0_eq : vCurve 0 = v₀ := by
    have hfun : R 0 = id := funext (fun p => by simp [R, S.axial_zero])
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R 0) p₀ v₀ = v₀
    rw [hfun, mfderiv_id]; rfl
  have hvpi_eq : vCurve Real.pi = -v₀ := by
    have heq_c : (fun t : ℝ => c (R Real.pi (γM t))) =ᶠ[𝓝 (0 : ℝ)] fun t => c (γM (-t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)] with t ht
      exact congrArg c (hrefl t (abs_lt.mpr ht))
    have hcγ_at : ContDiffAt ℝ ∞ (fun t : ℝ => c (γM t)) 0 :=
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src).comp (0 : ℝ)
        (hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩))).contDiffAt
    have hcγ_d : HasDerivAt (fun t : ℝ => c (γM t))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ v₀) 0 := by
      have hm := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src).mdifferentiableAt (by simp))
        ((hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).mdifferentiableAt (by simp))) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at hm
      exact ((hcγ_at.differentiableAt (by simp)).hasFDerivAt.hasDerivAt).congr_deriv hm
    have hneg_d : HasDerivAt (fun t : ℝ => c (γM (-t)))
        (-(mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ v₀)) 0 := by
      have hcγ_d' : HasDerivAt (fun t : ℝ => c (γM t))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ v₀) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hcγ_d
      simpa [Function.comp_def] using hcγ_d'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hRγ_d : HasDerivAt (fun t : ℝ => c (R Real.pi (γM t)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (vCurve Real.pi)) 0 := by
      have hRγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t => R Real.pi (γM t)) 0 :=
        (hR_sm Real.pi p₀).comp (0 : ℝ) (hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩))
      have hcR_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (R Real.pi (γM 0)) := by
        change ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (R Real.pi p₀)
        rw [show R Real.pi p₀ = p₀ from hfix Real.pi]
        exact contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src
      have hm := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
        (hcR_at.mdifferentiableAt (by simp)) (hRγ_sm.mdifferentiableAt (by simp))) (1 : ℝ)
      have hcomp := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
        ((hR_sm Real.pi p₀).mdifferentiableAt (by simp))
        ((hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).mdifferentiableAt (by simp))) (1 : ℝ)
      have htr_c : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ w := by
        rintro _ rfl _; rfl
      rw [mfderiv_eq_fderiv] at hm
      change fderiv ℝ (fun t => c (R Real.pi (γM t))) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (R Real.pi p₀)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (R Real.pi ∘ γM) 0 (1 : ℝ)) at hm
      rw [htr_c (R Real.pi p₀) (hfix Real.pi), hcomp] at hm
      exact (((hcR_at.comp (0 : ℝ) hRγ_sm).contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt).congr_deriv hm
    have heq_w : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (vCurve Real.pi) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (-v₀) := by
      rw [map_neg]
      exact hRγ_d.unique (hneg_d.congr_of_eventuallyEq heq_c)
    exact (AtlasChart.deriv_invertible c hc_atlas hp₀_src).injective heq_w
  let cInv : Coord5 →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p₀ :=
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm (c p₀)
  have hcInv_left : ∀ w : TangentSpace 𝓘(ℝ, Coord5) p₀,
      cInv (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ w) = w := fun w => by
    have hev : (c.symm : Coord5 → S.M) ∘ (c : S.M → Coord5) =ᶠ[𝓝 p₀] id :=
      Filter.mem_of_superset (c.open_source.mem_nhds hp₀_src) (fun z hz => c.left_inv hz)
    have hc1 := mfderiv_comp p₀
      ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp₀_src)).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src).mdifferentiableAt (by simp))
    have hv := DFunLike.congr_fun hc1 w
    rw [hev.mfderiv_eq, mfderiv_id] at hv; exact hv.symm
  have hcInv_right : ∀ x : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (cInv x) = x := fun x => by
    have hev : (c : S.M → Coord5) ∘ (c.symm : Coord5 → S.M) =ᶠ[𝓝 (c p₀)] id :=
      Filter.mem_of_superset (c.open_target.mem_nhds (c.map_source hp₀_src)) (fun z hz => c.right_inv hz)
    have hc1 := mfderiv_comp (c p₀)
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rw [c.left_inv hp₀_src]; exact hp₀_src)).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp₀_src)).mdifferentiableAt (by simp))
    have hv := DFunLike.congr_fun hc1 x
    rw [hev.mfderiv_eq, mfderiv_id] at hv
    have hv' : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (c.symm (c p₀)) (cInv x) = x := hv.symm
    have htr : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ w := by
      rintro _ rfl _; rfl
    rwa [htr (c.symm (c p₀)) (c.left_inv hp₀_src) (cInv x)] at hv'
  let u : TangentSpace 𝓘(ℝ, Coord5) p₀ := cInv (deriv wCurve 0)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hdw0 : deriv wCurve 0 = 0 := by
      have h := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀) hu0
      rwa [hcInv_right, map_zero] at h
    have hdw_all : ∀ θ : ℝ, deriv wCurve θ = 0 := by
      intro θ
      let Rθd : Coord5 →L[ℝ] Coord5 := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R θ) p₀
      let Lθ : Coord5 →L[ℝ] Coord5 :=
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀).comp (Rθd.comp cInv)
      have hshift : ∀ h : ℝ, wCurve (θ + h) = Lθ (wCurve h) := fun h => by
        have hRadd : R (θ + h) = R θ ∘ R h := by
          funext p; simp only [Function.comp_apply, R]; rw [← S.axial_add]; ring_nf
        have hcomp := DFunLike.congr_fun
          (mfderiv_comp p₀ ((hR_sm θ (R h p₀)).mdifferentiableAt (by simp))
            ((hR_sm h p₀).mdifferentiableAt (by simp))) v₀
        have htrR : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R θ) p₁ w =
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R θ) p₀ w := by rintro _ rfl _; rfl
        have hv_eq : vCurve (θ + h) = Rθd (vCurve h) := by
          change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (R (θ + h)) p₀ v₀ = _
          rw [hRadd]
          exact hcomp.trans (htrR (R h p₀) (hfix h) _)
        dsimp only [wCurve, Lθ]
        rw [hv_eq]
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (Rθd (vCurve h)) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (Rθd (cInv (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (vCurve h))))
        rw [hcInv_left]
      have hd1 : HasDerivAt (fun h : ℝ => wCurve (θ + h)) (deriv wCurve θ) 0 := by
        have hlin : HasDerivAt (fun h : ℝ => θ + h) 1 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) θ).fun_add (hasDerivAt_id' (0 : ℝ))
        have hdw : HasDerivAt wCurve (deriv wCurve θ) (θ + (0 : ℝ)) := by
          rw [add_zero]; exact (hwCurve_sm.differentiable (by simp) θ).hasDerivAt
        simpa [Function.comp_def] using hdw.scomp (0 : ℝ) hlin
      have hd2 : HasDerivAt (fun h : ℝ => Lθ (wCurve h)) (Lθ (deriv wCurve 0)) 0 :=
        Lθ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hwCurve_sm.differentiable (by simp) 0).hasDerivAt
      have heq := hd1.unique (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => hshift h))
      rw [hdw0, map_zero] at heq; exact heq
    have hconst : wCurve Real.pi = wCurve 0 :=
      is_const_of_deriv_eq_zero (hwCurve_sm.differentiable (by simp)) hdw_all Real.pi 0
    have hv_eq : vCurve Real.pi = vCurve 0 := by
      have h := congrArg cInv hconst
      simpa only [wCurve, hcInv_left] using h
    rw [hvpi_eq, hv0_eq] at hv_eq
    have hv0_zero : v₀ = 0 := by
      have : (2 : ℝ) • v₀ = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv_eq.symm
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    change S.g.form p₀ v₀ v₀ = 1 at hγ_unit
    rw [hv0_zero, map_zero] at hγ_unit
    norm_num at hγ_unit
  have hu_pos : 0 < S.g.form p₀ u u := by
    let x₀ : HorizonCylinder S.H := hcMk 0 q₀
    have hmap_x0 : S.sliceCollar.map x₀ = p₀ := S.sliceCollar_zero q₀
    have htr_c : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ w := by
      rintro _ rfl _; rfl
    let dCol : (ℝ × Vec3) →L[ℝ] Coord5 :=
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.sliceCollar.map x₀)).comp
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀)
    let rng : Submodule ℝ Coord5 := LinearMap.range dCol.toLinearMap
    have hrng_closed : IsClosed (rng : Set Coord5) := Submodule.closed_of_finiteDimensional rng
    have hw_mem : ∀ θ : ℝ, wCurve θ ∈ rng := fun θ => by
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((hR_sm θ p₀).mdifferentiableAt (by simp))
          ((hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)).mdifferentiableAt (by simp))) (1 : ℝ)
      have hw_eq : wCurve θ =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (R θ ∘ γM) 0 (1 : ℝ)) := by
        dsimp only [wCurve, vCurve]; rw [hcomp]; rfl
      rw [hw_eq]
      exact curve_horizon_velocity_mem_collar_range S hε
        ((hR_sm θ).comp_contMDiffOn hγM_sm) (hfix θ)
        (fun t => axialFlow_mem_horizonEmb_range S ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (γ_s t))
        hc_atlas hp₀_src
    have hdw_mem : deriv wCurve 0 ∈ rng := by
      have htend : Tendsto (fun h : ℝ => h⁻¹ • (wCurve (0 + h) - wCurve 0)) (𝓝[≠] 0) (𝓝 (deriv wCurve 0)) :=
        hasDerivAt_iff_tendsto_slope_zero.mp (hwCurve_sm.differentiable (by simp) 0).hasDerivAt
      exact hrng_closed.mem_of_tendsto htend (Filter.Eventually.of_forall fun h =>
        rng.smul_mem h⁻¹ (rng.sub_mem (hw_mem (0 + h)) (hw_mem 0)))
    obtain ⟨w_col, hw_col⟩ := hdw_mem
    let v_col : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ w_col
    have hu_eq : v_col = u := by
      have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ v_col =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ u := by
        rw [← htr_c (S.sliceCollar.map x₀) hmap_x0 v_col]
        exact hw_col.trans (hcInv_right (deriv wCurve 0)).symm
      exact (AtlasChart.deriv_invertible c hc_atlas hp₀_src).injective h1
    have hw_ne : w_col ≠ 0 := by
      intro h0; apply hu_ne
      have hv0 : v_col = 0 := by dsimp only [v_col]; rw [h0, map_zero]
      exact hu_eq.symm.trans hv0
    have hpos := S.sliceCollar.spacelike x₀ w_col hw_ne
    unfold LorentzianMetric.sliceFlat at hpos
    change 0 < S.g.form (S.sliceCollar.map x₀) v_col v_col at hpos
    have htr_g : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5), S.g.form p₁ w w = S.g.form p₀ w w := by
      rintro _ rfl _; rfl
    rw [htr_g (S.sliceCollar.map x₀) hmap_x0 v_col, hu_eq] at hpos
    exact hpos
  refine ⟨u, hu_pos, fun i => ?_⟩
  have hφi := (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).contDiffAt.comp (0, (0 : ℝ)) (hφ_at 0)
  have hp1_at : ContDiffAt ℝ ∞ (WeylMap.partialP 1 (fun u => φ u i)) (0, 0) :=
    (hφi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hline : HasDerivAt (fun θ : ℝ => (θ, (0 : ℝ))) (1, 0) 0 :=
    hasDerivAt_pair (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h2 : HasDerivAt (fun θ : ℝ => WeylMap.partialP 1 (fun u => φ u i) (θ, (0 : ℝ)))
      (WeylMap.partialP 0 (WeylMap.partialP 1 (fun u => φ u i)) (0, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (θ, (0 : ℝ))) (0 : ℝ)
      (hp1_at.differentiableAt (by simp)).hasFDerivAt hline
  have hw_eq_i : (fun θ : ℝ => wCurve θ i) = fun θ => WeylMap.partialP 1 (fun u => φ u i) (θ, 0) :=
    funext fun θ => congrFun (hvCurve_eq_partial θ) i
  have h3 : HasDerivAt (fun θ => wCurve θ i) (deriv wCurve 0 i) 0 := by
    have hp : HasFDerivAt (fun x : Coord5 => x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) (wCurve 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt
    exact hp.comp_hasDerivAt (0 : ℝ) (hwCurve_sm.differentiable (by simp) 0).hasDerivAt
  rw [hw_eq_i] at h3
  have hu_i : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ u) i = deriv wCurve 0 i := by
    dsimp only [u]; rw [hcInv_right]
  exact hu_i.trans (h3.unique h2)

private lemma tendsto_bilin_diag {α : Type*} {l : Filter α}
    {M : α → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ} {M₀ : Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ}
    {v : α → Coord5} {v₀ : Coord5}
    (hM : Tendsto M l (𝓝 M₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t => M t (v t) (v t)) l (𝓝 (M₀ v₀ v₀)) := by
  have hbilin : ∀ (B : Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) (w : Coord5),
      B w w = ∑ i : Fin 5, ∑ j : Fin 5, w i * w j * B (Pi.single i 1) (Pi.single j 1) := by
    intro B w
    have hw : w = ∑ i : Fin 5, w i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hbilin]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hwi : Tendsto (fun t => v t i) l (𝓝 (v₀ i)) := ((continuous_apply i).tendsto v₀).comp hv
  have hwj : Tendsto (fun t => v t j) l (𝓝 (v₀ j)) := ((continuous_apply j).tendsto v₀).comp hv
  have hBij : Tendsto (fun t => M t (Pi.single i 1) (Pi.single j 1)) l
      (𝓝 (M₀ (Pi.single i 1) (Pi.single j 1))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.tendsto (M₀ (Pi.single i 1))).comp
      (((ContinuousLinearMap.apply ℝ (Coord5 →L[ℝ] ℝ) (Pi.single i 1)).continuous.tendsto M₀).comp hM)
  exact (hwi.mul hwj).mul hBij

/-- General simple-zero pole order theorem: if `γ_s : (-ε, ε) → S.H` is smooth with unit speed
at `0`, `v ∈ ℤ²` fixes `p₀ = S.horizonEmb (γ_s 0)`, and the `π`-rotation in `S¹_v` reflects
`γ_s(t) ↦ γ_s(-t)`, then `g(Φ_v, Φ_v)(S.horizonEmb (γ_s t)) / t²` has a strictly positive limit
as `t → 0`. -/
theorem pole_norm_second_order_pos (S : SmoothVacuumBlackHoleExterior)
    {ε : ℝ} (hε : 0 < ε) (v : ℤ × ℤ) (γ_s : ℝ → S.H)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_s (Ioo (-ε) ε))
    (hγ_unit : S.g.form (S.horizonEmb (γ_s 0))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_s) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_s) 0 (1 : ℝ)) = 1)
    (hv_zero : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_s 0)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_s 0)) = 0)
    (hrefl : ∀ t, |t| < ε →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_s t)) =
      S.horizonEmb (γ_s (-t))) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      Tendsto (fun t : ℝ =>
        S.g.form (S.horizonEmb (γ_s t))
          ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_s t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_s t)))
          ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_s t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_s t))) / t ^ 2)
        (𝓝[≠] 0) (𝓝 β₀) := by
  let q₀ : S.H := γ_s 0
  let p₀ : S.M := S.horizonEmb q₀
  let γM : ℝ → S.M := S.horizonEmb ∘ γ_s
  have hγM_eq : ∀ t, γM t = S.sliceCollar.map (hcMk 0 (γ_s t)) := fun t => (S.sliceCollar_zero (γ_s t)).symm
  have hγM_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γM (Ioo (-ε) ε) :=
    (S.sliceCollar.embedded.contMDiff.comp_contMDiffOn
      (contMDiffOn_hcMk contMDiffOn_const hγ_sm)).congr fun t _ => hγM_eq t
  let F : Plane → S.M := fun u => S.axialFlow ((v.1 : ℝ) * u.1) ((v.2 : ℝ) * u.1) (γM u.2)
  let U_F : Set Plane := Set.univ ×ˢ Ioo (-ε) ε
  have hU_F_open : IsOpen U_F := isOpen_univ.prod isOpen_Ioo
  have hF_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ F U_F := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u : Plane => (v.1 : ℝ) * u.1) U_F :=
      (contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u : Plane => (v.2 : ℝ) * u.1) U_F :=
      (contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (fun u : Plane => γM u.2) U_F :=
      hγM_sm.comp contDiff_snd.contMDiff.contMDiffOn (fun u hu => hu.2)
    exact S.axial_smooth.comp_contMDiffOn ((h1.prodMk h2).prodMk h3)
  let c : OpenPartialHomeomorph S.M Coord5 := chartAt Coord5 p₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas p₀
  let φ : Plane → Coord5 := fun u => c (F u)
  have hφ_at0 : ContDiffAt ℝ ∞ φ (0, 0) := by
    have hF_at := hF_sm.contMDiffAt (hU_F_open.mem_nhds
      (show ((0 : ℝ), (0 : ℝ)) ∈ U_F from ⟨trivial, ⟨by linarith, hε⟩⟩))
    have hF00 : F (0, 0) = p₀ := by simp [F, S.axial_zero]; rfl
    have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (F (0, 0)) := by
      rw [hF00]; exact contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src
    exact (hc_at.comp (0, (0 : ℝ)) hF_at).contDiffAt
  obtain ⟨u, hu_pos, hu_mixed⟩ :=
    pole_rot_velocity_nonzero_spacelike S hε v γ_s hγ_sm hγ_unit hv_zero hrefl
  -- Now connect `∂_t ∂_θ φ(0, 0) = ∂_θ ∂_t φ(0, 0) = c'(p₀) u` by Clairaut!
  let Vc : ℝ → Coord5 := fun t => fun i => WeylMap.partialP 0 (fun u => φ u i) (0, t)
  have hVc_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      Vc t = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (γM t)
        ((v.1 : ℝ) • S.Φ₁ (γM t) + (v.2 : ℝ) • S.Φ₂ (γM t)) := by
    have hopen : IsOpen (Ioo (-ε) ε ∩ γM ⁻¹' c.source) :=
      (hγM_sm.continuousOn).isOpen_inter_preimage isOpen_Ioo c.open_source
    filter_upwards [hopen.mem_nhds ⟨⟨by linarith, hε⟩, hp₀_src⟩] with t ⟨ht_oo, ht_src⟩
    have hφ_t : ContDiffAt ℝ ∞ φ (0, t) := by
      have hF_t := hF_sm.contMDiffAt (hU_F_open.mem_nhds
        (show ((0 : ℝ), t) ∈ U_F from ⟨trivial, ht_oo⟩))
      have hc_t : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (F (0, t)) := by
        simpa [F, S.axial_zero] using contMDiffAt_of_mem_maximalAtlas hc_atlas ht_src
      exact (hc_t.comp (0, t) hF_t).contDiffAt
    let g_t : ℝ → S.M := fun θ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (γM t)
    have hg_t0 : g_t 0 = γM t := by simp [g_t, S.axial_zero]
    have hg_t_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ g_t 0 :=
      (S.axial_smooth.comp ((((contDiff_const.mul contDiff_id).contMDiff).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff)).prodMk contMDiff_const)) 0
    have hc_gt : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (g_t 0) := by
      rw [hg_t0]
      exact contMDiffAt_of_mem_maximalAtlas hc_atlas ht_src
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) (hc_gt.mdifferentiableAt (by simp))
        (hg_t_sm.mdifferentiableAt (by simp))) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hcomp
    have hfd_θ : fderiv ℝ (fun θ : ℝ => φ (θ, t)) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (γM t)
          ((v.1 : ℝ) • S.Φ₁ (γM t) + (v.2 : ℝ) • S.Φ₂ (γM t)) := by
      have htr : ∀ (p₁ : S.M) (_ : p₁ = γM t) (w : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (γM t) w := by
        rintro _ rfl _; rfl
      have h1 : fderiv ℝ (fun θ : ℝ => φ (θ, t)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (g_t 0)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g_t 0 (1 : ℝ)) := hcomp
      rw [h1, htr _ hg_t0, mfderiv_axialFlow_lin S (v.1 : ℝ) (v.2 : ℝ) (γM t)]
    rw [← hfd_θ]
    funext i
    have hφi := (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).contDiffAt.comp (0, t) hφ_t
    have hline : HasDerivAt (fun θ : ℝ => (θ, t)) (dir 0) 0 :=
      hasDerivAt_pair (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t)
    have h1 := (hφi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun θ : ℝ => φ (θ, t) i) ((fderiv ℝ (fun θ => φ (θ, t)) 0 (1 : ℝ)) i) 0 := by
      have hφθ : ContDiffAt ℝ ∞ (fun θ : ℝ => φ (θ, t)) 0 :=
        ContDiffAt.comp (g := φ) (f := fun θ : ℝ => (θ, t)) (0 : ℝ) hφ_t
          (contDiffAt_id.prodMk contDiffAt_const)
      have hp : HasFDerivAt (fun x : Coord5 => x i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) (φ (0, t)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt
      exact hp.comp_hasDerivAt (0 : ℝ) (hφθ.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    exact h1.unique h2
  have hVc0 : Vc 0 = 0 := by
    rw [hVc_eq.self_of_nhds, show γM 0 = p₀ from rfl, hv_zero, map_zero]
  have hVc_deriv : HasDerivAt Vc (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ u) 0 := by
    apply hasDerivAt_coord5_nhs
    intro i
    have hφi : ContDiffAt ℝ ∞ (fun z => φ z i) (0, 0) :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).contDiffAt.comp (0, (0 : ℝ)) hφ_at0
    have hcomm := WeylMap.partialP_comm (hφi.of_le (by simp)) 1 0
    have hp0_at : ContDiffAt ℝ ∞ (WeylMap.partialP 0 (fun u => φ u i)) (0, 0) :=
      (hφi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h1 := (hp0_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_pair (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id (0 : ℝ)))
    change HasDerivAt (fun t => Vc t i) (WeylMap.partialP 1 (WeylMap.partialP 0 (fun u => φ u i)) (0, 0)) 0 at h1
    have hmi : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ u) i =
        WeylMap.partialP 0 (WeylMap.partialP 1 (fun z => φ z i)) (0, 0) := hu_mixed i
    rw [hmi, ← hcomm]
    exact h1
  -- Finally pass to the limit `t → 0` using `AtlasChart.metricInChart`!
  refine ⟨S.g.form p₀ u u, hu_pos, ?_⟩
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • Vc t) (𝓝[≠] 0)
      (𝓝 (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ u)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hVc_deriv
    simpa [hVc0, sub_zero] using h
  have hcγ_cont : ContinuousAt (fun t => c (γM t)) 0 :=
    ContinuousAt.comp (f := γM) (c.continuousOn.continuousAt (c.open_source.mem_nhds hp₀_src))
      (hγM_sm.contMDiffAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩))).continuousAt
  have hmet_cont : ContinuousAt (fun t =>
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (γM t))) 0 :=
    ContinuousAt.comp (f := fun t => c (γM t))
      ((AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_atlas).continuousOn.continuousAt
        (c.open_target.mem_nhds (c.map_source hp₀_src))) hcγ_cont
  have hmet_t : Tendsto (fun t =>
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (γM t))) (𝓝[≠] 0)
      (𝓝 (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c p₀))) :=
    hmet_cont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun t : ℝ =>
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (γM t))
        (t⁻¹ • Vc t) (t⁻¹ • Vc t)) (𝓝[≠] 0) (𝓝 (S.g.form p₀ u u)) := by
    rw [← metricInChart_eval S hc_atlas hp₀_src u u]
    exact tendsto_bilin_diag hmet_t hslope
  refine htend_rhs.congr' ?_
  have hopen : IsOpen (Ioo (-ε) ε ∩ γM ⁻¹' c.source) :=
    (hγM_sm.continuousOn).isOpen_inter_preimage isOpen_Ioo c.open_source
  filter_upwards [nhdsWithin_le_nhds hVc_eq,
    nhdsWithin_le_nhds (hopen.mem_nhds ⟨⟨by linarith, hε⟩, hp₀_src⟩), self_mem_nhdsWithin]
    with t hVc_t ⟨_, ht_src⟩ (ht_ne : t ≠ 0)
  let w_t : TangentSpace 𝓘(ℝ, Coord5) (γM t) :=
    (v.1 : ℝ) • S.Φ₁ (γM t) + (v.2 : ℝ) • S.Φ₂ (γM t)
  have hw_smul : t⁻¹ • Vc t = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (γM t) (t⁻¹ • w_t) := by
    rw [hVc_t, map_smul]
  rw [hw_smul, metricInChart_eval S hc_atlas ht_src, S.g.symmetric, map_smul,
    S.g.symmetric, map_smul, smul_eq_mul, smul_eq_mul]
  change t⁻¹ * (t⁻¹ * S.g.form (γM t) w_t w_t) = S.g.form (γM t) w_t w_t / t ^ 2
  field_simp [ht_ne]

/-! ## 4. Nondegenerate `μ > 0`, Causal Exclusion of `ρ < 0`, and Collar Neighborhood Coverage -/

/-- For a nondegenerate horizon (`0 < S.κ`), the transverse inner product
`μ(q) := g(K_H, ∂_ρ σ_ρ(0, q))` is strictly positive everywhere on `S.H`. -/
theorem sliceCollar_mu_pos {S : SmoothVacuumBlackHoleExterior} (c1 : OrbitManifoldData S)
    (hκ : 0 < S.κ) :
    ∀ q : S.H, 0 < S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q) (1, 0)) := by
  let hm := c1.horizonMeridian
  let μ : S.H → ℝ := fun q =>
    S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q) (1, 0))
  have hμ_ne : ∀ q : S.H, μ q ≠ 0 := S.sliceCollar_transverse
  -- Step A: prove `μ` is continuous on `S.H` using `AtlasChart.metricInChart`
  have hμ_cont : Continuous μ := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let x₀ : HorizonCylinder S.H := (0, q₀)
    let p₀ : S.M := S.horizonEmb q₀
    let c := chartAt Coord5 p₀
    let uH := chartAt Vec3 q₀
    have hc_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coord5)) (n := ∞) p₀
    have huH_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Vec3)) (n := ∞) q₀
    have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
    have hq₀_src : q₀ ∈ uH.source := mem_chart_source Vec3 q₀
    let F_loc : ℝ × Vec3 → Coord5 := fun y => c (S.sliceCollar.map (hcMk y.1 (uH.symm y.2)))
    have hF_loc_at : ContDiffAt ℝ ∞ F_loc (0, uH q₀) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞
          (fun y : ℝ × Vec3 => hcMk y.1 (uH.symm y.2)) (0, uH q₀) :=
        contMDiffAt_hcMk contDiff_fst.contMDiff.contMDiffAt
          ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas (uH.map_source hq₀_src)).comp
            (0, uH q₀) contDiff_snd.contMDiff.contMDiffAt)
      have h2 := (S.sliceCollar.embedded.contMDiff (hcMk 0 (uH.symm (uH q₀)))).comp (0, uH q₀) h1
      have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (S.sliceCollar.map (hcMk 0 (uH.symm (uH q₀)))) := by
        rw [uH.left_inv hq₀_src, sliceCollar_hcMk_zero]; exact contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src
      exact (hc_at.comp (0, uH q₀) h2).contDiffAt
    have hq_cont : ContinuousAt (fun q : S.H => S.horizonEmb q) q₀ :=
      (S.sliceCollar.embedded.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id : Continuous (fun q : S.H => hcMk 0 q))).continuousAt.congr
        (Filter.Eventually.of_forall fun q => sliceCollar_hcMk_zero S q)
    have hc_emb : ContinuousAt (fun q : S.H => c (S.horizonEmb q)) q₀ :=
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hp₀_src)).comp hq_cont
    have hmet_cont : ContinuousAt (fun q : S.H =>
        AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (S.horizonEmb q))) q₀ := by
      have hm_at : ContinuousAt (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c) (c p₀) :=
        (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_atlas).continuousOn.continuousAt
          (c.open_target.mem_nhds (c.map_source hp₀_src))
      exact ContinuousAt.comp (f := fun q : S.H => c (S.horizonEmb q)) hm_at hc_emb
    have hK_cont : ContinuousAt (fun q : S.H =>
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))) q₀ := by
      have htot : ContinuousAt (fun q : S.H =>
          Bundle.TotalSpace.mk' Coord5 (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))) q₀ :=
        (S.horizon.smooth_generator.continuous.continuousAt).comp hq_cont
      have ht : ContinuousAt (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c)
          (Bundle.TotalSpace.mk' Coord5 p₀ (S.horizon.generator p₀)) :=
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src).contMDiffAt_tangentMap (m := ∞) (by simp)).continuousAt
      have ho : ContinuousAt
          (fun x : TangentBundle 𝓘(ℝ, Coord5) Coord5 => x.2)
          (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c
            (Bundle.TotalSpace.mk' Coord5 p₀ (S.horizon.generator p₀))) :=
        (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 𝓘(ℝ, Coord5)).continuous.continuousAt
      have h1 : ContinuousAt (fun q : S.H =>
          tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c
            (Bundle.TotalSpace.mk' Coord5 (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q)))) q₀ :=
        ContinuousAt.comp (f := fun q : S.H =>
          Bundle.TotalSpace.mk' Coord5 (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))) ht htot
      exact ContinuousAt.comp (f := fun q : S.H =>
          tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c
            (Bundle.TotalSpace.mk' Coord5 (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q)))) ho h1
    have huH_cont : ContinuousAt (fun q : S.H => ((0 : ℝ), uH q)) q₀ :=
      continuousAt_const.prodMk (uH.continuousOn_toFun.continuousAt (uH.open_source.mem_nhds hq₀_src))
    have hV_cont : ContinuousAt (fun q : S.H => fderiv ℝ F_loc (0, uH q) ((1 : ℝ), (0 : Vec3))) q₀ := by
      have hfd : ContinuousAt (fderiv ℝ F_loc) (0, uH q₀) :=
        (hF_loc_at.fderiv_right (m := ∞) (by simp)).continuousAt
      exact (ContinuousAt.comp (f := fun q : S.H => ((0 : ℝ), uH q)) hfd huH_cont).clm_apply continuousAt_const
    refine ((hmet_cont.clm_apply hK_cont).clm_apply hV_cont).congr ?_
    filter_upwards [uH.open_source.mem_nhds hq₀_src,
      hq_cont.preimage_mem_nhds (c.open_source.mem_nhds hp₀_src)] with q hqu hqc
    have hV_eq : fderiv ℝ F_loc (0, uH q) ((1 : ℝ), (0 : Vec3)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.horizonEmb q)
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q) (1, 0)) := by
      have hcurve : (fun ρ : ℝ => F_loc (ρ, uH q)) = fun ρ => c (S.sliceCollar.map (hcMk ρ q)) := by
        funext ρ; simp [F_loc, uH.left_inv hqu]
      have hF_q : ContDiffAt ℝ ∞ F_loc (0, uH q) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞
            (fun y : ℝ × Vec3 => hcMk y.1 (uH.symm y.2)) (0, uH q) :=
          contMDiffAt_hcMk contDiff_fst.contMDiff.contMDiffAt
            ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas (uH.map_source hqu)).comp
              (0, uH q) contDiff_snd.contMDiff.contMDiffAt)
        have h2 := (S.sliceCollar.embedded.contMDiff (hcMk 0 (uH.symm (uH q)))).comp (0, uH q) h1
        have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (S.sliceCollar.map (hcMk 0 (uH.symm (uH q)))) := by
          rw [uH.left_inv hqu, sliceCollar_hcMk_zero]; exact contMDiffAt_of_mem_maximalAtlas hc_atlas hqc
        exact (hc_at.comp (0, uH q) h2).contDiffAt
      have h1 := (hF_q.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_pair (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (uH q)))
      dsimp only [Function.comp_def] at h1
      rw [hcurve] at h1
      have hpath : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun ρ : ℝ => hcMk ρ q) 0 :=
        contMDiffAt_hcMk contMDiffAt_id contMDiffAt_const
      have hm1 := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ)
          ((contMDiffAt_of_mem_maximalAtlas hc_atlas
            (by change S.sliceCollar.map (hcMk 0 q) ∈ c.source; rw [sliceCollar_hcMk_zero]; exact hqc)).mdifferentiableAt (by simp))
          (((S.sliceCollar.embedded.contMDiff (hcMk 0 q)).mdifferentiableAt (by simp)).comp (0 : ℝ)
            (hpath.mdifferentiableAt (by simp)))) (1 : ℝ)
      have hm2 := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((S.sliceCollar.embedded.contMDiff (hcMk 0 q)).mdifferentiableAt (by simp))
          (hpath.mdifferentiableAt (by simp))) (1 : ℝ)
      have hpd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ q) 0 (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) :=
        (mfderiv_hcMk mdifferentiableAt_id mdifferentiableAt_const (1 : ℝ)).trans
          (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl))
      rw [mfderiv_eq_fderiv] at hm1
      change fderiv ℝ (fun ρ => c (S.sliceCollar.map (hcMk ρ q))) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.sliceCollar.map (hcMk 0 q))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ fun ρ => hcMk ρ q) 0 (1 : ℝ)) at hm1
      have h2 := ((h1.differentiableAt).hasFDerivAt.hasDerivAt).congr_deriv hm1
      have heq := h1.unique h2
      rw [heq]
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb q) (w : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₁ w = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (S.horizonEmb q) w := by
        rintro _ rfl _; rfl
      rw [htr _ (sliceCollar_hcMk_zero S q)]
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ fun ρ => hcMk ρ q) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ => hcMk ρ q) 0 (1 : ℝ)) at hm2
      rw [hpd] at hm2
      rw [hm2]; rfl
    rw [hV_eq, metricInChart_eval S hc_atlas hqc]
  -- Step B: evaluate sign at `q_mid := hm.γ (hm.L_H / 2)` where `s ∈ (0, L_H)` so `det λ(0) > 0`
  let q_mid : S.H := hm.γ (hm.L_H / 2)
  have hmid_oo : hm.s q_mid ∈ Ioo 0 hm.L_H := by
    rw [hm.s_γ (hm.L_H / 2) ⟨by linarith [hm.L_H_pos], by linarith [hm.L_H_pos]⟩]
    exact ⟨by linarith [hm.L_H_pos], by linarith [hm.L_H_pos]⟩
  have hμ_mid_pos : 0 < μ q_mid := by
    let γ : ℝ → S.M := fun ρ => S.sliceCollar.map (hcMk ρ q_mid)
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ :=
      S.sliceCollar.embedded.contMDiff.comp (contMDiff_hcMk contMDiff_id contMDiff_const)
    let C := WeylMap.corotatingChange S.Ω₁ S.Ω₂
    let Gc : ℝ → Mat := fun ρ => Cᵀ * S.killingGram (γ ρ) * C
    have hGc_sm : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun ρ => Gc ρ i j) := fun i j => by
      have hG := fun a b => contDiffOn_univ.mp (killingGram_comp_smooth S hγ_sm.contMDiffOn a b)
      have hfn : (fun ρ => Gc ρ i j) = fun ρ => ∑ a : Fin 3, (∑ b : Fin 3, C b i * S.killingGram (γ ρ) b a) * C a j := by
        funext ρ; simp [Gc, Matrix.mul_apply]
      rw [hfn]
      exact ContDiff.sum fun a _ => (ContDiff.sum fun b _ => contDiff_const.mul (hG b a)).mul contDiff_const
    -- At `ρ = 0`: `Gc 0 0 0 = 0`, `Gc 0 0 1 = 0`, `Gc 0 0 2 = 0`, `deriv (Gc · 0 0) 0 = -2 κ μ(q_mid)`
    have hGc_ker : ∀ i : Fin 3, Gc 0 i 0 = 0 ∧ Gc 0 0 i = 0 := by
      have hker := killingGram_horizon_kernel S (0, q_mid)
      have hhor : S.horizon.map (0, q_mid) = γ 0 := by
        rw [S.horizon_map_eq, S.station_zero]; exact (S.sliceCollar_zero q_mid).symm
      rw [hhor] at hker
      have hC0 : ∀ k : Fin 3, C k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by
        fin_cases k <;> simp [C, WeylMap.corotatingChange]
      have hcol0 : ∀ i : Fin 3, (S.killingGram (γ 0) * C) i 0 = 0 := fun i => by
        have hi := congrFun hker i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hC0] using hi
      have hsym0 : (Gc 0)ᵀ = Gc 0 := by
        simp [Gc, Matrix.transpose_mul, Matrix.mul_assoc, killingGram_symm]
      intro i
      have h1 : Gc 0 i 0 = 0 := by
        dsimp only [Gc]
        rw [Matrix.mul_assoc]
        simp [Matrix.mul_apply, hcol0]
      have h2 : Gc 0 0 i = 0 := by
        have h := congrFun (congrFun hsym0 0) i
        rw [Matrix.transpose_apply] at h
        rw [← h]; exact h1
      exact ⟨h1, h2⟩
    have hGc00_eq : ∀ ρ : ℝ, Gc ρ 0 0 = S.g.form (γ ρ) (S.horizon.generator (γ ρ)) (S.horizon.generator (γ ρ)) := by
      intro ρ
      have hC0 : ∀ k : Fin 3, C k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by
        fin_cases k <;> simp [C, WeylMap.corotatingChange]
      simp only [Gc, Matrix.mul_apply, Matrix.transpose_apply, hC0, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, S.horizon_generator_eq]
      have hlin : ∀ u v w : TangentSpace 𝓘(ℝ, Coord5) (γ ρ),
          S.g.form (γ ρ) (u + v) w = S.g.form (γ ρ) u w + S.g.form (γ ρ) v w := fun u v w => by
        rw [S.g.symmetric, map_add, S.g.symmetric (γ ρ) w u, S.g.symmetric (γ ρ) w v]
      have hsm : ∀ (a : ℝ) (u w : TangentSpace 𝓘(ℝ, Coord5) (γ ρ)),
          S.g.form (γ ρ) (a • u) w = a * S.g.form (γ ρ) u w := fun a u w => by
        rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric (γ ρ) w u]
      rw [hlin, hlin, hsm, hsm]
      simp only [map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hGc00_deriv : HasDerivAt (fun ρ => Gc ρ 0 0) (-2 * S.κ * μ q_mid) 0 := by
      have hfun : (fun ρ => Gc ρ 0 0) =
          (fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) ∘ γ :=
        funext hGc00_eq
      rw [hfun]
      have hK_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞
          (fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) := by
        intro p
        have h : ContMDiffAt 𝓘(ℝ, Coord5) ((𝓘(ℝ, Coord5)).prod 𝓘(ℝ, ℝ)) ∞ (fun q =>
            Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial S.M ℝ) q
              (S.g.form q (S.horizon.generator q) (S.horizon.generator q))) p :=
          (S.g.smooth_form p).clm_bundle_apply₂ (S.horizon.smooth_generator p) (S.horizon.smooth_generator p)
        exact (Bundle.contMDiffAt_section p).mp h
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((hK_sm (γ 0)).mdifferentiableAt (by simp))
          ((hγ_sm 0).mdifferentiableAt (by simp))) (1 : ℝ)
      have hsg := S.horizon_surfaceGravity (0, q_mid)
      have hhor : S.horizon.map (0, q_mid) = γ 0 := by
        rw [S.horizon_map_eq, S.station_zero]; exact (sliceCollar_hcMk_zero S q_mid).symm
      have hγ_vel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q_mid) (1, 0) := by
        have hp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun ρ : ℝ => hcMk ρ q_mid) 0 :=
          contMDiffAt_hcMk contMDiffAt_id contMDiffAt_const
        have hc := DFunLike.congr_fun
          (mfderiv_comp (0 : ℝ) ((S.sliceCollar.embedded.contMDiff (hcMk 0 q_mid)).mdifferentiableAt (by simp))
            (hp.mdifferentiableAt (by simp))) (1 : ℝ)
        have hpd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ q_mid) 0 (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) :=
          (mfderiv_hcMk mdifferentiableAt_id mdifferentiableAt_const (1 : ℝ)).trans
            (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl))
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ fun ρ => hcMk ρ q_mid) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q_mid)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ => hcMk ρ q_mid) 0 (1 : ℝ)) at hc
        rw [hpd] at hc
        exact hc
      have hval : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ)
          (fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) (γ 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) = -2 * S.κ * μ q_mid := by
        have htr : ∀ (p₁ : S.M) (_ : p₁ = γ 0) (v : Coord5),
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ)
              (fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) p₁ v =
            -2 * S.κ * S.g.form p₁ (S.horizon.generator p₁) v →
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ)
              (fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) (γ 0) v =
            -2 * S.κ * S.g.form (γ 0) (S.horizon.generator (γ 0)) v := by rintro _ rfl _ h; exact h
        have h1 := htr (S.horizon.map (0, q_mid)) hhor (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) (hsg _)
        rw [h1, hγ_vel]; dsimp only [μ]
        have htr2 : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb q_mid) (v : Coord5),
            S.g.form p₁ (S.horizon.generator p₁) v =
            S.g.form (S.horizonEmb q_mid) (S.horizon.generator (S.horizonEmb q_mid)) v := by
          rintro _ rfl _; rfl
        exact congrArg (-2 * S.κ * ·) (htr2 (γ 0) (sliceCollar_hcMk_zero S q_mid) _)
      have hd_raw : HasDerivAt ((fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) ∘ γ)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
            ((fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) ∘ γ) 0 (1 : ℝ)) 0 := by
        have hdiff : DifferentiableAt ℝ ((fun y : S.M => S.g.form y (S.horizon.generator y) (S.horizon.generator y)) ∘ γ) 0 :=
          ((hK_sm.comp hγ_sm).contDiff.differentiable (by simp)).differentiableAt
        have h := hdiff.hasFDerivAt.hasDerivAt
        refine h.congr_deriv ?_
        rw [mfderiv_eq_fderiv]; rfl
      refine hd_raw.congr_deriv ?_
      exact hcomp.trans hval
    -- Angular determinant at `ρ = 0` is positive (`s ∈ (0, L_H)`)
    have hγ0_eq : γ 0 = S.sliceCollar.map (0, q_mid) := rfl
    have hang0 : 0 < WeylMap.angularDet (Gc 0) := by
      have h11 : 0 < S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₁ (γ 0)) := by
        have hne : S.Φ₁ (γ 0) ≠ 0 := fun h0 => by
          have h0' : S.Φ₁ (S.horizonEmb q_mid) = 0 := by rw [hγ0_eq, S.sliceCollar_zero] at h0; exact h0
          have hc := hm.s_open_regular q_mid hmid_oo ![1, 0] (by simp [h0'])
          exact one_ne_zero (congrFun hc 0)
        have hne' : (1 : ℝ) • S.Φ₁ (S.sliceCollar.map (0, q_mid)) +
            (0 : ℝ) • S.Φ₂ (S.sliceCollar.map (0, q_mid)) ≠ 0 := by
          rw [one_smul, zero_smul, add_zero]; exact hne
        have hpos := axial_tangent_spacelike_on_sliceCollar S 0 q_mid 1 0 hne'
        rw [one_smul, zero_smul, add_zero] at hpos
        exact hpos
      have hdet_eq : WeylMap.angularDet (Gc 0) =
          S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₁ (γ 0)) * S.g.form (γ 0) (S.Φ₂ (γ 0)) (S.Φ₂ (γ 0)) -
          (S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₂ (γ 0))) ^ 2 := by
        have h00 : Gc 0 1 1 = S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₁ (γ 0)) := by
          simp [Gc, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
        have h01 : Gc 0 1 2 = S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₂ (γ 0)) := by
          simp [Gc, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
        have h10 : Gc 0 2 1 = S.g.form (γ 0) (S.Φ₂ (γ 0)) (S.Φ₁ (γ 0)) := by
          simp [Gc, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
        have h11' : Gc 0 2 2 = S.g.form (γ 0) (S.Φ₂ (γ 0)) (S.Φ₂ (γ 0)) := by
          simp [Gc, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
        rw [WeylMap.angularDet, h00, h01, h10, h11', S.g.symmetric (γ 0) (S.Φ₂ (γ 0)) (S.Φ₁ (γ 0))]; ring
      let a := -S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₂ (γ 0))
      let b := S.g.form (γ 0) (S.Φ₁ (γ 0)) (S.Φ₁ (γ 0))
      have hV_ne : a • S.Φ₁ (S.sliceCollar.map (0, q_mid)) + b • S.Φ₂ (S.sliceCollar.map (0, q_mid)) ≠ 0 := fun h0 => by
        have h0' : a • S.Φ₁ (S.horizonEmb q_mid) + b • S.Φ₂ (S.horizonEmb q_mid) = 0 := by
          rwa [S.sliceCollar_zero] at h0
        have hc := hm.s_open_regular q_mid hmid_oo ![a, b] (by simpa using h0')
        exact h11.ne' (congrFun hc 1)
      have hpos : 0 < S.g.form (γ 0) (a • S.Φ₁ (γ 0) + b • S.Φ₂ (γ 0)) (a • S.Φ₁ (γ 0) + b • S.Φ₂ (γ 0)) :=
        axial_tangent_spacelike_on_sliceCollar S 0 q_mid a b hV_ne
      have hexp : S.g.form (γ 0) (a • S.Φ₁ (γ 0) + b • S.Φ₂ (γ 0)) (a • S.Φ₁ (γ 0) + b • S.Φ₂ (γ 0)) =
          b * WeylMap.angularDet (Gc 0) := by
        have hlin : ∀ w, S.g.form (γ 0) (a • S.Φ₁ (γ 0) + b • S.Φ₂ (γ 0)) w =
            a * S.g.form (γ 0) (S.Φ₁ (γ 0)) w + b * S.g.form (γ 0) (S.Φ₂ (γ 0)) w := fun w => by
          rw [S.g.symmetric, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            S.g.symmetric (γ 0) w (S.Φ₁ (γ 0)), S.g.symmetric (γ 0) w (S.Φ₂ (γ 0))]
        rw [hlin, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, S.g.symmetric (γ 0) (S.Φ₂ (γ 0)) (S.Φ₁ (γ 0)), hdet_eq]
        dsimp only [a, b]; ring
      rw [hexp] at hpos
      exact pos_of_mul_pos_right hpos h11.le
    -- Derivative of `det (Gc ρ)` at `ρ = 0` equals `(-2 κ μ(q_mid)) * angularDet (Gc 0)`
    have hdet_deriv : HasDerivAt (fun ρ => (Gc ρ).det) ((-2 * S.κ * μ q_mid) * WeylMap.angularDet (Gc 0)) 0 := by
      have h01_d := (hGc_sm 0 1).differentiable (by simp) 0 |>.hasDerivAt
      have h02_d := (hGc_sm 0 2).differentiable (by simp) 0 |>.hasDerivAt
      have h10_d := (hGc_sm 1 0).differentiable (by simp) 0 |>.hasDerivAt
      have h20_d := (hGc_sm 2 0).differentiable (by simp) 0 |>.hasDerivAt
      have h11_d := (hGc_sm 1 1).differentiable (by simp) 0 |>.hasDerivAt
      have h12_d := (hGc_sm 1 2).differentiable (by simp) 0 |>.hasDerivAt
      have h21_d := (hGc_sm 2 1).differentiable (by simp) 0 |>.hasDerivAt
      have h22_d := (hGc_sm 2 2).differentiable (by simp) 0 |>.hasDerivAt
      have hfun : (fun ρ => (Gc ρ).det) = fun ρ =>
          Gc ρ 0 0 * (Gc ρ 1 1 * Gc ρ 2 2 - Gc ρ 1 2 * Gc ρ 2 1) -
          Gc ρ 0 1 * (Gc ρ 1 0 * Gc ρ 2 2 - Gc ρ 1 2 * Gc ρ 2 0) +
          Gc ρ 0 2 * (Gc ρ 1 0 * Gc ρ 2 1 - Gc ρ 1 1 * Gc ρ 2 0) := by
        funext ρ; rw [Matrix.det_fin_three]; ring
      rw [hfun]
      have hd := ((hGc00_deriv.mul ((h11_d.mul h22_d).sub (h12_d.mul h21_d))).sub
        (h01_d.mul ((h10_d.mul h22_d).sub (h12_d.mul h20_d)))).add
        (h02_d.mul ((h10_d.mul h21_d).sub (h11_d.mul h20_d)))
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply, (hGc_ker 0).1, (hGc_ker 1).1, (hGc_ker 1).2,
        (hGc_ker 2).1, (hGc_ker 2).2, WeylMap.angularDet]
      ring
    -- For small `ρ > 0`, `det (Gc ρ) = det (S.killingGram (γ ρ)) < 0`!
    have hdet_neg_pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (Gc ρ).det < 0 := by
      have hang_cont : ContinuousAt (fun ρ => WeylMap.angularDet (Gc ρ)) 0 := by
        unfold WeylMap.angularDet
        exact (((hGc_sm 1 1).continuous.continuousAt).mul ((hGc_sm 2 2).continuous.continuousAt)).sub
          (((hGc_sm 1 2).continuous.continuousAt).mul ((hGc_sm 2 1).continuous.continuousAt))
      filter_upwards [nhdsWithin_le_nhds (hang_cont.eventually (Ioi_mem_nhds hang0)), self_mem_nhdsWithin]
        with ρ hρ_ang (hρ_pos : 0 < ρ)
      have hreg : γ ρ ∈ regularExterior S := by
        refine ⟨S.sliceCollar_pos_mem_exterior ρ q_mid hρ_pos, fun c hc => ?_⟩
        by_contra hc_ne
        have hG_ang : ∀ i j : Fin 2, Gc ρ i.succ j.succ = S.killingGram (γ ρ) i.succ j.succ := fun i j => by
          fin_cases i <;> fin_cases j <;>
            simp [Gc, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three]
        have hrow : ∀ i : Fin 2, Gc ρ i.succ 1 * c 0 + Gc ρ i.succ 2 * c 1 = 0 := fun i => by
          have h10 : Gc ρ i.succ 1 = S.killingGram (γ ρ) i.succ 1 := hG_ang i 0
          have h20 : Gc ρ i.succ 2 = S.killingGram (γ ρ) i.succ 2 := hG_ang i 1
          rw [h10, h20]
          have h1 : S.g.form (γ ρ) (killingVec S i.succ (γ ρ)) (c 0 • S.Φ₁ (γ ρ) + c 1 • S.Φ₂ (γ ρ)) = 0 := by
            rw [hc, map_zero]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
          have h0 : S.killingGram (γ ρ) i.succ 1 = S.g.form (γ ρ) (killingVec S i.succ (γ ρ)) (S.Φ₁ (γ ρ)) := rfl
          have h2 : S.killingGram (γ ρ) i.succ 2 = S.g.form (γ ρ) (killingVec S i.succ (γ ρ)) (S.Φ₂ (γ ρ)) := rfl
          rw [h0, h2]; linarith
        have h0 : Gc ρ 1 1 * c 0 + Gc ρ 1 2 * c 1 = 0 := hrow 0
        have h1 : Gc ρ 2 1 * c 0 + Gc ρ 2 2 * c 1 = 0 := hrow 1
        have hdet_c0 : WeylMap.angularDet (Gc ρ) * c 0 = 0 := by
          unfold WeylMap.angularDet; linear_combination Gc ρ 2 2 * h0 - Gc ρ 1 2 * h1
        have hdet_c1 : WeylMap.angularDet (Gc ρ) * c 1 = 0 := by
          unfold WeylMap.angularDet; linear_combination Gc ρ 1 1 * h1 - Gc ρ 2 1 * h0
        apply hc_ne; ext k; fin_cases k
        · exact (mul_eq_zero.mp hdet_c0).resolve_left hρ_ang.ne'
        · exact (mul_eq_zero.mp hdet_c1).resolve_left hρ_ang.ne'
      have hdet_eq : (Gc ρ).det = (S.killingGram (γ ρ)).det := by
        simp [Gc, C, Matrix.det_mul, Matrix.det_transpose, WeylMap.corotatingChange_det]
      rw [hdet_eq]
      exact killingGram_det_neg_of_regular S hreg
    have hdet0 : (Gc 0).det = 0 := by
      rw [Matrix.det_fin_three, (hGc_ker 0).1, (hGc_ker 1).2, (hGc_ker 2).2]; ring
    have hslope_le : (-2 * S.κ * μ q_mid) * WeylMap.angularDet (Gc 0) ≤ 0 := by
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      have htend := (hasDerivAt_iff_tendsto_slope.mp hdet_deriv).mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
      refine le_of_tendsto htend ?_
      filter_upwards [hdet_neg_pos, self_mem_nhdsWithin] with ρ hneg (hρ_pos : 0 < ρ)
      rw [slope_def_field, hdet0, sub_zero, sub_zero]
      exact (div_neg_of_neg_of_pos hneg hρ_pos).le
    have hμ_ge : 0 ≤ μ q_mid := by
      have h1 : -2 * S.κ * μ q_mid ≤ 0 := nonpos_of_mul_nonpos_left hslope_le hang0
      nlinarith
    exact lt_of_le_of_ne hμ_ge (hμ_ne q_mid).symm
  -- Step C: since `S.H` is connected, `μ` is continuous and nowhere zero, and `μ q_mid > 0`, `μ > 0` everywhere!
  intro q
  by_contra hle
  push Not at hle
  have hlt : μ q < 0 := lt_of_le_of_ne hle (hμ_ne q)
  have h0_mem : (0 : ℝ) ∈ μ '' Set.univ :=
    isPreconnected_univ.image μ hμ_cont.continuousOn |>.Icc_subset
      ⟨q, trivial, rfl⟩ ⟨q_mid, trivial, rfl⟩ ⟨hlt.le, hμ_mid_pos.le⟩
  obtain ⟨q', _, hq'0⟩ := h0_mem
  exact hμ_ne q' hq'0

/-- Product rule for composing a smooth 1-parameter family of maps `F : ℝ → S.M → S.M`
with `F 0 q = q` along a smooth curve `γ : ℝ → S.M` with `γ 0 = p`:
`(t ↦ F t (γ t))'(0) = (t ↦ F t p)'(0) + γ'(0)`.
Computed purely via Euclidean `fderiv` in `chartAt Coord5 p` (zero product-manifold `mfderiv`). -/
lemma mfderiv_flow_comp_curve {S : SmoothVacuumBlackHoleExterior}
    (F : ℝ → S.M → S.M) (p : S.M) (γ : ℝ → S.M)
    (hF_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun y : ℝ × S.M => F y.1 y.2) (0, p))
    (hF_zero : ∀ q, F 0 q = q)
    (hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ 0)
    (hγ_0 : γ 0 = p) :
    ∀ i : Fin 5,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t (γ t)) 0 (1 : ℝ) i =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t p) 0 (1 : ℝ) i +
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) i := by
  let v0 : TangentSpace 𝓘(ℝ, Coord5) p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t (γ t)) 0 (1 : ℝ)
  let v1 : TangentSpace 𝓘(ℝ, Coord5) p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => F t p) 0 (1 : ℝ)
  let v2 : TangentSpace 𝓘(ℝ, Coord5) p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)
  suffices hvec : v0 = v1 + v2 by
    intro i; exact congrFun hvec i
  let c := chartAt Coord5 p
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ c.source := mem_chart_source Coord5 p
  have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas hc_atlas hp_src
  let g : ℝ × Coord5 → Coord5 := fun y => c (F y.1 (c.symm y.2))
  have hg_sm : ContDiffAt ℝ ∞ g (0, c p) := by
    have hcsymm : ContMDiffAt 𝓘(ℝ, ℝ × Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∞
        (fun y : ℝ × Coord5 => (y.1, c.symm y.2)) (0, c p) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp_src)).comp
          (0, c p) contDiff_snd.contMDiff.contMDiffAt)
    have hF_c : ContMDiffAt 𝓘(ℝ, ℝ × Coord5) 𝓘(ℝ, Coord5) ∞
        (fun y : ℝ × Coord5 => F y.1 (c.symm y.2)) (0, c p) :=
      (by simpa [c.left_inv hp_src] using hF_sm :
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
          (fun y : ℝ × S.M => F y.1 y.2) (0, c.symm (c p))).comp (0, c p) hcsymm
    have hg_m : ContMDiffAt 𝓘(ℝ, ℝ × Coord5) 𝓘(ℝ, Coord5) ∞ g (0, c p) :=
      (by simpa [c.left_inv hp_src, hF_zero] using hc_at :
        ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (F 0 (c.symm (c p)))).comp (0, c p) hF_c
    exact hg_m.contDiffAt
  have hg_diff : HasFDerivAt g (fderiv ℝ g (0, c p)) (0, c p) :=
    (hg_sm.differentiableAt (by simp)).hasFDerivAt
  have hpush : ∀ (α : ℝ → S.M),
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ α 0 → α 0 = p →
      HasDerivAt (fun t => c (α t))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ))) 0 := fun α hα hα0 => by
    have hc_α0 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (α 0) := by rw [hα0]; exact hc_at
    have hcα : ContDiffAt ℝ ∞ (fun t => c (α t)) 0 := (hc_α0.comp (0 : ℝ) hα).contDiffAt
    have hd : HasDerivAt (fun t => c (α t)) (fderiv ℝ (fun t => c (α t)) 0 (1 : ℝ)) 0 :=
      (hcα.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    have hm := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) (hc_α0.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp))) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => c (α t)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (α 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ)) at hm
    rw [mfderiv_eq_fderiv] at hm
    have htr : ∀ (q : S.M) (_ : q = p) (v : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c q v = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v := by
      rintro _ rfl _; rfl
    change fderiv ℝ (fun t => c (α t)) 0 (1 : ℝ) = _ at hm
    rw [htr (α 0) hα0] at hm
    rwa [hm] at hd
  have hγ_d := hpush γ hγ_sm hγ_0
  have hFp_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t => F t p) 0 :=
    hF_sm.comp (0 : ℝ) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hFp_d := hpush (fun t => F t p) hFp_sm (hF_zero p)
  have hF_γ0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun y : ℝ × S.M => F y.1 y.2) (0, γ 0) := by rw [hγ_0]; exact hF_sm
  have hFγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun t => F t (γ t)) 0 :=
    hF_γ0.comp (0 : ℝ) (contMDiffAt_id.prodMk hγ_sm)
  have hFγ_d := hpush (fun t => F t (γ t)) hFγ_sm (by rw [hγ_0, hF_zero])
  have h10 : fderiv ℝ g (0, c p) ((1 : ℝ), (0 : Coord5)) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v1 := by
    have h1 : HasDerivAt (g ∘ fun t : ℝ => (t, c p)) (fderiv ℝ g (0, c p) ((1 : ℝ), (0 : Coord5))) 0 := by
      simpa using (hg_diff.comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (c p)).hasFDerivAt)).hasDerivAt
    have hfun : (g ∘ fun t : ℝ => (t, c p)) = fun t => c (F t p) := by
      funext t; simp [g, c.left_inv hp_src]
    rw [hfun] at h1
    exact h1.unique hFp_d
  have h0w : ∀ w : Coord5, fderiv ℝ g (0, c p) ((0 : ℝ), w) = w := fun w => by
    have hw_line : HasDerivAt (fun t : ℝ => c p + t • w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (c p)).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
      exact h.congr_deriv (by simp)
    have hg0 : HasFDerivAt g (fderiv ℝ g (0, c p)) ((0 : ℝ), c p + (0 : ℝ) • w) := by
      simpa using hg_diff
    have h1 : HasDerivAt (g ∘ fun t : ℝ => ((0 : ℝ), c p + t • w)) (fderiv ℝ g (0, c p) ((0 : ℝ), w)) 0 := by
      simpa using (hg0.comp (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.prodMk hw_line.hasFDerivAt)).hasDerivAt
    have hev : (fun t : ℝ => c p + t • w) =ᶠ[𝓝 (0 : ℝ)] (g ∘ fun t : ℝ => ((0 : ℝ), c p + t • w)) := by
      have hcont : ContinuousAt (fun t : ℝ => c p + t • w) 0 := by fun_prop
      filter_upwards [hcont.preimage_mem_nhds
        (by simpa using c.open_target.mem_nhds (c.map_source hp_src))] with t ht
      simp [g, hF_zero, c.right_inv ht]
    exact (h1.congr_of_eventuallyEq hev).unique hw_line
  have hev_Fγ : (fun t => c (F t (γ t))) =ᶠ[𝓝 (0 : ℝ)] (g ∘ fun t => (t, c (γ t))) := by
    filter_upwards [hγ_sm.continuousAt.preimage_mem_nhds
      (by rw [hγ_0]; exact c.open_source.mem_nhds hp_src)] with t ht
    simp [g, c.left_inv ht]
  have hg_γ0 : HasFDerivAt g (fderiv ℝ g (0, c p)) (0, c (γ 0)) := by rw [hγ_0]; exact hg_diff
  have hcomp : HasDerivAt (g ∘ fun t => (t, c (γ t)))
      (fderiv ℝ g (0, c p) ((1 : ℝ), mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v2)) 0 := by
    simpa using (hg_γ0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.prodMk hγ_d.hasFDerivAt)).hasDerivAt
  have heq_c : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v0 =
      fderiv ℝ g (0, c p) ((1 : ℝ), mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v2) :=
    hFγ_d.unique (hcomp.congr_of_eventuallyEq hev_Fγ)
  apply (AtlasChart.deriv_invertible c hc_atlas hp_src).injective
  rw [map_add, heq_c]
  let wγ : Coord5 := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p v2
  have hsp : ((1 : ℝ), wγ) = ((1 : ℝ), (0 : Coord5)) + ((0 : ℝ), wγ) := by ext <;> simp
  change fderiv ℝ g (0, c p) ((1 : ℝ), wγ) = _
  rw [hsp, map_add, h10, h0w wγ]

/-- **Causal exclusion of negative collar radius `ρ < 0`** when `0 < S.κ`: around every `q : S.H`,
there exist `δ_q > 0` and an open neighborhood `W_q ⊆ S.H` of `q` such that
`S.sliceCollar.map (ρ, q') ∉ S.exterior` for all `ρ ∈ (-δ_q, 0)` and `q' ∈ W_q`. -/
theorem sliceCollar_neg_not_mem_exterior {S : SmoothVacuumBlackHoleExterior}
    (c1 : OrbitManifoldData S) (hκ : 0 < S.κ) (q₀ : S.H) :
    ∃ (δ_q : ℝ) (W_q : Set S.H), 0 < δ_q ∧ IsOpen W_q ∧ q₀ ∈ W_q ∧
      ∀ ρ ∈ Ioo (-δ_q) 0, ∀ q' ∈ W_q, S.sliceCollar.map (ρ, q') ∉ S.exterior := by
  let p₀ : S.M := S.horizonEmb q₀
  have hμ0 : 0 < S.g.form p₀ (S.horizon.generator p₀)
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q₀) (1, 0)) :=
    sliceCollar_mu_pos c1 hκ q₀
  have hT0 : S.g.form p₀ (S.timeOrient.field p₀) (S.horizon.generator p₀) < 0 := by
    have h := S.horizon_generator_future (0, q₀)
    have hhor : S.horizon.map (0, q₀) = p₀ := by rw [S.horizon_map_eq, S.station_zero]
    rwa [hhor] at h
  let vρ0 : TangentSpace 𝓘(ℝ, Coord5) p₀ :=
    mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q₀) (1, 0)
  let b1 : ℝ := (S.g.form p₀ vρ0 vρ0 + 1) / (2 * S.g.form p₀ (S.horizon.generator p₀) vρ0)
  let b2 : ℝ := (S.g.form p₀ (S.timeOrient.field p₀) vρ0 - 1) /
    S.g.form p₀ (S.timeOrient.field p₀) (S.horizon.generator p₀)
  let b : ℝ := max 1 (max b1 b2) + 1
  have hb_pos : 0 < b := by linarith [le_max_left (1 : ℝ) (max b1 b2)]
  have hb1 : -2 * b * S.g.form p₀ (S.horizon.generator p₀) vρ0 + S.g.form p₀ vρ0 vρ0 < 0 := by
    have hle : b1 < b := by
      have h1 := le_trans (le_max_left b1 b2) (le_max_right (1 : ℝ) (max b1 b2))
      linarith
    have hmul := (div_lt_iff₀ (by linarith)).mp hle
    linarith
  have hb2 : b * S.g.form p₀ (S.timeOrient.field p₀) (S.horizon.generator p₀) -
      S.g.form p₀ (S.timeOrient.field p₀) vρ0 < 0 := by
    have hle : b2 < b := by
      have h1 := le_trans (le_max_right b1 b2) (le_max_right (1 : ℝ) (max b1 b2))
      linarith
    have hmul := (div_lt_iff_of_neg hT0).mp hle
    linarith
  -- Define the smooth family `Γ(τ, q') = stationFlow (b τ) (axialFlow (Ω₁ b τ) (Ω₂ b τ) (sliceCollar.map (-τ, q')))`
  let Γ : ℝ × S.H → S.M := fun y =>
    S.stationFlow (b * y.1) (S.axialFlow (S.Ω₁ * (b * y.1)) (S.Ω₂ * (b * y.1))
      (S.sliceCollar.map (hcMk (-y.1) y.2)))
  have hΓ_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Coord5) ∞ Γ := by
    have hneg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) ∞
        (fun y : ℝ × S.H => hcMk (-y.1) y.2) := by
      rw [modelWithCornersSelf_prod]
      exact (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hcol := S.sliceCollar.embedded.contMDiff.comp hneg
    have hbt : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × S.H => b * y.1) :=
      (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst
    have hax1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × S.H => S.Ω₁ * (b * y.1)) :=
      (contDiff_const.mul contDiff_id).contMDiff.comp hbt
    have hax2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × S.H => S.Ω₂ * (b * y.1)) :=
      (contDiff_const.mul contDiff_id).contMDiff.comp hbt
    exact S.station_smooth.comp (hbt.prodMk (S.axial_smooth.comp ((hax1.prodMk hax2).prodMk hcol)))
  have hΓ0 : Γ (0, q₀) = p₀ := by simp [Γ, sliceCollar_hcMk_zero, S.station_zero, S.axial_zero, p₀]
  -- Evaluate `Γ'(0, q₀) = b • K_H(p₀) - vρ0` and prove joint continuity of both Lorentzian inner products at `(0, q₀)`
  let c := chartAt Coord5 p₀
  let uH := chartAt Vec3 q₀
  have hc_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coord5)) (n := ∞) p₀
  have huH_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Vec3)) (n := ∞) q₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  have hq₀_src : q₀ ∈ uH.source := mem_chart_source Vec3 q₀
  let G_loc : ℝ × Vec3 → Coord5 := fun y => c (Γ (y.1, uH.symm y.2))
  have hGloc_at : ContDiffAt ℝ ∞ G_loc (0, uH q₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞
        (fun y : ℝ × Vec3 => (y.1, uH.symm y.2)) (0, uH q₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas (uH.map_source hq₀_src)).comp
          (0, uH q₀) contDiff_snd.contMDiff.contMDiffAt)
    have h2 := (hΓ_sm (0, uH.symm (uH q₀))).comp (0, uH q₀) h1
    have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (Γ (0, uH.symm (uH q₀))) := by
      rw [uH.left_inv hq₀_src, hΓ0]; exact contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src
    exact (hc_at.comp (0, uH q₀) h2).contDiffAt
  have hvel0 : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, q₀)) 0 =
      b • S.horizon.generator p₀ - vρ0 := by
    let g1 : ℝ → S.M := fun τ => S.sliceCollar.map (hcMk (-τ) q₀)
    have hg1_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ g1 :=
      S.sliceCollar.embedded.contMDiff.comp (contMDiff_hcMk contDiff_neg.contMDiff contMDiff_const)
    have hg1_0 : g1 0 = p₀ := by simp [g1, sliceCollar_hcMk_zero, p₀]
    have hg1_d : ∀ i : Fin 5, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g1 0 (1 : ℝ) i = (-vρ0) i := by
      have hp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun τ : ℝ => hcMk (-τ) q₀) 0 :=
        contMDiffAt_hcMk contDiff_neg.contMDiff.contMDiffAt contMDiffAt_const
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((S.sliceCollar.embedded.contMDiff (hcMk (-0) q₀)).mdifferentiableAt (by simp))
          (hp.mdifferentiableAt (by simp))) (1 : ℝ)
      have hpd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun τ : ℝ => hcMk (-τ) q₀) 0 (1 : ℝ) = ((-1 : ℝ), (0 : Vec3)) := by
        have hneg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => -τ) 0 (1 : ℝ) = (-1 : ℝ) := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun τ : ℝ => -τ) 0 (1 : ℝ) = -1
          rw [(hasDerivAt_neg (0 : ℝ)).hasFDerivAt.fderiv]; simp
        exact (mfderiv_hcMk differentiableAt_id.neg.mdifferentiableAt mdifferentiableAt_const (1 : ℝ)).trans
          (Prod.ext hneg (by rw [mfderiv_const]; rfl))
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ fun τ => hcMk (-τ) q₀) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk (-0) q₀)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun τ => hcMk (-τ) q₀) 0 (1 : ℝ)) at hcomp
      rw [hpd] at hcomp
      have htr_m : ∀ (r : ℝ) (_ : r = 0),
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk r q₀) ((-1 : ℝ), (0 : Vec3)) : Coord5) =
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀) ((-1 : ℝ), (0 : Vec3)) : Coord5) := by
        rintro _ rfl; rfl
      have hcomp' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g1 0 (1 : ℝ) : Coord5) =
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀) ((-1 : ℝ), (0 : Vec3)) : Coord5) :=
        hcomp.trans (htr_m (-0) neg_zero)
      have hneg_pair : (((-1 : ℝ), (0 : Vec3)) : ℝ × Vec3) = -((1 : ℝ), (0 : Vec3)) := by ext <;> simp
      have hvec : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g1 0 (1 : ℝ) : Coord5) = (-vρ0 : Coord5) :=
        hcomp'.trans (by rw [hneg_pair, map_neg]; rfl)
      intro i; exact congrFun hvec i
    let g2 : ℝ → S.M := fun τ => S.axialFlow (S.Ω₁ * (b * τ)) (S.Ω₂ * (b * τ)) (g1 τ)
    have hg2_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ g2 :=
      S.axial_smooth.comp
        ((((contDiff_const.mul (contDiff_const.mul contDiff_id)).contMDiff).prodMk
          ((contDiff_const.mul (contDiff_const.mul contDiff_id)).contMDiff)).prodMk hg1_sm)
    have hg2_0 : g2 0 = p₀ := by simp [g2, hg1_0, S.axial_zero]
    have hg2_d : ∀ i : Fin 5, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g2 0 (1 : ℝ) i =
        (S.Ω₁ * b) * S.Φ₁ p₀ i + (S.Ω₂ * b) * S.Φ₂ p₀ i - vρ0 i := by
      let F_ax : ℝ → S.M → S.M := fun τ q => S.axialFlow (S.Ω₁ * (b * τ)) (S.Ω₂ * (b * τ)) q
      have hFax_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
          (fun y : ℝ × S.M => F_ax y.1 y.2) (0, p₀) := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × S.M => S.Ω₁ * (b * y.1)) :=
          (contDiff_const.mul (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
        have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × S.M => S.Ω₂ * (b * y.1)) :=
          (contDiff_const.mul (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
        exact (S.axial_smooth.comp ((h1.prodMk h2).prodMk contMDiff_snd)) (0, p₀)
      have hFax_0 : ∀ q, F_ax 0 q = q := fun q => by simp [F_ax, S.axial_zero]
      have hres := mfderiv_flow_comp_curve F_ax p₀ g1 hFax_sm hFax_0 (hg1_sm 0) hg1_0
      have hFax_p : (fun τ => F_ax τ p₀) =ᶠ[𝓝 (0 : ℝ)]
          (fun τ => S.axialFlow ((S.Ω₁ * b) * τ) ((S.Ω₂ * b) * τ) p₀) :=
        Filter.Eventually.of_forall fun τ => by simp [F_ax, mul_assoc]
      have hFax_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ => F_ax τ p₀) 0 (1 : ℝ) =
          (S.Ω₁ * b) • S.Φ₁ p₀ + (S.Ω₂ * b) • S.Φ₂ p₀ :=
        (DFunLike.congr_fun hFax_p.mfderiv_eq (1 : ℝ)).trans
          (mfderiv_axialFlow_lin S (S.Ω₁ * b) (S.Ω₂ * b) p₀)
      intro i
      have hi := hres i
      rw [congrFun hFax_d i, hg1_d i] at hi
      exact hi.trans (by
        change ((S.Ω₁ * b) * (S.Φ₁ p₀ : Coord5) i + (S.Ω₂ * b) * (S.Φ₂ p₀ : Coord5) i) + -((vρ0 : Coord5) i) =
          (S.Ω₁ * b) * (S.Φ₁ p₀ : Coord5) i + (S.Ω₂ * b) * (S.Φ₂ p₀ : Coord5) i - (vρ0 : Coord5) i
        ring)
    -- Now differentiate `τ ↦ S.stationFlow (b * τ) (g2 τ)` at `0`
    let F_st : ℝ → S.M → S.M := fun τ q => S.stationFlow (b * τ) q
    have hFst_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
        (fun y : ℝ × S.M => F_st y.1 y.2) (0, p₀) :=
      (S.station_smooth.comp
        (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (0, p₀)
    have hFst_0 : ∀ q, F_st 0 q = q := fun q => by simp [F_st, S.station_zero]
    have hres := mfderiv_flow_comp_curve F_st p₀ g2 hFst_sm hFst_0 (hg2_sm 0) hg2_0
    have hst_p : ∀ i : Fin 5, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ => F_st τ p₀) 0 (1 : ℝ) i = b * (S.T p₀ : Coord5) i := by
      have hcomp := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
        ((S.station_smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := p₀))) (b * 0)).mdifferentiableAt (by simp))
        (((differentiableAt_const b).mul differentiableAt_id).mdifferentiableAt)) (1 : ℝ)
      let one : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have hb_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => b * τ) (0 : ℝ) one = b • one := by
        rw [mfderiv_eq_fderiv]
        have h : HasDerivAt (fun τ : ℝ => b * τ) b 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul b
        change fderiv ℝ (fun τ : ℝ => b * τ) 0 (1 : ℝ) = b * (1 : ℝ)
        rw [h.hasFDerivAt.fderiv]; simp
      have hcomp1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ => F_st τ p₀) (0 : ℝ) one =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p₀) (0 : ℝ) (b • one) := by
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ => F_st τ p₀) (0 : ℝ) one =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p₀) (b * 0)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ => b * τ) (0 : ℝ) one) := hcomp
        rw [mul_zero] at h1
        exact h1.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p₀) (0 : ℝ)) hb_d)
      rw [map_smul] at hcomp1
      have hT : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p₀) (0 : ℝ) one = S.T p₀ :=
        (S.T_gen p₀).symm
      rw [hT] at hcomp1
      intro i; exact congrFun hcomp1 i
    funext i
    have hi := hres i
    rw [hst_p i, hg2_d i] at hi
    exact hi.trans (by
      rw [S.horizon_generator_eq p₀]
      change b * (S.T p₀ : Coord5) i +
          ((S.Ω₁ * b) * (S.Φ₁ p₀ : Coord5) i + (S.Ω₂ * b) * (S.Φ₂ p₀ : Coord5) i - (vρ0 : Coord5) i) =
        b * ((S.T p₀ : Coord5) i + S.Ω₁ * (S.Φ₁ p₀ : Coord5) i + S.Ω₂ * (S.Φ₂ p₀ : Coord5) i) - (vρ0 : Coord5) i
      ring)
  -- Check negativity of both Lorentzian inner products at `(0, q₀)`
  have hnorm0 : S.g.form (Γ (0, q₀)) (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, q₀)) 0)
      (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, q₀)) 0) < 0 := by
    have htr : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5), S.g.form p₁ w w = S.g.form p₀ w w := by
      rintro _ rfl _; rfl
    rw [htr _ hΓ0, hvel0]
    have hnull : S.g.form p₀ (S.horizon.generator p₀) (S.horizon.generator p₀) = 0 := by
      have h := S.horizon.generator_null (0, q₀)
      have hhor : S.horizon.map (0, q₀) = p₀ := by rw [S.horizon_map_eq, S.station_zero]
      rwa [hhor] at h
    have hlin : ∀ w, S.g.form p₀ (b • S.horizon.generator p₀ - vρ0) w =
        b * S.g.form p₀ (S.horizon.generator p₀) w - S.g.form p₀ vρ0 w := fun w => by
      rw [S.g.symmetric, map_sub, map_smul, smul_eq_mul,
        S.g.symmetric p₀ w (S.horizon.generator p₀), S.g.symmetric p₀ w vρ0]
    rw [hlin, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hnull,
      S.g.symmetric p₀ vρ0 (S.horizon.generator p₀)]
    linarith
  have hfut0 : S.g.form (Γ (0, q₀)) (S.timeOrient.field (Γ (0, q₀)))
      (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, q₀)) 0) < 0 := by
    have htr : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
        S.g.form p₁ (S.timeOrient.field p₁) w = S.g.form p₀ (S.timeOrient.field p₀) w := by
      rintro _ rfl _; rfl
    rw [htr _ hΓ0, hvel0, map_sub, map_smul, smul_eq_mul]
    exact hb2
  -- Joint continuity of `(τ, q') ↦ (g(Γ'(τ,q'), Γ'(τ,q')), g(T_orient, Γ'(τ,q')))` at `(0, q₀)`
  have hΓ_cont : ContinuousAt Γ (0, q₀) := hΓ_sm.continuous.continuousAt
  have hcΓ_cont : ContinuousAt (fun y : ℝ × S.H => c (Γ y)) (0, q₀) :=
    (c.continuousOn.continuousAt (by rw [hΓ0]; exact c.open_source.mem_nhds hp₀_src)).comp hΓ_cont
  have hmet_cont : ContinuousAt (fun y : ℝ × S.H =>
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (Γ y))) (0, q₀) := by
    have hm_at : ContinuousAt (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c) (c (Γ (0, q₀))) :=
      (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_atlas).continuousOn.continuousAt
        (by rw [hΓ0]; exact c.open_target.mem_nhds (c.map_source hp₀_src))
    exact ContinuousAt.comp (f := fun y : ℝ × S.H => c (Γ y)) hm_at hcΓ_cont
  have hZ_cont : ContinuousAt (fun y : ℝ × S.H =>
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (Γ y) (S.timeOrient.field (Γ y))) (0, q₀) := by
    have htot : ContinuousAt (fun y : ℝ × S.H =>
        Bundle.TotalSpace.mk' Coord5 (Γ y) (S.timeOrient.field (Γ y))) (0, q₀) :=
      S.timeOrient.continuous.continuousAt.comp hΓ_cont
    have ht : ContinuousAt (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c)
        (Bundle.TotalSpace.mk' Coord5 (Γ (0, q₀)) (S.timeOrient.field (Γ (0, q₀)))) :=
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rw [hΓ0]; exact hp₀_src)).contMDiffAt_tangentMap
        (m := ∞) (by simp)).continuousAt
    have ho : ContinuousAt
        (fun x : TangentBundle 𝓘(ℝ, Coord5) Coord5 => x.2)
        (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c
          (Bundle.TotalSpace.mk' Coord5 (Γ (0, q₀)) (S.timeOrient.field (Γ (0, q₀))))) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 𝓘(ℝ, Coord5)).continuous.continuousAt
    exact ContinuousAt.comp
      (f := fun y : ℝ × S.H =>
        tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c
          (Bundle.TotalSpace.mk' Coord5 (Γ y) (S.timeOrient.field (Γ y))))
      ho
      (ContinuousAt.comp (f := fun y : ℝ × S.H =>
        Bundle.TotalSpace.mk' Coord5 (Γ y) (S.timeOrient.field (Γ y))) ht htot)
  have huH_pair : ContinuousAt (fun y : ℝ × S.H => (y.1, uH y.2)) (0, q₀) :=
    continuousAt_fst.prodMk ((uH.continuousOn_toFun.continuousAt (uH.open_source.mem_nhds hq₀_src)).comp continuousAt_snd)
  have hV_cont : ContinuousAt (fun y : ℝ × S.H => fderiv ℝ G_loc (y.1, uH y.2) ((1 : ℝ), (0 : Vec3))) (0, q₀) := by
    have hfd : ContinuousAt (fderiv ℝ G_loc) (0, uH q₀) :=
      (hGloc_at.fderiv_right (m := ∞) (by simp)).continuousAt
    exact (ContinuousAt.comp (f := fun y : ℝ × S.H => (y.1, uH y.2)) hfd huH_pair).clm_apply continuousAt_const
  have hpair_cont : ContinuousAt (fun y : ℝ × S.H =>
      (S.g.form (Γ y) (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1)
        (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1),
       S.g.form (Γ y) (S.timeOrient.field (Γ y))
        (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1))) (0, q₀) := by
    refine (((hmet_cont.clm_apply hV_cont).clm_apply hV_cont).prodMk
      ((hmet_cont.clm_apply hZ_cont).clm_apply hV_cont)).congr ?_
    filter_upwards [(uH.open_source.preimage continuous_snd).mem_nhds hq₀_src,
      hΓ_cont.preimage_mem_nhds (by rw [hΓ0]; exact c.open_source.mem_nhds hp₀_src)] with y hyu hyc
    have hVy : fderiv ℝ G_loc (y.1, uH y.2) ((1 : ℝ), (0 : Vec3)) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (Γ y)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1) := by
      have hGloc_y : ContDiffAt ℝ ∞ G_loc (y.1, uH y.2) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) ∞
            (fun z : ℝ × Vec3 => (z.1, uH.symm z.2)) (y.1, uH y.2) :=
          contDiff_fst.contMDiff.contMDiffAt.prodMk
            ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas (uH.map_source hyu)).comp
              (y.1, uH y.2) contDiff_snd.contMDiff.contMDiffAt)
        have h2 := (hΓ_sm (y.1, uH.symm (uH y.2))).comp (y.1, uH y.2) h1
        have hc_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ c (Γ (y.1, uH.symm (uH y.2))) := by
          rw [uH.left_inv hyu]; exact contMDiffAt_of_mem_maximalAtlas hc_atlas hyc
        exact (hc_at.comp (y.1, uH y.2) h2).contDiffAt
      have h1 := (hGloc_y.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y.1
        (hasDerivAt_pair (hasDerivAt_id' y.1) (hasDerivAt_const y.1 (uH y.2)))
      dsimp only [Function.comp_def] at h1
      have hcurve : (fun τ : ℝ => G_loc (τ, uH y.2)) = fun τ => c (Γ (τ, y.2)) := by
        funext τ; simp [G_loc, uH.left_inv hyu]
      rw [hcurve] at h1
      have hγ_y : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun τ => Γ (τ, y.2)) :=
        hΓ_sm.comp (contMDiff_id.prodMk contMDiff_const)
      have hm := DFunLike.congr_fun
        (mfderiv_comp y.1
          ((contMDiffAt_of_mem_maximalAtlas hc_atlas hyc).mdifferentiableAt (by simp))
          ((hγ_y y.1).mdifferentiableAt (by simp))) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at hm
      change fderiv ℝ (fun τ => c (Γ (τ, y.2))) y.1 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (Γ y)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1) at hm
      exact h1.unique ((h1.differentiableAt.hasFDerivAt.hasDerivAt).congr_deriv hm)
    rw [hVy, metricInChart_eval S hc_atlas hyc, metricInChart_eval S hc_atlas hyc]
  have hev : ∀ᶠ y : ℝ × S.H in 𝓝 (0, q₀),
      S.g.form (Γ y) (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1)
        (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1) < 0 ∧
      S.g.form (Γ y) (S.timeOrient.field (Γ y))
        (curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => Γ (τ, y.2)) y.1) < 0 :=
    hpair_cont.eventually ((isOpen_Iio.prod isOpen_Iio).mem_nhds ⟨hnorm0, hfut0⟩)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  obtain ⟨δ_q, hδ_q, hball⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨W_q, hW_sub, hW_open, hq₀_W⟩ := mem_nhds_iff.mp hQ
  refine ⟨δ_q, W_q, hδ_q, hW_open, hq₀_W, fun ρ hρ q' hq' hmem_ext => ?_⟩
  let hpiece : SmoothCurvePiece 𝓘(ℝ, Coord5) (S.horizonEmb q') (Γ (-ρ, q')) :=
    { start := 0
      finish := -ρ
      ordered := neg_pos.mpr hρ.2
      curve := fun τ => Γ (τ, q')
      start_eq := by simp [Γ, sliceCollar_hcMk_zero, S.station_zero, S.axial_zero]
      finish_eq := rfl
      smooth := fun τ _ => (hΓ_sm.comp (contMDiff_id.prodMk contMDiff_const)) τ }
  have hfut : hpiece.IsFutureTimelike S.timeOrient := by
    refine ⟨(hΓ_sm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffOn, fun τ hτ => ?_⟩
    have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ_q := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      linarith [hτ.2, hρ.1]
    exact hPQ (hball hτ_ball) (hW_sub hq')
  have hchron : S.timeOrient.Chronological (S.horizonEmb q') (Γ (-ρ, q')) :=
    TimeOrientation.TimelikePiece.chronological ⟨hpiece, hfut⟩
  -- `Γ (-ρ, q') ∈ S.exterior ⊆ I⁻(ℳ_ext)`, so `S.horizonEmb q' ∈ I⁻(ℳ_ext)`
  have hΓ_ext : Γ (-ρ, q') ∈ S.exterior := by
    dsimp only [Γ]; rw [neg_neg]
    exact stationFlow_mem_exterior S _ (axialFlow_mem_exterior S _ _ hmem_ext)
  have hpast : S.horizonEmb q' ∈ S.timeOrient.chronologicalPast S.endRegion := by
    obtain ⟨z, hz_end, hz_ch⟩ := hΓ_ext.1
    exact ⟨z, hz_end, hchron.trans hz_ch⟩
  -- Also `S.horizonEmb q' = S.horizon.map (0, q') ∈ S.futureHorizon ⊆ I⁺(ℳ_ext)`
  have hfuture : S.horizonEmb q' ∈ S.timeOrient.chronologicalFuture S.endRegion := by
    have hmem_hor : S.horizonEmb q' ∈ S.futureHorizon := by
      change S.horizonEmb q' ∈ futureHorizonOf S.timeOrient S.endChart S.R_end
      rw [← S.horizon_range]
      exact ⟨(0, q'), by rw [S.horizon_map_eq, S.station_zero]⟩
    exact hmem_hor.2
  -- Hence `S.horizonEmb q' ∈ S.exterior`, contradicting `S.horizonEmb q' ∈ frontier S.exterior`!
  have hhor_ext : S.horizonEmb q' ∈ S.exterior := ⟨hpast, hfuture⟩
  have hhor_fr : S.horizonEmb q' ∈ frontier S.exterior := by
    have hmem : S.horizonEmb q' ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) := by
      rw [← S.horizonEmb_range]; exact ⟨q', rfl⟩
    exact hmem.2
  exact hhor_fr.2 (by rwa [(isOpen_exterior S).interior_eq])

/-- **Exterior collar neighborhood coverage** for nondegenerate horizons (`0 < S.κ`):
every `q : S.H` has an open neighborhood `U` in `S.M` such that every `p ∈ U ∩ S.exterior`
lies in the `ℝ_t × U(1)²` orbit of `S.sliceCollar.map (ρ, hm.γ s)` with `ρ ∈ (0, δ_ρ)` and
`|s - hm.s q| < δ_s`. -/
theorem nondeg_collar_nhds {S : SmoothVacuumBlackHoleExterior} (c1 : OrbitManifoldData S)
    (hκ : 0 < S.κ) (q₀ : S.H) {δ_ρ δ_s : ℝ} (hδ_ρ : 0 < δ_ρ) (hδ_s : 0 < δ_s) :
    ∃ U : Set S.M, IsOpen U ∧ S.horizonEmb q₀ ∈ U ∧
      ∀ p ∈ U ∩ S.exterior,
        ∃ ρ ∈ Ioo 0 δ_ρ, ∃ s ∈ Icc 0 c1.horizonMeridian.L_H,
          |s - c1.horizonMeridian.s q₀| < δ_s ∧
          ∃ t θ₁ θ₂ : ℝ, S.stationFlow t (S.axialFlow θ₁ θ₂
            (S.sliceCollar.map (ρ, c1.horizonMeridian.γ s))) = p := by
  let hm := c1.horizonMeridian
  obtain ⟨δ_q, W_q, hδ_q, hW_open, hq₀_W, hneg_excl⟩ := sliceCollar_neg_not_mem_exterior c1 hκ q₀
  let W_s : Set S.H := W_q ∩ hm.s ⁻¹' Ioo (hm.s q₀ - δ_s) (hm.s q₀ + δ_s)
  have hWs_open : IsOpen W_s := hW_open.inter (isOpen_Ioo.preimage hm.s_cont)
  have hq₀_Ws : q₀ ∈ W_s := ⟨hq₀_W, ⟨by linarith, by linarith⟩⟩
  let p₀ : S.M := S.horizonEmb q₀
  let c := chartAt Coord5 p₀
  let uH := chartAt Vec3 q₀
  have hc_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coord5)) (n := ∞) p₀
  have huH_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Vec3)) (n := ∞) q₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  have hq₀_src : q₀ ∈ uH.source := mem_chart_source Vec3 q₀
  -- Local 5D map `Ψ : Coord5 → S.M`, `x = ![t, ρ, v₀, v₁, v₂] ↦ stationFlow t (sliceCollar.map (ρ, uH.symm v))`
  let toVec3 : Coord5 → Vec3 := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 2, x 3, x 4]
  let fromVec3 : ℝ × ℝ × Vec3 → Coord5 := fun y => ![y.1, y.2.1, y.2.2 0, y.2.2 1, y.2.2 2]
  have htoVec3_sm : ContDiff ℝ ∞ toVec3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5)
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5)
      · exact contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5))
  let x₀ : Coord5 := fromVec3 (0, 0, uH q₀)
  have hx₀_v : toVec3 x₀ = uH q₀ := by
    ext i; fin_cases i <;> rfl
  let Ψ : Coord5 → S.M := fun x => S.stationFlow (x 0) (S.sliceCollar.map (hcMk (x 1) (uH.symm (toVec3 x))))
  have hΨ_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Ψ x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) ∞ (fun x => uH.symm (toVec3 x)) x₀ :=
      (contMDiffAt_symm_of_mem_maximalAtlas huH_atlas (by rw [hx₀_v]; exact uH.map_source hq₀_src)).comp
        x₀ htoVec3_sm.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × Vec3) ∞
        (fun x => hcMk (x 1) (uH.symm (toVec3 x))) x₀ :=
      contMDiffAt_hcMk ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).contMDiff.contMDiffAt) h1
    have h3 := (S.sliceCollar.embedded.contMDiff _).comp x₀ h2
    exact (S.station_smooth _).comp x₀
      (((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffAt).prodMk h3)
  have hΨ_x0 : Ψ x₀ = p₀ := by
    simp only [Ψ, x₀, fromVec3, hcMk, Matrix.cons_val_zero, Matrix.cons_val_one, S.station_zero]
    rw [show toVec3 (fromVec3 (0, 0, uH q₀)) = uH q₀ from hx₀_v, uH.left_inv hq₀_src, S.sliceCollar_zero]
  -- Show `mfderiv Ψ x₀` is injective (hence bijective on `Coord5`): `∂_0 Ψ = T`, `∂_{1..4} Ψ` spans `range (mfderiv sliceCollar.map)`
  have hΨ_inj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀) := by
    have hΦ_eq : ∀ w : Coord5, ∀ i : Fin 5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ w i =
        w 0 * S.T p₀ i + mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀)
          (w 1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w)) i := by
      intro w
      let w0 : Coord5 := w 0 • Pi.single 0 1
      let wr : Coord5 := ![0, w 1, w 2, w 3, w 4]
      have hw_sp : w = w0 + wr := by ext i; fin_cases i <;> simp [w0, wr]
      have h0_push : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ (Pi.single 0 1) = S.T p₀ := by
        let α : ℝ → Coord5 := fun t => ![t, 0, (uH q₀) 0, (uH q₀) 1, (uH q₀) 2]
        have hα0 : α 0 = x₀ := by ext i; fin_cases i <;> rfl
        have hα_d : HasDerivAt α (Pi.single 0 1) 0 := hasDerivAt_coord5_nhs fun i => by
          fin_cases i
          · exact hasDerivAt_id' (0 : ℝ)
          · simpa [α] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
          · simpa [α] using hasDerivAt_const (0 : ℝ) ((uH q₀) 0)
          · simpa [α] using hasDerivAt_const (0 : ℝ) ((uH q₀) 1)
          · simpa [α] using hasDerivAt_const (0 : ℝ) ((uH q₀) 2)
        have hcomp := DFunLike.congr_fun
          (mfderiv_comp (0 : ℝ) (by rw [hα0]; exact hΨ_at.mdifferentiableAt (by simp))
            hα_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
        have hα_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ) = Pi.single 0 1 := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ α 0 (1 : ℝ) = Pi.single 0 1
          rw [hα_d.hasFDerivAt.fderiv]; simp
        have hfun : Ψ ∘ α = fun t => S.stationFlow t p₀ := by
          funext t; simp only [Function.comp_apply, Ψ, α, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hv : toVec3 ![t, 0, (uH q₀) 0, (uH q₀) 1, (uH q₀) 2] = uH q₀ := by ext i; fin_cases i <;> rfl
          rw [hv, uH.left_inv hq₀_src, sliceCollar_hcMk_zero]
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Ψ ∘ α) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (α 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ)) at hcomp
        rw [hα_mf] at hcomp
        have htr_Ψ : ∀ (z : Coord5) (_ : z = x₀) (v : Coord5),
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z v : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ v : Coord5) := by rintro _ rfl _; rfl
        have hcomp' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p₀) 0 (1 : ℝ) : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ (Pi.single 0 1) : Coord5) := by
          calc (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t => S.stationFlow t p₀) 0 (1 : ℝ) : Coord5)
              = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Ψ ∘ α) 0 (1 : ℝ) : Coord5) :=
                congrArg (fun (g : ℝ → S.M) => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g 0 (1 : ℝ) : Coord5)) hfun.symm
            _ = (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (α 0) (Pi.single 0 1) : Coord5) := hcomp
            _ = (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ (Pi.single 0 1) : Coord5) := htr_Ψ (α 0) hα0 (Pi.single 0 1)
        exact hcomp'.symm.trans (S.T_gen p₀).symm
      have hr_push : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ wr =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀)
            (w 1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w)) := by
        let β : ℝ → Coord5 := fun t => x₀ + t • wr
        have hβ0 : β 0 = x₀ := by simp [β]
        have hβ_d : HasDerivAt β wr 0 := by
          have h := (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const wr)
          exact h.congr_deriv (by simp)
        have hcomp := DFunLike.congr_fun
          (mfderiv_comp (0 : ℝ) (by rw [hβ0]; exact hΨ_at.mdifferentiableAt (by simp))
            hβ_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
        have hβ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) β 0 (1 : ℝ) = wr := by
          rw [mfderiv_eq_fderiv]; change fderiv ℝ β 0 (1 : ℝ) = wr
          rw [hβ_d.hasFDerivAt.fderiv]; simp
        have hfun : Ψ ∘ β = fun t => S.sliceCollar.map (hcMk (t * w 1) (uH.symm (uH q₀ + t • toVec3 w))) := by
          funext t
          have h0 : β t 0 = 0 := by simp [β, x₀, fromVec3, wr]
          have h1 : β t 1 = t * w 1 := by simp [β, x₀, fromVec3, wr]
          have hv : toVec3 (β t) = uH q₀ + t • toVec3 w := by
            ext i; fin_cases i <;> simp [toVec3, β, x₀, fromVec3, wr]
          simp [Function.comp_apply, Ψ, h0, h1, hv, S.station_zero]
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Ψ ∘ β) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ (β 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) β 0 (1 : ℝ)) at hcomp
        rw [hβ_mf] at hcomp
        have htr_Ψ : ∀ (z : Coord5) (_ : z = x₀) (v : Coord5),
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ z v : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ v : Coord5) := by rintro _ rfl _; rfl
        have hcomp' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
            (fun t => S.sliceCollar.map (hcMk (t * w 1) (uH.symm (uH q₀ + t • toVec3 w)))) 0 (1 : ℝ) : Coord5) =
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ wr : Coord5) := by
          rw [← hfun]
          exact hcomp.trans (htr_Ψ (β 0) hβ0 wr)
        rw [← hcomp']
        let γ_cyl : ℝ → HorizonCylinder S.H := fun t => hcMk (t * w 1) (uH.symm (uH q₀ + t • toVec3 w))
        have hγ_0 : γ_cyl 0 = hcMk 0 q₀ := by simp [γ_cyl, uH.left_inv hq₀_src]
        have hlin_v : HasDerivAt (fun t : ℝ => uH q₀ + t • toVec3 w) (toVec3 w) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) (uH q₀)).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (toVec3 w))
          exact h.congr_deriv (by simp)
        have huH_mem0 : uH q₀ + (0 : ℝ) • toVec3 w ∈ (chartAt Vec3 q₀).target := by
          simpa using uH.map_source hq₀_src
        have hv_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => uH.symm (uH q₀ + t • toVec3 w)) 0 :=
          ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas huH_mem0).mdifferentiableAt (by simp)).comp
            (0 : ℝ) hlin_v.differentiableAt.mdifferentiableAt
        have htw_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t * w 1) 0 :=
          ((differentiableAt_id (x := (0 : ℝ))).mul (differentiableAt_const (w 1))).mdifferentiableAt
        have hcyl_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 :=
          mdifferentiableAt_hcMk htw_diff hv_diff
        have hc2 := DFunLike.congr_fun
          (mfderiv_comp (0 : ℝ) (by rw [hγ_0]; exact (S.sliceCollar.embedded.contMDiff (hcMk 0 q₀)).mdifferentiableAt (by simp)) hcyl_diff) (1 : ℝ)
        have hcyl_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 (1 : ℝ) =
            (w 1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w)) := by
          have ht1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t * w 1) 0 (1 : ℝ) = w 1 := by
            rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun t : ℝ => t * w 1) 0 (1 : ℝ) = w 1
            rw [((hasDerivAt_id' (0 : ℝ)).mul_const (w 1)).hasFDerivAt.fderiv]; simp
          have ht2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => uH.symm (uH q₀ + t • toVec3 w)) 0 (1 : ℝ) =
              mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w) := by
            have hc3 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
              ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas huH_mem0).mdifferentiableAt (by simp))
              hlin_v.differentiableAt.mdifferentiableAt) (1 : ℝ)
            change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => uH.symm (uH q₀ + t • toVec3 w)) 0 (1 : ℝ) =
              mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀ + (0 : ℝ) • toVec3 w)
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => uH q₀ + t • toVec3 w) 0 (1 : ℝ)) at hc3
            have hld : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => uH q₀ + t • toVec3 w) 0 (1 : ℝ) = toVec3 w := by
              rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun t : ℝ => uH q₀ + t • toVec3 w) 0 (1 : ℝ) = toVec3 w
              rw [hlin_v.hasFDerivAt.fderiv]; simp
            rw [hld, zero_smul, add_zero] at hc3
            exact hc3
          exact (mfderiv_hcMk htw_diff hv_diff (1 : ℝ)).trans (Prod.ext ht1 ht2)
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ γ_cyl) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (γ_cyl 0)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) γ_cyl 0 (1 : ℝ)) at hc2
        rw [hcyl_d] at hc2
        have htr_m : ∀ (z : HorizonCylinder S.H) (_ : z = hcMk 0 q₀) (v : ℝ × Vec3),
            (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map z v : Coord5) =
            (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀) v : Coord5) := by
          rintro _ rfl _; rfl
        exact hc2.trans (htr_m (γ_cyl 0) hγ_0 _)
      intro i
      have hlin_w : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ w =
          w 0 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ (Pi.single 0 1) +
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ wr := by
        conv_lhs => rw [hw_sp]
        rw [map_add, show w0 = w 0 • Pi.single 0 1 from rfl, map_smul]
      rw [hlin_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0_push, hr_push]
    intro w₁ w₂ hw
    suffices hker : ∀ w : Coord5, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ w = 0 → w = 0 from
      sub_eq_zero.mp (hker (w₁ - w₂) (by rw [map_sub, hw, sub_self]))
    intro w hw0
    have hsum0 : w 0 • S.T (S.sliceCollar.map (hcMk 0 q₀)) +
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀)
          (w 1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w)) = 0 := by
      funext i
      have hi := hΦ_eq w i
      rw [hw0] at hi
      change w 0 * (S.T (S.sliceCollar.map (hcMk 0 q₀)) : Coord5) i +
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀)
            (w 1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w)) : Coord5) i = 0
      rw [show (S.T (S.sliceCollar.map (hcMk 0 q₀)) : Coord5) i = (S.T p₀ : Coord5) i from
        congrFun (congrArg (fun p => (S.T p : Coord5)) (sliceCollar_hcMk_zero S q₀)) i]
      exact hi.symm
    have hN_eval := congrArg (S.g.form (S.sliceCollar.map (hcMk 0 q₀)) (S.sliceCollar.normal (hcMk 0 q₀))) hsum0
    rw [map_add, map_smul, smul_eq_mul, S.sliceCollar.orth (hcMk 0 q₀), add_zero, map_zero] at hN_eval
    have hw0_0 : w 0 = 0 := (mul_eq_zero.mp hN_eval).resolve_right (sliceCollar_normal_T_ne_zero S q₀)
    rw [hw0_0, zero_smul, zero_add] at hsum0
    let v_cyl : TangentSpace 𝓘(ℝ, ℝ × Vec3) (hcMk 0 q₀) :=
      (w 1, mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w))
    have hv_cyl_0 : v_cyl = 0 := by
      by_contra hne
      have hpos := S.sliceCollar.spacelike (hcMk 0 q₀) v_cyl hne
      unfold LorentzianMetric.sliceFlat at hpos
      change 0 < S.g.form (S.sliceCollar.map (hcMk 0 q₀))
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀) v_cyl)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 q₀) v_cyl) at hpos
      rw [hsum0, map_zero] at hpos; exact lt_irrefl 0 hpos
    have hw1_0 : w 1 = 0 := congrArg Prod.fst hv_cyl_0
    have htv_0 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w) = 0 := congrArg Prod.snd hv_cyl_0
    have hinv_uH : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH q₀
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) uH.symm (uH q₀) (toVec3 w)) = toVec3 w := by
      have hev : (uH : S.H → Vec3) ∘ (uH.symm : Vec3 → S.H) =ᶠ[𝓝 (uH q₀)] id :=
        Filter.mem_of_superset (uH.open_target.mem_nhds (uH.map_source hq₀_src)) (fun z hz => uH.right_inv hz)
      have hc := DFunLike.congr_fun (mfderiv_comp (uH q₀)
        ((contMDiffAt_of_mem_maximalAtlas huH_atlas (by rw [uH.left_inv hq₀_src]; exact hq₀_src)).mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas huH_atlas (uH.map_source hq₀_src)).mdifferentiableAt (by simp))) (toVec3 w)
      rw [hev.mfderiv_eq, mfderiv_id, uH.left_inv hq₀_src] at hc; exact hc.symm
    have htoVec3_0 : toVec3 w = 0 := by rw [← hinv_uH, htv_0, map_zero]
    ext i; fin_cases i
    · exact hw0_0
    · exact hw1_0
    · exact congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) htoVec3_0) 0
    · exact congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) htoVec3_0) 1
    · exact congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) htoVec3_0) 2
  -- Apply inverse function theorem to `c ∘ Ψ` at `x₀`!
  let Ψc : Coord5 → Coord5 := fun x => c (Ψ x)
  have hΨc_at : ContDiffAt ℝ ∞ Ψc x₀ :=
    ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rw [hΨ_x0]; exact hp₀_src)).comp x₀ hΨ_at).contDiffAt
  have hΨc_inj : Function.Injective (fderiv ℝ Ψc x₀) := by
    intro w₁ w₂ hw
    have hm := mfderiv_comp x₀
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rw [hΨ_x0]; exact hp₀_src)).mdifferentiableAt (by simp))
      (hΨ_at.mdifferentiableAt (by simp))
    have heq : ∀ w : Coord5, fderiv ℝ Ψc x₀ w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p₀ (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Ψ x₀ w) := fun w => by
      have h := DFunLike.congr_fun hm w; rw [mfderiv_eq_fderiv, hΨ_x0] at h; exact h
    rw [heq w₁, heq w₂] at hw
    exact hΨ_inj ((AtlasChart.deriv_invertible c hc_atlas hp₀_src).injective hw)
  have hΨc_surj : Function.Surjective (fderiv ℝ Ψc x₀) :=
    LinearMap.injective_iff_surjective.mp hΨc_inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ Ψc x₀)
    (LinearMap.ker_eq_bot.mpr hΨc_inj) (LinearMap.range_eq_top.mpr hΨc_surj)
  have hhas : HasFDerivAt Ψc (L : Coord5 →L[ℝ] Coord5) x₀ :=
    (hΨc_at.differentiableAt (by simp)).hasFDerivAt
  let φ := hΨc_at.toOpenPartialHomeomorph Ψc hhas (by simp)
  have hx0_φ : x₀ ∈ φ.source := hΨc_at.mem_toOpenPartialHomeomorph_source hhas (by simp)
  -- Restrict `φ.source` to `B = {x ∈ φ.source | |x 1| < min δ_ρ δ_q ∧ toVec3 x ∈ uH.target ∧ uH.symm (toVec3 x) ∈ W_s ∧ Ψ x ∈ c.source}`
  let B : Set Coord5 :=
    φ.source ∩ {x : Coord5 | |x 1| < min δ_ρ δ_q} ∩
    (toVec3 ⁻¹' (uH.target ∩ uH.symm ⁻¹' W_s)) ∩ (Ψ ⁻¹' c.source)
  have hB_open : IsOpen B := by
    have h1 : IsOpen {x : Coord5 | |x 1| < min δ_ρ δ_q} :=
      isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 1))
    have h2 : IsOpen (uH.target ∩ uH.symm ⁻¹' W_s) :=
      uH.continuousOn_invFun.isOpen_inter_preimage uH.open_target hWs_open
    have h3 : IsOpen (toVec3 ⁻¹' (uH.target ∩ uH.symm ⁻¹' W_s)) :=
      h2.preimage htoVec3_sm.continuous
    have hΨ_cont_on : ContinuousOn Ψ (toVec3 ⁻¹' uH.target) := by
      intro x hx
      have h1' : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Vec3) ∞ (fun z => uH.symm (toVec3 z)) x :=
        (contMDiffAt_symm_of_mem_maximalAtlas huH_atlas hx).comp x htoVec3_sm.contMDiff.contMDiffAt
      have h2' : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × Vec3) ∞
          (fun z => hcMk (z 1) (uH.symm (toVec3 z))) x :=
        contMDiffAt_hcMk ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).contMDiff.contMDiffAt) h1'
      exact ((S.station_smooth _).comp x
        (((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffAt).prodMk
          ((S.sliceCollar.embedded.contMDiff _).comp x h2'))).continuousAt.continuousWithinAt
    have h4 : IsOpen ((toVec3 ⁻¹' (uH.target ∩ uH.symm ⁻¹' W_s)) ∩ Ψ ⁻¹' c.source) :=
      (hΨ_cont_on.mono (fun x hx => hx.1)).isOpen_inter_preimage h3 c.open_source
    have hB_eq : B = (φ.source ∩ {x : Coord5 | |x 1| < min δ_ρ δ_q}) ∩
        ((toVec3 ⁻¹' (uH.target ∩ uH.symm ⁻¹' W_s)) ∩ Ψ ⁻¹' c.source) := by
      ext x; simp [B]; tauto
    rw [hB_eq]; exact (φ.open_source.inter h1).inter h4
  have hx0_B : x₀ ∈ B := by
    refine ⟨⟨⟨hx0_φ, ?_⟩, ?_⟩, ?_⟩
    · show |x₀ 1| < min δ_ρ δ_q; simp [x₀, fromVec3, lt_min hδ_ρ hδ_q]
    · rw [Set.mem_preimage, hx₀_v]
      refine ⟨uH.map_source hq₀_src, ?_⟩
      change uH.symm (uH q₀) ∈ W_s
      rwa [uH.left_inv hq₀_src]
    · change Ψ x₀ ∈ c.source; rwa [hΨ_x0]
  -- `U := c.source ∩ c ⁻¹' (φ '' B)` is an open neighborhood of `p₀` in `S.M`!
  let U : Set S.M := c.source ∩ c ⁻¹' (φ '' B)
  have hU_open : IsOpen U :=
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source (φ.isOpen_image_of_subset_source hB_open (fun x hx => hx.1.1.1))
  have hp0_U : p₀ ∈ U := by
    refine ⟨hp₀_src, ⟨x₀, hx0_B, ?_⟩⟩
    change Ψc x₀ = c p₀; simp [Ψc, hΨ_x0]
  refine ⟨U, hU_open, hp0_U, fun p ⟨hpU, hp_ext⟩ => ?_⟩
  obtain ⟨x, hxB, hφx⟩ := hpU.2
  have hΨx_eq : Ψ x = p := by
    have h1 : c (Ψ x) = c p := hφx
    exact c.injOn hxB.2 hpU.1 h1
  let q' : S.H := uH.symm (toVec3 x)
  have hq'_Ws : q' ∈ W_s := hxB.1.2.2
  have hcol_ext : S.sliceCollar.map (x 1, q') ∈ S.exterior := by
    have h1 : S.stationFlow (-(x 0)) p = S.sliceCollar.map (x 1, q') := by
      rw [← hΨx_eq]; dsimp only [Ψ, q']; rw [← S.station_add, neg_add_cancel, S.station_zero, hcMk_eq]
    rw [← h1]; exact stationFlow_mem_exterior S (-(x 0)) hp_ext
  have hx1_abs : |x 1| < min δ_ρ δ_q := hxB.1.1.2
  have hx1_pos : 0 < x 1 := by
    rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
    · exfalso
      have hmem : x 1 ∈ Ioo (-δ_q) 0 := ⟨by linarith [(abs_lt.mp hx1_abs).1, min_le_right δ_ρ δ_q], hneg⟩
      exact hneg_excl (x 1) hmem q' hq'_Ws.1 hcol_ext
    · exfalso
      rw [hzero, S.sliceCollar_zero] at hcol_ext
      have hfr : S.horizonEmb q' ∈ frontier S.exterior := by
        have hmem : S.horizonEmb q' ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) := by
          rw [← S.horizonEmb_range]; exact ⟨q', rfl⟩
        exact hmem.2
      exact hfr.2 (by rwa [(isOpen_exterior S).interior_eq])
    · exact hpos
  have hx1_lt : x 1 < δ_ρ := lt_of_lt_of_le (abs_lt.mp hx1_abs).2 (min_le_left δ_ρ δ_q)
  obtain ⟨θ₁, θ₂, hθ⟩ := hm.orbit_surj q'
  have hcol_orb : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (x 1, hm.γ (hm.s q'))) = S.sliceCollar.map (x 1, q') :=
    S.sliceCollar_axial θ₁ θ₂ (x 1) (hm.γ (hm.s q')) q' hθ
  refine ⟨x 1, ⟨hx1_pos, hx1_lt⟩, hm.s q', hm.s_mem q', abs_lt.mpr ⟨by linarith [hq'_Ws.2.1], by linarith [hq'_Ws.2.2]⟩,
    x 0, θ₁, θ₂, ?_⟩
  rw [hcol_orb]; exact hΨx_eq

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
