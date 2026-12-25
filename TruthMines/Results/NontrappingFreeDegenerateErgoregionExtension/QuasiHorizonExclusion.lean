/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.PathConnected
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.DistanceOrder
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.CollarAndIslands
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.CoreCausalityBridge
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.LegacyTransport4

/-!
# Spatially Bounded `T`-Invariant Null Quasi-Horizon Exclusion and Orbit-Area Positivity

Formalizes:
1. **Coordinate Geodesic & Null-Screen Vacuum Ricci-Trace Bridge**: translates
   `TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.IsGeodesicOn` on
   `OpenSpacetime4 E hE` to the coordinate `christoffel4` geodesic ODE via `AtlasChart.koszul`,
   constructs parallel-transported 2D transverse orthonormal screens along null geodesics, and
   proves exact 2-screen Riemann trace cancellation `∑_{a=1}^2 R(e_a, γ', e_a, γ') = 0` from
   `Ric(g) = 0`.
2. **Chruściel–Galloway Invariant Quasi-Horizon Exclusion** (`arXiv:1004.0513v1`, Theorem 2.5):
   rules out nonempty compact `T`-invariant null quasi-horizons `K₀ ⊆ S.Q` in the globally
   hyperbolic `O₂(r⁻¹)` asymptotically flat domain of outer communications `(E = ℝ × S.Q, S.g)`.
3. **Cartan–Frobenius Prehorizon Exclusion & Orbit-Area Positivity Without `NT`**:
   proves `W[T, Z] > 0` everywhere off the symmetry axis `{Z = 0}` and `Z ≠ 0` everywhere on
   `S.openErgoregion` for any connected `2π`-periodic Killing extension of the Hawking collar.
4. **Alexakis Lemma 3.12 & Uniform Sweep-Out Orbit-Area Lower Bound**:
   proves `liminf |Z|_G > 0` along `2π`-periodic circular Killing flows via the parallel-frame
   ODE `u'' = λ² u` (`λ² ≥ 0`) and deduces uniform `W[T, Z] ≥ μ_*² > 0` across globally
   `p`-convex extensions on `{X ≥ δ_*}`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Finset Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-! ### 1. Quasi-Horizon Definitions, Coordinate Geodesic Bridge, and Vacuum Null-Screen Trace -/

/-- A smooth affine null geodesic `β : I → E` defined on an open interval `I ⊆ ℝ` containing `0`
that is maximally extended inside `E` (cannot tend to any limit in `E` at a frontier point of `I`). -/
structure IsMaximalNullGeneratorIn4
    (g : Sym2Field4) (E : Set Vec4) (I : Set ℝ) (β : ℝ → Vec4) : Prop where
  isOpen_I : IsOpen I
  convex_I : Convex ℝ I
  zero_mem_I : (0 : ℝ) ∈ I
  maps_E : MapsTo β I E
  smooth_β : ContDiffOn ℝ (⊤ : ℕ∞) β I
  deriv_zero_ne : deriv β 0 ≠ 0
  null_tangent : ∀ s ∈ I, quadForm4 (g (β s)) (deriv β s) = 0
  geodesic_ode :
    ∀ s ∈ I, ∀ σ : Fin 4,
      HasDerivAt (fun u => deriv β u σ)
        (-∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (β s) σ α ν * deriv β s α * deriv β s ν) s
  no_frontier_limit_in_E :
    ∀ s_lim ∈ frontier I,
      ¬ ∃ x_lim ∈ E, Tendsto β (nhdsWithin s_lim I) (nhds x_lim)

/-- Compact spatially bounded `T`-invariant null quasi-horizon `K₀ ⊆ S.Q`
(Chruściel–Galloway `arXiv:1004.0513v1`, Definition 2.3): `K₀` is a nonempty compact subset of
`S.Q` such that through every `q_* ∈ K₀` passes a local smooth spatial leaf `{q ∈ V_q | ψ q = 0} ⊆ K₀`
whose stationary lift `ℝ × {ψ = 0}` is null at `(0, q_*)` and admits a maximally extended null
geodesic generator `β : I → E` through `(0, q_*)` tangent to `ℝ × {ψ = 0}` whose spatial projection
remains in `K₀` for all `s ∈ I`. -/
structure IsCompactInvariantQuasiHorizon3
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) (K₀ : Set Vec3) : Prop where
  K₀_compact : IsCompact K₀
  K₀_nonempty : K₀.Nonempty
  K₀_sub_Q : K₀ ⊆ S.Q
  local_leaf_and_generator :
    ∀ q_star ∈ K₀,
      ∃ (V_q : Set Vec3) (ψ : Vec3 → ℝ) (I : Set ℝ) (β : ℝ → Vec4),
        IsOpen V_q ∧ q_star ∈ V_q ∧ V_q ⊆ S.Q ∧
        ContDiffOn ℝ (⊤ : ℕ∞) ψ V_q ∧
        ψ q_star = 0 ∧
        (∃ i : Fin 3, fderiv ℝ ψ q_star (EuclideanSpace.single i (1 : ℝ)) ≠ 0) ∧
        (∀ q ∈ V_q, ψ q = 0 → q ∈ K₀) ∧
        gradNormSq4 S.g (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) = 0 ∧
        IsMaximalNullGeneratorIn4 S.g S.exteriorDomain I β ∧
        β 0 = spacetimePoint4 0 q_star ∧
        dirDeriv4 (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) (deriv β 0) = 0 ∧
        (∀ s ∈ I, spatialProj4 (β s) ∈ K₀)

lemma basisVec4_coord_ite (ρ ν : Fin 4) :
    basisVec4 ρ ν = if ν = ρ then (1 : ℝ) else 0 := by
  change (Pi.single ρ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = ρ then 1 else 0
  simp [Pi.single_apply]

lemma bilinForm4_add_left_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ + u₂) v = bilinForm4 M u₁ v + bilinForm4 M u₂ v := by
  unfold bilinForm4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (u₁ μ + u₂ μ) * v ν = M μ ν * u₁ μ * v ν + M μ ν * u₂ μ * v ν
  ring

lemma bilinForm4_sub_left_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ - u₂) v = bilinForm4 M u₁ v - bilinForm4 M u₂ v := by
  unfold bilinForm4
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (u₁ μ - u₂ μ) * v ν = M μ ν * u₁ μ * v ν - M μ ν * u₂ μ * v ν
  ring

lemma bilinForm4_smul_left_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Vec4) :
    bilinForm4 M (a • u) v = a * bilinForm4 M u v := by
  unfold bilinForm4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (a * u μ) * v ν = a * (M μ ν * u μ * v ν)
  ring

lemma bilinForm4_add_right_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Vec4) :
    bilinForm4 M u (v₁ + v₂) = bilinForm4 M u v₁ + bilinForm4 M u v₂ := by
  unfold bilinForm4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * u μ * (v₁ ν + v₂ ν) = M μ ν * u μ * v₁ ν + M μ ν * u μ * v₂ ν
  ring

lemma bilinForm4_smul_right_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Vec4) :
    bilinForm4 M u (a • v) = a * bilinForm4 M u v := by
  unfold bilinForm4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * u μ * (a * v ν) = a * (M μ ν * u μ * v ν)
  ring

lemma openSpacetime4_mvfderiv_chartAt_eq {E : Set Vec4} (hE : IsOpen E)
    (p₀ p : OpenSpacetime4 E hE) (v : TangentSpace 𝓘(ℝ, Vec4) p) :
    mvfderiv 𝓘(ℝ, Vec4) (chartAt Vec4 p₀) p v = (v : Vec4) := by
  classical
  let U := OpenSpacetime4 E hE
  let c := chartAt Vec4 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas p₀
  have hp : p ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hmd : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p v : Vec4) = (v : Vec4)
  simp only [mfderiv, hmd, ↓reduceIte]
  rw [writtenInExtChartAt, show range (𝓘(ℝ, Vec4) : Vec4 → Vec4) = univ by simp, fderivWithin_univ]
  have hp_eq : (extChartAt 𝓘(ℝ, Vec4) p) p = p.1 := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  rw [hp_eq]
  have hev : ((extChartAt 𝓘(ℝ, Vec4) (c p)) ∘ c ∘ (extChartAt 𝓘(ℝ, Vec4) p).symm) =ᶠ[𝓝 p.1]
      (fun y : Vec4 => y) := by
    filter_upwards [hE.mem_nhds p.2] with y hy
    let yU : U := ⟨y, hy⟩
    have hy_src : yU ∈ (chartAt Vec4 p).source := by
      simp [TopologicalSpace.Opens.chartAt_eq]
    have hy_eq : (chartAt Vec4 p) yU = y := by
      simp [TopologicalSpace.Opens.chartAt_eq]; rfl
    dsimp [Function.comp, extChartAt]
    rw [← hy_eq, (chartAt Vec4 p).left_inv hy_src]
    simp [c, TopologicalSpace.Opens.chartAt_eq]
  rw [hev.fderiv_eq, fderiv_fun_id]
  rfl

lemma openSpacetime4_atlasField_eq {E : Set Vec4} (hE : IsOpen E)
    (p₀ p : OpenSpacetime4 E hE) (u : Vec4) :
    (AtlasChart.field (chartAt Vec4 p₀) u p : Vec4) = u := by
  let U := OpenSpacetime4 E hE
  let c := chartAt Vec4 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas p₀
  have hp : p ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hpush : mvfderiv 𝓘(ℝ, Vec4) c p (AtlasChart.field c u p) = u :=
    AtlasChart.push_field c hc u hp
  rwa [openSpacetime4_mvfderiv_chartAt_eq hE p₀ p (AtlasChart.field c u p)] at hpush

/-- Coordinate identification of `AtlasChart.connectionSymbol` on `OpenSpacetime4 E hE` with
`christoffel4` for any compatible torsion-free connection `D`. -/
lemma openSpacetime4_connectionSymbol_eq_christoffel4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 E hE → Type _)}
    (hmet : (coreLorentzianMetric4 hE hg_sm hg_lor).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (b : Module.Basis (Fin 4) ℝ Vec4)
    (p : OpenSpacetime4 E hE) (u v : Vec4) (σ : Fin 4) :
    AtlasChart.connectionSymbol b (chartAt Vec4 p) D p u v σ =
      ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g p.1 σ α ν * u α * v ν := by
  let U := OpenSpacetime4 E hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  let Z_vec : Vec4 := AtlasChart.connectionSymbol b c D p u v
  have hZ_eq : Z_vec = (D (AtlasChart.field c u) p (AtlasChart.field c v p) : Vec4) := by
    have h1 := AtlasChart.connectionSymbol_apply b c hc D hp u v
    exact h1.trans (openSpacetime4_mvfderiv_chartAt_eq hE p p
      (D (AtlasChart.field c u) p (AtlasChart.field c v p)))
  have hrate : ∀ (a d e : Vec4),
      G.toPseudoRiemannianMetric.metricRate
        (AtlasChart.field c a) (AtlasChart.field c d) (AtlasChart.field c e) p =
      ∑ μ : Fin 4, a μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * d α * e ν := by
    intro a d e
    unfold PseudoRiemannianMetric.metricRate
    rw [AtlasChart.rate c hc hp (G.toPseudoRiemannianMetric.pairField
      (AtlasChart.field c d) (AtlasChart.field c e)) a]
    have hcp : c p = p.1 := by simp [c, TopologicalSpace.Opens.chartAt_eq]
    rw [hcp]
    have hev : (fun y : Vec4 =>
        G.toPseudoRiemannianMetric.pairField
          (AtlasChart.field c d) (AtlasChart.field c e) (c.symm y)) =ᶠ[𝓝 p.1]
        (fun y : Vec4 => bilinForm4 (g y) d e) := by
      filter_upwards [hE.mem_nhds p.2] with y hy
      let yU : U := ⟨y, hy⟩
      have hyU_src : yU ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
      have hcyU : c yU = y := by simp [c, TopologicalSpace.Opens.chartAt_eq]; rfl
      have hsymm_y : c.symm y = yU := by
        rw [← hcyU]
        exact c.left_inv hyU_src
      rw [hsymm_y]
      unfold PseudoRiemannianMetric.pairField
      rw [openSpacetime4_atlasField_eq hE p yU d, openSpacetime4_atlasField_eq hE p yU e]
      change matrixBilinCLM4 (g y) d e = bilinForm4 (g y) d e
      exact matrixBilinCLM4_apply (g y) d e
    rw [hev.fderiv_eq]
    have ha_decomp : a = ∑ μ : Fin 4, a μ • basisVec4 μ := by
      ext μ
      change a μ = (∑ x : Fin 4, a x • basisVec4 x) μ
      have hsum_ap : (∑ x : Fin 4, a x • basisVec4 x) μ =
          ∑ x : Fin 4, a x * basisVec4 x μ := by
        change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ x : Fin 4, a x • basisVec4 x) μ = _
        rw [map_sum]
        simp
      rw [hsum_ap]
      simp [basisVec4_coord_ite]
    conv_lhs => rw [ha_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    have hsum_fderiv :
        HasFDerivAt (fun y : Vec4 => bilinForm4 (g y) d e)
          (∑ α : Fin 4, ∑ ν : Fin 4,
            (d α * e ν) • fderiv ℝ (fun y => g y α ν) p.1) p.1 := by
      unfold bilinForm4
      have hfn : (fun y : Vec4 => ∑ α : Fin 4, ∑ ν : Fin 4, g y α ν * d α * e ν) =
          ∑ α ∈ (Finset.univ : Finset (Fin 4)),
            fun y : Vec4 => ∑ ν : Fin 4, (d α * e ν) * g y α ν := by
        funext y
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [hfn]
      refine HasFDerivAt.sum fun α _ => ?_
      have hfn2 : (fun y : Vec4 => ∑ ν : Fin 4, (d α * e ν) * g y α ν) =
          ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
            fun y : Vec4 => (d α * e ν) * g y α ν := by
        funext y; simp only [Finset.sum_apply]
      rw [hfn2]
      refine HasFDerivAt.sum fun ν _ => ?_
      have hg_d : DifferentiableAt ℝ (fun y : Vec4 => g y α ν) p.1 :=
        (((hg_sm α ν).contDiffAt (hE.mem_nhds p.2)).of_le (by simp)).differentiableAt
          (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      exact hg_d.hasFDerivAt.const_mul (d α * e ν)
    rw [hsum_fderiv.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
    unfold pderiv4
    ring
  have hsym_g : ∀ a d : Fin 4, g p.1 a d = g p.1 d a := by
    intro a d
    have := congr_fun (congr_fun (hg_lor p.1 p.2).isSymm d) a
    simpa [Matrix.transpose_apply] using this
  have hsym_pd : ∀ (μ a d : Fin 4),
      pderiv4 μ (fun z => g z a d) p.1 = pderiv4 μ (fun z => g z d a) p.1 := by
    intro μ a d
    have hev : (fun z => g z a d) =ᶠ[𝓝 p.1] (fun z => g z d a) := by
      filter_upwards [hE.mem_nhds p.2] with z hz
      have := congr_fun (congr_fun (hg_lor z hz).isSymm d) a
      simpa [Matrix.transpose_apply] using this
    unfold pderiv4
    rw [hev.fderiv_eq]
  have hlow : ∀ ρ : Fin 4,
      ∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ =
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
          (pderiv4 α (fun z => g z ν ρ) p.1 +
           pderiv4 ν (fun z => g z α ρ) p.1 -
           pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν := by
    intro ρ
    have hk := AtlasChart.koszul c hc G.toPseudoRiemannianMetric D hmet htor hp v u (basisVec4 ρ)
    have hlhs : 2 * G.toPseudoRiemannianMetric.form p
        (D (AtlasChart.field c u) p (AtlasChart.field c v p))
        (AtlasChart.field c (basisVec4 ρ) p) =
        2 * ∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ := by
      congr 1
      have hf_eq : G.toPseudoRiemannianMetric.form p
          (D (AtlasChart.field c u) p (AtlasChart.field c v p))
          (AtlasChart.field c (basisVec4 ρ) p) =
          matrixBilinCLM4 (g p.1)
            (D (AtlasChart.field c u) p (AtlasChart.field c v p) : Vec4)
            (AtlasChart.field c (basisVec4 ρ) p : Vec4) := rfl
      rw [hf_eq, openSpacetime4_atlasField_eq hE p p (basisVec4 ρ), ← hZ_eq,
          matrixBilinCLM4_apply]
      unfold bilinForm4
      calc (∑ τ : Fin 4, ∑ ν : Fin 4, g p.1 τ ν * Z_vec τ * basisVec4 ρ ν)
          = ∑ τ : Fin 4, g p.1 τ ρ * Z_vec τ := by
              refine Finset.sum_congr rfl fun τ _ => ?_
              simp [basisVec4_coord_ite]
        _ = ∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ := by
              refine Finset.sum_congr rfl fun τ _ => by rw [hsym_g τ ρ]
    rw [hlhs, hrate v u (basisVec4 ρ), hrate u (basisVec4 ρ) v, hrate (basisVec4 ρ) v u] at hk
    have ht1 : (∑ μ : Fin 4, v μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * u α * basisVec4 ρ ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν := by
      calc (∑ μ : Fin 4, v μ * ∑ α : Fin 4, ∑ ν : Fin 4,
            pderiv4 μ (fun z => g z α ν) p.1 * u α * basisVec4 ρ ν)
          = ∑ ν : Fin 4, v ν * ∑ α : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α := by
              refine Finset.sum_congr rfl fun ν _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun α _ => ?_
              simp [basisVec4_coord_ite]
        _ = ∑ ν : Fin 4, ∑ α : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν := by
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν :=
              Finset.sum_comm
    have ht2 : (∑ μ : Fin 4, u μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * basisVec4 ρ α * v ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * u α * v ν := by
      calc (∑ α : Fin 4, u α * ∑ τ : Fin 4, ∑ ν : Fin 4,
            pderiv4 α (fun z => g z τ ν) p.1 * basisVec4 ρ τ * v ν)
          = ∑ α : Fin 4, u α * ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * v ν := by
              refine Finset.sum_congr rfl fun α _ => ?_
              congr 1
              rw [Finset.sum_eq_single ρ]
              · simp only [basisVec4_coord_ite, ↓reduceIte, mul_one]
                refine Finset.sum_congr rfl fun ν _ => by rw [hsym_pd α ρ ν]
              · intro τ _ hτ; simp [basisVec4_coord_ite, hτ]
              · intro h; exact False.elim (h (Finset.mem_univ ρ))
        _ = ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * u α * v ν := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => by ring
    have ht3 : (∑ μ : Fin 4, basisVec4 ρ μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * v α * u ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ρ (fun z => g z α ν) p.1 * u α * v ν := by
      rw [Finset.sum_eq_single ρ]
      · simp only [basisVec4_coord_ite, ↓reduceIte, one_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [hsym_pd ρ ν α]; ring
      · intro μ _ hμ; simp [basisVec4_coord_ite, hμ]
      · intro h; exact False.elim (h (Finset.mem_univ ρ))
    rw [ht1, ht2, ht3] at hk
    have hrhs :
        (∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν) +
        (∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * u α * v ν) -
        (∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ρ (fun z => g z α ν) p.1 * u α * v ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4,
          (pderiv4 α (fun z => g z ν ρ) p.1 +
           pderiv4 ν (fun z => g z α ρ) p.1 -
           pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hrhs] at hk
    linarith
  have hu_det : IsUnit (g p.1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg_lor p.1 p.2).det_neg)
  have hinv_mul : ∀ σ τ : Fin 4,
      ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * g p.1 ρ τ = if σ = τ then 1 else 0 := by
    intro σ τ
    have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g p.1) hu_det) σ) τ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc Z_vec σ
      = ∑ τ : Fin 4, (if σ = τ then (1 : ℝ) else 0) * Z_vec τ := by simp
    _ = ∑ τ : Fin 4, (∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * g p.1 ρ τ) * Z_vec τ := by
          refine Finset.sum_congr rfl fun τ _ => by rw [hinv_mul σ τ]
    _ = ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * (∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ) := by
          calc (∑ τ : Fin 4, (∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * g p.1 ρ τ) * Z_vec τ)
              = ∑ τ : Fin 4, ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * (g p.1 ρ τ * Z_vec τ) := by
                  refine Finset.sum_congr rfl fun τ _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ρ _ => by ring
            _ = ∑ ρ : Fin 4, ∑ τ : Fin 4, (g p.1)⁻¹ σ ρ * (g p.1 ρ τ * Z_vec τ) :=
                  Finset.sum_comm
            _ = ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * (∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ) := by
                  refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.mul_sum]
    _ = ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ *
          ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
            (pderiv4 α (fun z => g z ν ρ) p.1 +
             pderiv4 ν (fun z => g z α ρ) p.1 -
             pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν) := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [hlow ρ]
    _ = ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g p.1 σ α ν * u α * v ν := by
          unfold christoffel4
          calc (∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ *
                ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                  (pderiv4 α (fun z => g z ν ρ) p.1 +
                   pderiv4 ν (fun z => g z α ρ) p.1 -
                   pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν))
              = ∑ ρ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                  (1 / 2 : ℝ) * ((g p.1)⁻¹ σ ρ *
                    (pderiv4 α (fun z => g z ν ρ) p.1 +
                     pderiv4 ν (fun z => g z α ρ) p.1 -
                     pderiv4 ρ (fun z => g z α ν) p.1)) * u α * v ν := by
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    rw [← mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by ring
            _ = ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
                  (1 / 2 : ℝ) * ((g p.1)⁻¹ σ ρ *
                    (pderiv4 α (fun z => g z ν ρ) p.1 +
                     pderiv4 ν (fun z => g z α ρ) p.1 -
                     pderiv4 ρ (fun z => g z α ν) p.1)) * u α * v ν :=
                    Finset.sum_comm
            _ = ∑ α : Fin 4, ∑ ν : Fin 4,
                  ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ *
                    (pderiv4 α (fun z => g z ν ρ) p.1 +
                     pderiv4 ν (fun z => g z α ρ) p.1 -
                     pderiv4 ρ (fun z => g z α ν) p.1)) * u α * v ν := by
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ν _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- Every `TruthMines.Core` geodesic `IsGeodesicOn D γ J` (`IsOpen J`) on `OpenSpacetime4 E hE`
satisfies the coordinate `christoffel4` geodesic ODE on `J`. -/
theorem coreGeodesicOn_christoffel_ode4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 E hE → Type _)}
    (hmet : (coreLorentzianMetric4 hE hg_sm hg_lor).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {γ : ℝ → OpenSpacetime4 E hE} {J : Set ℝ} (hJ : IsOpen J)
    (hgeo : IsGeodesicOn D γ J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (γ s).1) J ∧
    ∀ s ∈ J, ∀ σ : Fin 4,
      HasDerivAt (fun u => deriv (fun w => (γ w).1) u σ)
        (-∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (γ s).1 σ α ν *
            deriv (fun w => (γ w).1) s α *
            deriv (fun w => (γ w).1) s ν) s := by
  let U := OpenSpacetime4 E hE
  let γ_raw : ℝ → Vec4 := fun s => (γ s).1
  have hsm_raw : ∀ s ∈ J, ContDiffAt ℝ (⊤ : ℕ∞) γ_raw s := by
    intro s hs
    exact contMDiffAt_iff_contDiffAt.mp
      ((openSpacetime4_sub_val_smooth U (γ s)).comp s (hgeo.1.contMDiffAt (hJ.mem_nhds hs)))
  refine ⟨fun s hs => (hsm_raw s hs).contDiffWithinAt, ?_⟩
  intro s hs σ
  let c := chartAt Vec4 (γ s)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas (γ s)
  have hp : γ s ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hvel_eq : chartVelocity c γ =ᶠ[𝓝 s] deriv γ_raw := by
    filter_upwards [hJ.mem_nhds hs] with u hu
    unfold chartVelocity
    rw [openSpacetime4_mvfderiv_chartAt_eq hE (γ s) (γ u)]
    exact openSpacetime4_curveVelocity_eq_deriv U (hgeo.1.contMDiffAt (hJ.mem_nhds hu))
  have hrate := hgeo.2 c hc s hs hp
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [← AtlasChart.connectionSymbol_apply b.toBasis c hc D hp] at hrate
  have hrate_raw : HasDerivAt (deriv γ_raw)
      (-AtlasChart.connectionSymbol b.toBasis c D (γ s) (deriv γ_raw s) (deriv γ_raw s)) s := by
    have h1 := hrate.congr_of_eventuallyEq hvel_eq.symm
    rwa [hvel_eq.self_of_nhds] at h1
  have hproj : HasDerivAt (fun u => deriv γ_raw u σ)
      ((vec4CoordCLM σ)
        (-AtlasChart.connectionSymbol b.toBasis c D (γ s) (deriv γ_raw s) (deriv γ_raw s))) s :=
    (vec4CoordCLM σ).hasFDerivAt.comp_hasDerivAt s hrate_raw
  have hval : (vec4CoordCLM σ)
      (-AtlasChart.connectionSymbol b.toBasis c D (γ s) (deriv γ_raw s) (deriv γ_raw s)) =
      -∑ α : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (γ_raw s) σ α ν * deriv γ_raw s α * deriv γ_raw s ν := by
    rw [map_neg]
    congr 1
    exact openSpacetime4_connectionSymbol_eq_christoffel4 hE hg_sm hg_lor hmet htor
      b.toBasis (γ s) (deriv γ_raw s) (deriv γ_raw s) σ
  rw [hval] at hproj
  exact hproj

/-- Inverse-metric decomposition `M⁻¹ = e₁ e₁ᵀ + e₂ e₂ᵀ - L L̄ᵀ - L̄ Lᵀ` for any 4D Lorentzian
matrix `M`, nonzero null vector `L`, and two `M`-orthonormal screen vectors `e₁, e₂ ⊥ L`. -/
lemma lorentzian_null_screen_inv_decomp4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {L e₁ e₂ : Vec4}
    (hL_ne : L ≠ 0) (hL_null : quadForm4 M L = 0)
    (he₁_norm : quadForm4 M e₁ = 1) (he₂_norm : quadForm4 M e₂ = 1)
    (he₁₂ : bilinForm4 M e₁ e₂ = 0)
    (he₁L : bilinForm4 M e₁ L = 0) (he₂L : bilinForm4 M e₂ L = 0) :
    ∃ L_bar : Vec4,
      quadForm4 M L_bar = 0 ∧
      bilinForm4 M L L_bar = -1 ∧
      bilinForm4 M e₁ L_bar = 0 ∧
      bilinForm4 M e₂ L_bar = 0 ∧
      ∀ ρ μ : Fin 4,
        M⁻¹ ρ μ = e₁ ρ * e₁ μ + e₂ ρ * e₂ μ - L ρ * L_bar μ - L_bar ρ * L μ := by
  have hsym := bilinForm4_symm_of_isSymm hM.isSymm
  obtain ⟨T₀, hT₀, hT₀_orth_pos⟩ := isLorentzianMatrix4_index_one hM
  have hT₀L_ne : bilinForm4 M T₀ L ≠ 0 :=
    fun h0 => ne_of_gt (hT₀_orth_pos L h0 hL_ne) hL_null
  let a₁ : ℝ := bilinForm4 M T₀ e₁
  let a₂ : ℝ := bilinForm4 M T₀ e₂
  let T_perp : Vec4 := T₀ - a₁ • e₁ - a₂ • e₂
  have h21 : bilinForm4 M e₂ e₁ = 0 := by rw [hsym]; exact he₁₂
  have hTp_e₁ : bilinForm4 M T_perp e₁ = 0 := by
    dsimp [T_perp]
    rw [bilinForm4_sub_left_qh, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh]
    change a₁ - a₁ * quadForm4 M e₁ - a₂ * bilinForm4 M e₂ e₁ = 0
    rw [he₁_norm, h21]; ring
  have hTp_e₂ : bilinForm4 M T_perp e₂ = 0 := by
    dsimp [T_perp]
    rw [bilinForm4_sub_left_qh, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh]
    change a₂ - a₁ * bilinForm4 M e₁ e₂ - a₂ * quadForm4 M e₂ = 0
    rw [he₁₂, he₂_norm]; ring
  have hTp_L : bilinForm4 M T_perp L = bilinForm4 M T₀ L := by
    dsimp [T_perp]
    rw [bilinForm4_sub_left_qh, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh, he₁L, he₂L]
    ring
  let c : ℝ := bilinForm4 M T_perp L
  have hc_ne : c ≠ 0 := by dsimp [c]; rwa [hTp_L]
  let q : ℝ := quadForm4 M T_perp
  let L_bar : Vec4 := (-(1 / c)) • T_perp + (q / (2 * c ^ 2)) • L
  have hLTp : bilinForm4 M L T_perp = c := hsym L T_perp
  have hLb_null : quadForm4 M L_bar = 0 := by
    change bilinForm4 M L_bar L_bar = 0
    dsimp [L_bar]
    rw [bilinForm4_add_left_qh, bilinForm4_add_right_qh, bilinForm4_add_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    change (-(1 / c)) * (-(1 / c) * q) + (-(1 / c)) * ((q / (2 * c ^ 2)) * c) +
      ((q / (2 * c ^ 2)) * (-(1 / c) * bilinForm4 M L T_perp) +
       (q / (2 * c ^ 2)) * ((q / (2 * c ^ 2)) * quadForm4 M L)) = 0
    rw [hLTp, hL_null]
    field_simp [hc_ne]; ring
  have hLLb : bilinForm4 M L L_bar = -1 := by
    dsimp [L_bar]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh, hLTp]
    change (-(1 / c)) * c + (q / (2 * c ^ 2)) * quadForm4 M L = -1
    rw [hL_null]
    field_simp [hc_ne]; ring
  have he₁Lb : bilinForm4 M e₁ L_bar = 0 := by
    have he₁Tp : bilinForm4 M e₁ T_perp = 0 := by rw [hsym]; exact hTp_e₁
    dsimp [L_bar]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh, he₁Tp, he₁L]
    ring
  have he₂Lb : bilinForm4 M e₂ L_bar = 0 := by
    have he₂Tp : bilinForm4 M e₂ T_perp = 0 := by rw [hsym]; exact hTp_e₂
    dsimp [L_bar]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh, he₂Tp, he₂L]
    ring
  refine ⟨L_bar, hLb_null, hLLb, he₁Lb, he₂Lb, ?_⟩
  let colVec : Fin 4 → Vec4 := ![e₁, e₂, L, L_bar]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun ρ i => colVec i ρ
  let J : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  have hJJ : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_four]
  have hdetJ : J.det ≠ 0 := by
    have h1 := congrArg Matrix.det hJJ
    rw [Matrix.det_mul, Matrix.det_one] at h1
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hBMB : Bᵀ * M * B = J := by
    have hentry : ∀ i j : Fin 4, (Bᵀ * M * B) i j = bilinForm4 M (colVec i) (colVec j) := by
      intro i j
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, bilinForm4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => by ring
    ext i j
    rw [hentry i j]
    have hLe₁ : bilinForm4 M L e₁ = 0 := by rw [hsym]; exact he₁L
    have hLe₂ : bilinForm4 M L e₂ = 0 := by rw [hsym]; exact he₂L
    have hLbe₁ : bilinForm4 M L_bar e₁ = 0 := by rw [hsym]; exact he₁Lb
    have hLbe₂ : bilinForm4 M L_bar e₂ = 0 := by rw [hsym]; exact he₂Lb
    have hLbL : bilinForm4 M L_bar L = -1 := by rw [hsym]; exact hLLb
    fin_cases i <;> fin_cases j <;>
      simpa [colVec, J, quadForm4]
  have huB : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hB0
    have hd := congrArg Matrix.det hBMB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB0, zero_mul, zero_mul] at hd
    exact hdetJ hd.symm
  have huBt : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  let N : Matrix (Fin 4) (Fin 4) ℝ := B * J * Bᵀ
  have hBMNB : Bᵀ * (M * N * M) * B = Bᵀ * M * B := by
    calc Bᵀ * (M * N * M) * B
        = (Bᵀ * M * B) * J * (Bᵀ * M * B) := by
            dsimp [N]; simp only [Matrix.mul_assoc]
      _ = J * J * J := by rw [hBMB]
      _ = J := by rw [hJJ, Matrix.one_mul]
      _ = Bᵀ * M * B := hBMB.symm
  have hMNM : M * N * M = M := by
    calc M * N * M
        = ((Bᵀ)⁻¹ * Bᵀ) * (M * N * M) * (B * B⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ huBt, Matrix.mul_nonsing_inv _ huB,
                Matrix.one_mul, Matrix.mul_one]
      _ = (Bᵀ)⁻¹ * (Bᵀ * (M * N * M) * B) * B⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (Bᵀ)⁻¹ * (Bᵀ * M * B) * B⁻¹ := by rw [hBMNB]
      _ = ((Bᵀ)⁻¹ * Bᵀ) * M * (B * B⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = M := by
            rw [Matrix.nonsing_inv_mul _ huBt, Matrix.mul_nonsing_inv _ huB,
                Matrix.one_mul, Matrix.mul_one]
  have hN_eq : M⁻¹ = N := by
    calc M⁻¹
        = (M⁻¹ * M) * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ huM, Matrix.one_mul]
      _ = M⁻¹ * (M * N * M) * M⁻¹ := by rw [hMNM]
      _ = (M⁻¹ * M) * N * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = N := by
            rw [Matrix.nonsing_inv_mul _ huM, Matrix.mul_nonsing_inv _ huM,
                Matrix.one_mul, Matrix.mul_one]
  intro ρ μ
  rw [hN_eq]
  dsimp [N, B, J, colVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Vacuum Transverse Null-Screen Riemann Trace Identity**:
in 4D pure vacuum (`ricci4 g x = 0`), for any nonzero null vector `L` at `x ∈ Ω` and any two
`g(x)`-orthonormal vectors `e₁, e₂` orthogonal to `L`, the 2-screen sectional-curvature trace
`∑_{a=1}^2 g_x(R(e_a, L) e_a, L)` vanishes identically (`= - ∑_{α,ν} ricci4 g x α ν L^α L^ν = 0`). -/
theorem vacuum_null_screen_riemann_trace_zero4
    {g : Sym2Field4} {Ω : Set Vec4} (hvac : SatisfiesEinsteinVacuum4 g Ω)
    {x : Vec4} (hx : x ∈ Ω)
    {L e₁ e₂ : Vec4}
    (hL_ne : L ≠ 0) (hL_null : quadForm4 (g x) L = 0)
    (he₁_norm : quadForm4 (g x) e₁ = 1) (he₂_norm : quadForm4 (g x) e₂ = 1)
    (he₁₂ : bilinForm4 (g x) e₁ e₂ = 0)
    (he₁L : bilinForm4 (g x) e₁ L = 0) (he₂L : bilinForm4 (g x) e₂ L = 0) :
    (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      g x α σ * riemann4 g x σ ρ μ ν * L α * e₁ ρ * e₁ μ * L ν) +
    (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      g x α σ * riemann4 g x σ ρ μ ν * L α * e₂ ρ * e₂ μ * L ν) = 0 := by
  obtain ⟨L_bar, _, _, _, _, hinv⟩ :=
    lorentzian_null_screen_inv_decomp4 (hvac.lorentzian x hx) hL_ne hL_null
      he₁_norm he₂_norm he₁₂ he₁L he₂L
  have hg_leg := toLeg_isSmoothLorentzianMetric4 hvac.isOpen_domain hvac.smooth hvac.lorentzian
  have hx_leg : toLeg4 x ∈ toLeg4 '' Ω := ⟨x, hx, rfl⟩
  let Rlow : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α ρ μ ν =>
    ∑ σ : Fin 4, g x α σ * riemann4 g x σ ρ μ ν
  have hRlow_eq_leg : ∀ α ρ μ ν : Fin 4,
      Rlow α ρ μ ν =
        TruthMines.DegenerateErgoregionKillingExtension.riemannLow4
          (toLegMetric4 g) (toLeg4 x) α ρ μ ν := by
    intro α ρ μ ν
    unfold TruthMines.DegenerateErgoregionKillingExtension.riemannLow4
    dsimp [Rlow]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [leg_riemann4_eq]
    simp [toLegMetric4]
  have hskew12 : ∀ a b c d : Fin 4, Rlow b a c d = -Rlow a b c d := by
    intro a b c d
    rw [hRlow_eq_leg, hRlow_eq_leg]
    exact TruthMines.DegenerateErgoregionKillingExtension.riemannLow4_skew12
      hg_leg hx_leg a b c d
  have hskew34 : ∀ a b c d : Fin 4, Rlow a b d c = -Rlow a b c d := by
    intro a b c d
    rw [hRlow_eq_leg, hRlow_eq_leg]
    exact TruthMines.DegenerateErgoregionKillingExtension.riemannLow4_skew34
      (toLegMetric4 g) (toLeg4 x) a b c d
  have hnull1 : ∀ u : Vec4,
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * L ρ * u μ * L ν) = 0 := by
    intro u
    have h1 : (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * L ρ * u μ * L ν) =
      -(∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * L ρ * u μ * L ν) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hskew12 α ρ μ ν]
      ring
    linarith
  have hnull2 : ∀ u : Vec4,
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * u ρ * L μ * L ν) = 0 := by
    intro u
    have h1 : (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * u ρ * L μ * L ν) =
      -(∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * u ρ * L μ * L ν) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hskew34 α ρ μ ν]
      ring
    linarith
  have hrew : ∀ v : Vec4,
      (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g x α σ * riemann4 g x σ ρ μ ν * L α * v ρ * v μ * L ν) =
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * v ρ * v μ * L ν) := by
    intro v
    refine Finset.sum_congr rfl fun α _ => ?_
    calc (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            g x α σ * riemann4 g x σ ρ μ ν * L α * v ρ * v μ * L ν)
        = ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            g x α σ * riemann4 g x σ ρ μ ν * L α * v ρ * v μ * L ν :=
            Finset.sum_comm
      _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            Rlow α ρ μ ν * L α * v ρ * v μ * L ν := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            dsimp [Rlow]
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hrew e₁, hrew e₂]
  have htot :
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * e₁ ρ * e₁ μ * L ν) +
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * e₂ ρ * e₂ μ * L ν) =
      ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν := by
    have hsub :
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν) =
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * e₁ ρ * e₁ μ * L ν) +
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * e₂ ρ * e₂ μ * L ν) -
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * L ρ * L_bar μ * L ν) -
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * L_bar ρ * L μ * L ν) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hinv ρ μ]; ring
    rw [hsub, hnull1 L_bar, hnull2 L_bar]
    ring
  rw [htot]
  have hu_det : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian x hx).det_neg)
  have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := by
    intro a b
    have h1 : ((g x)⁻¹)ᵀ = ((g x)ᵀ)⁻¹ := Matrix.transpose_nonsing_inv (g x)
    have h2 : (g x)ᵀ = g x := (hvac.lorentzian x hx).isSymm
    have := congr_fun (congr_fun h1 b) a
    rw [h2] at this
    simpa [Matrix.transpose_apply] using this
  have hinv_g : ∀ μ σ : Fin 4,
      ∑ α : Fin 4, (g x)⁻¹ μ α * g x α σ = if μ = σ then 1 else 0 := by
    intro μ σ
    have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu_det) μ) σ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have htrace_ric : ∀ α ν : Fin 4,
      (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ) = -ricci4 g x α ν := by
    intro α ν
    calc (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ)
        = -(∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow ρ α μ ν * (g x)⁻¹ ρ μ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [hskew12 ρ α μ ν]; ring
      _ = -(∑ μ : Fin 4, ∑ σ : Fin 4,
            (∑ ρ : Fin 4, (g x)⁻¹ μ ρ * g x ρ σ) * riemann4 g x σ α μ ν) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            calc (∑ ρ : Fin 4, Rlow ρ α μ ν * (g x)⁻¹ ρ μ)
                = ∑ ρ : Fin 4, ∑ σ : Fin 4,
                    ((g x)⁻¹ μ ρ * g x ρ σ) * riemann4 g x σ α μ ν := by
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    dsimp [Rlow]
                    rw [hinv_symm ρ μ, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun σ _ => by ring
              _ = ∑ σ : Fin 4, (∑ ρ : Fin 4, (g x)⁻¹ μ ρ * g x ρ σ) * riemann4 g x σ α μ ν := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
      _ = -ricci4 g x α ν := by
            congr 1
            unfold ricci4
            refine Finset.sum_congr rfl fun μ _ => ?_
            simp [hinv_g μ]
  calc (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν)
      = ∑ α : Fin 4, ∑ ν : Fin 4,
          (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ) * L α * L ν := by
          refine Finset.sum_congr rfl fun α _ => ?_
          calc (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                  Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν)
              = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
                  Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν := by
                  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            _ = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
                  Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν :=
                  Finset.sum_comm
            _ = ∑ ν : Fin 4, (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ) * L α * L ν := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ α : Fin 4, ∑ ν : Fin 4, (-ricci4 g x α ν) * L α * L ν := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [htrace_ric α ν]
    _ = 0 := by
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun ν _ => ?_
          rw [hvac.ricci_zero x hx α ν]
          ring


/-! ### 2. Pullback Covariant Acceleration, Asymptotic End Bounds, and Second Variation -/

/-- Coordinate covariant acceleration vector `a^σ + ∑_{α,ν} Γ^σ_{αν}(x) v^α v^ν` on `Vec4`. -/
def covAccelVec4 (g : Sym2Field4) (x v a : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    a σ + ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν

lemma vec4_hasDerivAt_iff_coords {f : ℝ → Vec4} {v : Vec4} {s : ℝ} :
    HasDerivAt f v s ↔ ∀ μ : Fin 4, HasDerivAt (fun u => f u μ) (v μ) s := by
  constructor
  · intro h μ
    exact (vec4CoordCLM μ).hasFDerivAt.comp_hasDerivAt s h
  · intro h
    have hsum : HasDerivAt (fun u => ∑ μ : Fin 4, (f u μ) • basisVec4 μ)
        (∑ μ : Fin 4, (v μ) • basisVec4 μ) s := by
      have hfn : (fun u => ∑ μ : Fin 4, (f u μ) • basisVec4 μ) =
          ∑ μ ∈ (Finset.univ : Finset (Fin 4)), fun u => (f u μ) • basisVec4 μ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun μ _ => (h μ).smul_const (basisVec4 μ)
    have hdecomp : ∀ w : Vec4, (∑ μ : Fin 4, (w μ) • basisVec4 μ) = w := by
      intro w; ext μ
      change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ k : Fin 4, (w k) • basisVec4 k) μ = w μ
      rw [map_sum]; simp [basisVec4_coord_ite]
    have hfn_eq : (fun u => ∑ μ : Fin 4, (f u μ) • basisVec4 μ) = f :=
      funext fun u => hdecomp (f u)
    rw [hfn_eq, hdecomp v] at hsum
    exact hsum

lemma deriv_vec4_coord_eq {f : ℝ → Vec4} {s : ℝ} (hd : DifferentiableAt ℝ f s) (μ : Fin 4) :
    deriv f s μ = deriv (fun u => f u μ) s := by
  exact (((vec4CoordCLM μ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv).symm

lemma fderiv_apply_eq_sum_pderiv4_qh {f : Vec4 → ℝ} {x : Vec4}
    (_hf : DifferentiableAt ℝ f x) (u : Vec4) :
    fderiv ℝ f x u = ∑ μ : Fin 4, u μ * pderiv4 μ f x := by
  have hu_decomp : u = ∑ μ : Fin 4, u μ • basisVec4 μ := by
    ext μ
    change u μ = (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ k : Fin 4, u k • basisVec4 k) μ
    rw [map_sum]; simp [basisVec4_coord_ite]
  conv_lhs => rw [hu_decomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

lemma fderiv_vec4_coord_eq_sum_pderiv4 {Φ : Vec4 → Vec4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (u : Vec4) (m : Fin 4) :
    (fderiv ℝ Φ x u) m = ∑ a : Fin 4, jacobianMat4 Φ x m a * u a := by
  have hm : DifferentiableAt ℝ (fun z => Φ z m) x :=
    (vec4CoordCLM m).differentiableAt.comp x hΦ
  have hcomp : fderiv ℝ (fun z => Φ z m) x = (vec4CoordCLM m).comp (fderiv ℝ Φ x) :=
    ((vec4CoordCLM m).hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  have h1 := congrArg (fun L : Vec4 →L[ℝ] ℝ => L u) hcomp
  dsimp [vec4CoordCLM] at h1
  rw [← h1, fderiv_apply_eq_sum_pderiv4_qh hm u]
  unfold jacobianMat4
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pullbackSym2_4_bilinForm4_eq {Φ : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (u v : Vec4) :
    bilinForm4 (pullbackSym2_4 Φ g x) u v =
      bilinForm4 (g (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) := by
  unfold pullbackSym2_4 bilinForm4
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc (∑ a : Fin 4, ∑ b : Fin 4,
          (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) *
            jacobianMat4 Φ x τ b) * u a * v b)
      = ∑ σ : Fin 4, ∑ τ : Fin 4,
          g (Φ x) σ τ *
            (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
          calc (∑ a : Fin 4, ∑ b : Fin 4,
                  (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) *
                    jacobianMat4 Φ x τ b) * u a * v b)
              = ∑ a : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
                  jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                    (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  calc (∑ b : Fin 4,
                          (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) *
                            jacobianMat4 Φ x τ b) * u a * v b)
                      = ∑ b : Fin 4, ∑ τ : Fin 4,
                          (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) * u a *
                            (jacobianMat4 Φ x τ b * v b) := by
                          refine Finset.sum_congr rfl fun b _ => ?_
                          rw [Finset.sum_mul, Finset.sum_mul]
                          refine Finset.sum_congr rfl fun τ _ => by ring
                    _ = ∑ τ : Fin 4,
                          (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) * u a *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun τ _ => by rw [← Finset.mul_sum]
                    _ = ∑ τ : Fin 4, ∑ σ : Fin 4,
                          jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                          refine Finset.sum_congr rfl fun τ _ => ?_
                          rw [Finset.sum_mul, Finset.sum_mul]
            _ = ∑ σ : Fin 4, ∑ τ : Fin 4,
                  g (Φ x) σ τ *
                    (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
                    (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                  rw [Finset.sum_comm]
                  calc (∑ τ : Fin 4, ∑ a : Fin 4, ∑ σ : Fin 4,
                          jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b))
                      = ∑ τ : Fin 4, ∑ σ : Fin 4,
                          g (Φ x) σ τ *
                            (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                          refine Finset.sum_congr rfl fun τ _ => ?_
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun σ _ => ?_
                          calc (∑ a : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                                  (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b))
                              = ∑ a : Fin 4, (g (Φ x) σ τ * (jacobianMat4 Φ x σ a * u a)) *
                                  (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                                  refine Finset.sum_congr rfl fun a _ => by ring
                            _ = g (Φ x) σ τ * (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
                                  (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                    _ = _ := Finset.sum_comm
    _ = ∑ σ : Fin 4, ∑ τ : Fin 4,
          g (Φ x) σ τ * (fderiv ℝ Φ x u) σ * (fderiv ℝ Φ x v) τ := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          rw [fderiv_vec4_coord_eq_sum_pderiv4 hΦ u σ, fderiv_vec4_coord_eq_sum_pderiv4 hΦ v τ]

/-- Lowered identity for `bilinForm4 (g x) (covAccelVec4 g x v a) w` whenever `(g x)` is
symmetric and invertible. -/
lemma bilinForm4_covAccelVec4_eq {g : Sym2Field4} {x : Vec4}
    (hsym : (g x).IsSymm) (hdet : (g x).det ≠ 0) (v a w : Vec4) :
    bilinForm4 (g x) (covAccelVec4 g x v a) w =
      bilinForm4 (g x) a w +
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 α (fun z => g z ν τ) x * v α * v ν * w τ) -
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => g z α ν) x * v α * v ν * w τ := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hu
  have hsym_entry : ∀ μ ν : Fin 4, g x μ ν = g x ν μ := by
    intro μ ν
    have := congr_fun (congr_fun hsym ν) μ
    simpa [Matrix.transpose_apply] using this
  have hrow : ∀ τ ρ : Fin 4, ∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ = if τ = ρ then 1 else 0 := by
    intro τ ρ
    have h1 := congr_fun (congr_fun hmul τ) ρ
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => by rw [hsym_entry σ τ]
  have hsplit : covAccelVec4 g x v a =
      a + (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (fun σ => ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν) := by
    ext σ; rfl
  rw [hsplit, bilinForm4_add_left_qh]
  let Γv : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    (fun σ => ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν)
  have hΓw : bilinForm4 (g x) Γv w =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        (pderiv4 α (fun z => g z ν τ) x +
         pderiv4 ν (fun z => g z α τ) x -
         pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ := by
    unfold bilinForm4
    calc (∑ σ : Fin 4, ∑ τ : Fin 4, g x σ τ * Γv σ * w τ)
        = ∑ τ : Fin 4, w τ * (∑ σ : Fin 4, g x σ τ * Γv σ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ τ : Fin 4, w τ *
            ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
              (pderiv4 α (fun z => g z ν τ) x +
               pderiv4 ν (fun z => g z α τ) x -
               pderiv4 τ (fun z => g z α ν) x) * v α * v ν) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            congr 1
            have hσ : ∀ σ : Fin 4, Γv σ =
                ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν := fun _ => rfl
            calc (∑ σ : Fin 4, g x σ τ * Γv σ)
                = ∑ σ : Fin 4, ∑ ρ : Fin 4,
                    (g x σ τ * (g x)⁻¹ σ ρ) *
                      ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                        (pderiv4 α (fun z => g z ν ρ) x +
                         pderiv4 ν (fun z => g z α ρ) x -
                         pderiv4 ρ (fun z => g z α ν) x) * v α * v ν) := by
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [hσ σ]
                    unfold christoffel4
                    calc g x σ τ * (∑ α : Fin 4, ∑ ν : Fin 4,
                            ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
                              (pderiv4 α (fun z => g z ν ρ) x +
                               pderiv4 ν (fun z => g z α ρ) x -
                               pderiv4 ρ (fun z => g z α ν) x)) * v α * v ν)
                        = ∑ α : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                            (g x σ τ * (g x)⁻¹ σ ρ) *
                              ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                pderiv4 ν (fun z => g z α ρ) x -
                                pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)) := by
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun α _ => ?_
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun ν _ => ?_
                            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                            refine Finset.sum_congr rfl fun ρ _ => by ring
                      _ = ∑ ρ : Fin 4,
                            (g x σ τ * (g x)⁻¹ σ ρ) *
                              ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                                (pderiv4 α (fun z => g z ν ρ) x +
                                 pderiv4 ν (fun z => g z α ρ) x -
                                 pderiv4 ρ (fun z => g z α ν) x) * v α * v ν) := by
                            rw [Finset.sum_comm]
                            calc (∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
                                    (g x σ τ * (g x)⁻¹ σ ρ) *
                                      ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                        pderiv4 ν (fun z => g z α ρ) x -
                                        pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)))
                                = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4,
                                    (g x σ τ * (g x)⁻¹ σ ρ) *
                                      ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                        pderiv4 ν (fun z => g z α ρ) x -
                                        pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)) := by
                                    refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
                              _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                                    (g x σ τ * (g x)⁻¹ σ ρ) *
                                      ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                        pderiv4 ν (fun z => g z α ρ) x -
                                        pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)) :=
                                    Finset.sum_comm
                              _ = _ := by
                                    refine Finset.sum_congr rfl fun ρ _ => ?_
                                    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
                                    refine Finset.sum_congr rfl fun α _ => ?_
                                    rw [Finset.mul_sum, Finset.mul_sum]
              _ = ∑ ρ : Fin 4, (∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ) *
                    ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                      (pderiv4 α (fun z => g z ν ρ) x +
                       pderiv4 ν (fun z => g z α ρ) x -
                       pderiv4 ρ (fun z => g z α ν) x) * v α * v ν) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
              _ = _ := by simp [hrow τ]
      _ = (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
            (pderiv4 α (fun z => g z ν τ) x +
             pderiv4 ν (fun z => g z α τ) x -
             pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ := by
            calc (∑ τ : Fin 4, w τ *
                    ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                      (pderiv4 α (fun z => g z ν τ) x +
                       pderiv4 ν (fun z => g z α τ) x -
                       pderiv4 τ (fun z => g z α ν) x) * v α * v ν))
                = ∑ τ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                    (1 / 2 : ℝ) *
                      ((pderiv4 α (fun z => g z ν τ) x +
                        pderiv4 ν (fun z => g z α τ) x -
                        pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ) := by
                    refine Finset.sum_congr rfl fun τ _ => ?_
                    rw [← mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by ring
              _ = ∑ α : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
                    (1 / 2 : ℝ) *
                      ((pderiv4 α (fun z => g z ν τ) x +
                        pderiv4 ν (fun z => g z α τ) x -
                        pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ) := Finset.sum_comm
              _ = _ := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by rw [Finset.mul_sum]
  rw [hΓw]
  have hswap :
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 ν (fun z => g z α τ) x * v α * v ν * w τ) =
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 α (fun z => g z ν τ) x * v α * v ν * w τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun τ _ => by ring
  have hexpand :
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        (pderiv4 α (fun z => g z ν τ) x +
         pderiv4 ν (fun z => g z α τ) x -
         pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ) =
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 α (fun z => g z ν τ) x * v α * v ν * w τ) +
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 ν (fun z => g z α τ) x * v α * v ν * w τ) -
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => g z α ν) x * v α * v ν * w τ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hexpand, hswap]
  ring

/-- **Chart-Invariance of Paired Covariant Acceleration (`pullback_covAccel_pair_eq4`)**:
for any local smooth map `Φ` with invertible differential at `z₀ = η u₀` and `Φ z₀ ∈ Ω`, pairing
the covariant acceleration of `η` in `g_pb = pullbackSym2_4 Φ g` against `w` equals pairing the
covariant acceleration of `c = Φ ∘ η` in `g` against `fderiv ℝ Φ z₀ w`. -/
theorem pullback_covAccel_pair_eq4
    {Ω U_pb : Set Vec4} (hΩ : IsOpen Ω) (hU_pb : IsOpen U_pb)
    {Φ : Vec4 → Vec4} (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_pb)
    (hΦ_maps : MapsTo Φ U_pb Ω)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hg_lor : IsLorentzianMetric4 g Ω)
    {η : ℝ → Vec4} {u₀ : ℝ}
    (hη_sm : ContDiffAt ℝ (⊤ : ℕ∞) η u₀)
    (hz₀_mem : η u₀ ∈ U_pb)
    (hJ_det : (jacobianMat4 Φ (η u₀)).det ≠ 0)
    (w : Vec4) :
    let g_pb := pullbackSym2_4 Φ g
    let c := Φ ∘ η
    bilinForm4 (g_pb (η u₀))
      (covAccelVec4 g_pb (η u₀) (deriv η u₀) (deriv (deriv η) u₀)) w =
    bilinForm4 (g (c u₀))
      (covAccelVec4 g (c u₀) (deriv c u₀) (deriv (deriv c) u₀))
      (fderiv ℝ Φ (η u₀) w) := by
  intro g_pb c
  let z₀ := η u₀
  let x₀ := Φ z₀
  have hx₀_mem : x₀ ∈ Ω := hΦ_maps hz₀_mem
  have hpb_symm : (g_pb z₀).IsSymm := by
    ext μ ν
    dsimp [g_pb, pullbackSym2_4]
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    have hgs : ∀ σ τ : Fin 4, g x₀ σ τ = g x₀ τ σ := by
      intro σ τ
      have := congr_fun (congr_fun (hg_lor x₀ hx₀_mem).isSymm τ) σ
      simpa [Matrix.transpose_apply] using this
    calc (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ z₀ σ ν * g x₀ σ τ) * jacobianMat4 Φ z₀ τ μ)
        = ∑ τ : Fin 4, ∑ σ : Fin 4, jacobianMat4 Φ z₀ τ μ * g x₀ τ σ * jacobianMat4 Φ z₀ σ ν := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ τ]; ring
      _ = ∑ σ : Fin 4, ∑ τ : Fin 4, jacobianMat4 Φ z₀ τ μ * g x₀ τ σ * jacobianMat4 Φ z₀ σ ν :=
            Finset.sum_comm
      _ = ∑ σ : Fin 4, (∑ τ : Fin 4, jacobianMat4 Φ z₀ τ μ * g x₀ τ σ) * jacobianMat4 Φ z₀ σ ν := by
            refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
  have hpb_det : (g_pb z₀).det ≠ 0 := by
    dsimp [g_pb, pullbackSym2_4]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ_det (ne_of_lt (hg_lor x₀ hx₀_mem).det_neg)) hJ_det
  have hpb_sm : ∀ μ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => g_pb z μ ν) z₀ := by
    intro μ ν
    dsimp [g_pb, pullbackSym2_4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine ContDiffAt.sum fun τ _ => ?_
    refine ContDiffAt.mul ?_ ?_
    · refine ContDiffAt.sum fun σ _ => ContDiffAt.mul ?_ ?_
      · unfold jacobianMat4 pderiv4
        have hΦσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ z σ) U_pb :=
          (vec4CoordCLM σ).contDiff.comp_contDiffOn hΦ_sm
        have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => Φ z σ)) z₀ :=
          ((hΦσ.contDiffAt (hU_pb.mem_nhds hz₀_mem)).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp z₀ hfd
      · exact ((hg_sm σ τ).contDiffAt (hΩ.mem_nhds hx₀_mem)).comp z₀
          (hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem))
    · unfold jacobianMat4 pderiv4
      have hΦτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ z τ) U_pb :=
        (vec4CoordCLM τ).contDiff.comp_contDiffOn hΦ_sm
      have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => Φ z τ)) z₀ :=
        ((hΦτ.contDiffAt (hU_pb.mem_nhds hz₀_mem)).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).contDiff.contDiffAt.comp z₀ hfd
  -- Differentiate `F₁(u) = bilinForm4 (g_pb (η u)) (deriv η u) w` at `u₀` in both representations
  let v := deriv η u₀
  let a := deriv (deriv η) u₀
  have hc_sm : ContDiffAt ℝ (⊤ : ℕ∞) c u₀ :=
    (hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem)).comp u₀ hη_sm
  let vc := deriv c u₀
  let ac := deriv (deriv c) u₀
  have hη_d1 : HasDerivAt η v u₀ :=
    ((hη_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hη_d2 : HasDerivAt (deriv η) a u₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ η u) (1 : ℝ)) u₀ :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp u₀
        (hη_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv η = fun u => (fderiv ℝ η u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv η) (deriv (deriv η) u₀) u₀
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hc_d1 : HasDerivAt c vc u₀ :=
    ((hc_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hc_d2 : HasDerivAt (deriv c) ac u₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ c u) (1 : ℝ)) u₀ :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp u₀
        (hc_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv c = fun u => (fderiv ℝ c u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv c) (deriv (deriv c) u₀) u₀
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hvc_eq : vc = fderiv ℝ Φ z₀ v := by
    have hΦ_d : DifferentiableAt ℝ Φ z₀ :=
      ((hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    exact ((hΦ_d.hasFDerivAt.comp_hasDerivAt u₀ hη_d1).unique hc_d1).symm
  let F₁ : ℝ → ℝ := fun u => bilinForm4 (g_pb (η u)) (deriv η u) w
  have hF₁_lhs : HasDerivAt F₁
      (bilinForm4 (g_pb z₀) a w +
        ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
          pderiv4 α (fun z => g_pb z ν τ) z₀ * v α * v ν * w τ) u₀ := by
    unfold F₁ bilinForm4
    have hterm : ∀ ν τ : Fin 4,
        HasDerivAt (fun u => g_pb (η u) ν τ * deriv η u ν * w τ)
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ +
            g_pb z₀ ν τ * a ν * w τ) u₀ := by
      intro ν τ
      have hg_d : DifferentiableAt ℝ (fun z => g_pb z ν τ) z₀ :=
        ((hpb_sm ν τ).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hg_u : HasDerivAt (fun u => g_pb (η u) ν τ)
          (∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) u₀ := by
        have h1 := hg_d.hasFDerivAt.comp_hasDerivAt u₀ hη_d1
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d v] at h1
      have hv_u : HasDerivAt (fun u => deriv η u ν) (a ν) u₀ :=
        (vec4_hasDerivAt_iff_coords.mp hη_d2) ν
      exact ((hg_u.mul hv_u).mul_const (w τ)).congr_deriv (by ring)
    have hsum : HasDerivAt (fun u => ∑ ν : Fin 4, ∑ τ : Fin 4, g_pb (η u) ν τ * deriv η u ν * w τ)
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ +
            g_pb z₀ ν τ * a ν * w τ)) u₀ := by
      have hfn : (fun u => ∑ ν : Fin 4, ∑ τ : Fin 4, g_pb (η u) ν τ * deriv η u ν * w τ) =
          ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
            ∑ τ ∈ (Finset.univ : Finset (Fin 4)),
              fun u => g_pb (η u) ν τ * deriv η u ν * w τ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun ν _ => HasDerivAt.sum fun τ _ => hterm ν τ
    refine hsum.congr_deriv ?_
    have hadd2 :
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ +
            g_pb z₀ ν τ * a ν * w τ)) =
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          (∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ) +
        (∑ ν : Fin 4, ∑ τ : Fin 4, g_pb z₀ ν τ * a ν * w τ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_add_distrib
    rw [hadd2, add_comm]
    congr 1
    calc (∑ ν : Fin 4, ∑ τ : Fin 4,
            (∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ)
        = ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4,
            pderiv4 α (fun z => g_pb z ν τ) z₀ * v α * v ν * w τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ ν : Fin 4, ∑ α : Fin 4, ∑ τ : Fin 4,
            pderiv4 α (fun z => g_pb z ν τ) z₀ * v α * v ν * w τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ z₀ := hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem)
  have hΦ_fderiv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) z₀ :=
    hΦ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hΦ_fderiv_d : DifferentiableAt ℝ (fderiv ℝ Φ) z₀ :=
    (hΦ_fderiv_cd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  let dΦw : ℝ → Vec4 := fun u => fderiv ℝ Φ (η u) w
  have hdΦw_d : HasDerivAt dΦw ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) u₀ := by
    have h1 := hΦ_fderiv_d.hasFDerivAt.comp_hasDerivAt u₀ hη_d1
    exact ((ContinuousLinearMap.apply ℝ Vec4 w).hasFDerivAt.comp_hasDerivAt u₀ h1)
  have hF₁_ev : F₁ =ᶠ[𝓝 u₀] fun u => bilinForm4 (g (c u)) (deriv c u) (dΦw u) := by
    have hev_mem : ∀ᶠ u in 𝓝 u₀, η u ∈ U_pb :=
      hη_d1.continuousAt.preimage_mem_nhds (hU_pb.mem_nhds hz₀_mem)
    have hev_ηd : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ η u := by
      filter_upwards [(hη_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).eventually (by simp)] with u hu
      exact hu.differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    filter_upwards [hev_mem, hev_ηd] with u hu_mem hu_d
    have hΦ_du : DifferentiableAt ℝ Φ (η u) :=
      ((hΦ_sm.contDiffAt (hU_pb.mem_nhds hu_mem)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hdc_u : deriv c u = fderiv ℝ Φ (η u) (deriv η u) :=
      (hΦ_du.hasFDerivAt.comp_hasDerivAt u hu_d.hasDerivAt).deriv
    dsimp [F₁, g_pb, dΦw, c]
    rw [pullbackSym2_4_bilinForm4_eq hΦ_du, hdc_u]
  have hF₁_rhs : HasDerivAt F₁
      (bilinForm4 (g x₀) ac (fderiv ℝ Φ z₀ w) +
        (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          pderiv4 β (fun z => g z σ ρ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        bilinForm4 (g x₀) vc ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w)) u₀ := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hF₁_ev
    unfold bilinForm4
    have hterm : ∀ σ ρ : Fin 4,
        HasDerivAt (fun u => g (c u) σ ρ * deriv c u σ * dΦw u ρ)
          (((∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ +
            g x₀ σ ρ * ac σ) * (fderiv ℝ Φ z₀ w) ρ +
            g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ) u₀ := by
      intro σ ρ
      have hg_d : DifferentiableAt ℝ (fun z => g z σ ρ) x₀ :=
        (((hg_sm σ ρ).contDiffAt (hΩ.mem_nhds hx₀_mem)).of_le (by simp)).differentiableAt
          (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hg_u : HasDerivAt (fun u => g (c u) σ ρ)
          (∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) u₀ := by
        have h1 := hg_d.hasFDerivAt.comp_hasDerivAt u₀ hc_d1
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d vc] at h1
      have hvc_u : HasDerivAt (fun u => deriv c u σ) (ac σ) u₀ :=
        (vec4_hasDerivAt_iff_coords.mp hc_d2) σ
      have hdΦ_u : HasDerivAt (fun u => dΦw u ρ) (((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ) u₀ :=
        (vec4_hasDerivAt_iff_coords.mp hdΦw_d) ρ
      exact (hg_u.mul hvc_u).mul hdΦ_u
    have hsum : HasDerivAt (fun u => ∑ σ : Fin 4, ∑ ρ : Fin 4, g (c u) σ ρ * deriv c u σ * dΦw u ρ)
        (∑ σ : Fin 4, ∑ ρ : Fin 4,
          (((∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ +
            g x₀ σ ρ * ac σ) * (fderiv ℝ Φ z₀ w) ρ +
            g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ)) u₀ := by
      have hfn : (fun u => ∑ σ : Fin 4, ∑ ρ : Fin 4, g (c u) σ ρ * deriv c u σ * dΦw u ρ) =
          ∑ σ ∈ (Finset.univ : Finset (Fin 4)),
            ∑ ρ ∈ (Finset.univ : Finset (Fin 4)),
              fun u => g (c u) σ ρ * deriv c u σ * dΦw u ρ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun σ _ => HasDerivAt.sum fun ρ _ => hterm σ ρ
    refine hsum.congr_deriv ?_
    have hsplit1 :
        (∑ σ : Fin 4, ∑ ρ : Fin 4,
          (((∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ +
            g x₀ σ ρ * ac σ) * (fderiv ℝ Φ z₀ w) ρ +
            g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ)) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, g x₀ σ ρ * ac σ * (fderiv ℝ Φ z₀ w) ρ) +
        (∑ σ : Fin 4, ∑ ρ : Fin 4,
          (∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        (∑ σ : Fin 4, ∑ ρ : Fin 4, g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hsplit1]
    congr 1; congr 1
    calc (∑ σ : Fin 4, ∑ ρ : Fin 4,
            (∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ * (fderiv ℝ Φ z₀ w) ρ)
        = ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ β : Fin 4,
            pderiv4 β (fun z => g z σ ρ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ σ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            pderiv4 β (fun z => g z σ ρ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- Differentiate `F₂(t) = (1/2) bilinForm4 (g_pb (z₀ + t • w)) v v` at `t = 0` in both representations
  let F₂ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * bilinForm4 (g_pb (z₀ + t • w)) v v
  have hlin_t : HasDerivAt (fun t : ℝ => z₀ + t • w) w 0 := by
    refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w μ)).const_add (z₀ μ)
  have hF₂_lhs : HasDerivAt F₂
      ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => g_pb z α ν) z₀ * v α * v ν * w τ) 0 := by
    unfold F₂ bilinForm4
    have hterm : ∀ α ν : Fin 4,
        HasDerivAt (fun t : ℝ => g_pb (z₀ + t • w) α ν * v α * v ν)
          ((∑ τ : Fin 4, w τ * pderiv4 τ (fun z => g_pb z α ν) z₀) * v α * v ν) 0 := by
      intro α ν
      have hg_d : DifferentiableAt ℝ (fun z => g_pb z α ν) z₀ :=
        ((hpb_sm α ν).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hg_t : HasDerivAt (fun t : ℝ => g_pb (z₀ + t • w) α ν)
          (∑ τ : Fin 4, w τ * pderiv4 τ (fun z => g_pb z α ν) z₀) 0 := by
        have hz0 : z₀ + (0 : ℝ) • w = z₀ := by simp
        have hat : HasFDerivAt (fun z => g_pb z α ν) (fderiv ℝ (fun z => g_pb z α ν) z₀)
            (z₀ + (0 : ℝ) • w) := by rw [hz0]; exact hg_d.hasFDerivAt
        have h1 := hat.comp_hasDerivAt 0 hlin_t
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d w] at h1
      exact (hg_t.mul_const (v α)).mul_const (v ν)
    have hsum : HasDerivAt (fun t : ℝ => ∑ α : Fin 4, ∑ ν : Fin 4, g_pb (z₀ + t • w) α ν * v α * v ν)
        (∑ α : Fin 4, ∑ ν : Fin 4,
          (∑ τ : Fin 4, w τ * pderiv4 τ (fun z => g_pb z α ν) z₀) * v α * v ν) 0 := by
      have hfn : (fun t : ℝ => ∑ α : Fin 4, ∑ ν : Fin 4, g_pb (z₀ + t • w) α ν * v α * v ν) =
          ∑ α ∈ (Finset.univ : Finset (Fin 4)),
            ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
              fun t => g_pb (z₀ + t • w) α ν * v α * v ν := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun α _ => HasDerivAt.sum fun ν _ => hterm α ν
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => by ring
  let dΦv_t : ℝ → Vec4 := fun t => fderiv ℝ Φ (z₀ + t • w) v
  have hdΦv_d : HasDerivAt dΦv_t ((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) 0 := by
    have hz0 : z₀ + (0 : ℝ) • w = z₀ := by simp
    have hat : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z₀) (z₀ + (0 : ℝ) • w) := by
      rw [hz0]; exact hΦ_fderiv_d.hasFDerivAt
    have h1 := hat.comp_hasDerivAt 0 hlin_t
    exact ((ContinuousLinearMap.apply ℝ Vec4 v).hasFDerivAt.comp_hasDerivAt 0 h1)
  have hΦ_lin_d : HasDerivAt (fun t : ℝ => Φ (z₀ + t • w)) (fderiv ℝ Φ z₀ w) 0 := by
    have hz0 : z₀ + (0 : ℝ) • w = z₀ := by simp
    have hΦ_d : DifferentiableAt ℝ Φ z₀ :=
      (hΦ_cd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hat : HasFDerivAt Φ (fderiv ℝ Φ z₀) (z₀ + (0 : ℝ) • w) := by
      rw [hz0]; exact hΦ_d.hasFDerivAt
    exact hat.comp_hasDerivAt 0 hlin_t
  have hF₂_ev : F₂ =ᶠ[𝓝 (0 : ℝ)]
      fun t => (1 / 2 : ℝ) * bilinForm4 (g (Φ (z₀ + t • w))) (dΦv_t t) (dΦv_t t) := by
    have hz0_U : z₀ + (0 : ℝ) • w ∈ U_pb := by simpa using hz₀_mem
    filter_upwards [hlin_t.continuousAt.preimage_mem_nhds (hU_pb.mem_nhds hz0_U)] with t ht
    have hΦ_dt : DifferentiableAt ℝ Φ (z₀ + t • w) :=
      ((hΦ_sm.contDiffAt (hU_pb.mem_nhds ht)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    dsimp [F₂, g_pb, dΦv_t]
    rw [pullbackSym2_4_bilinForm4_eq hΦ_dt]
  have hF₂_rhs : HasDerivAt F₂
      ((1 / 2 : ℝ) * (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          pderiv4 ρ (fun z => g z β σ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        bilinForm4 (g x₀) vc ((fderiv ℝ (fderiv ℝ Φ) z₀ w) v)) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hF₂_ev
    unfold bilinForm4
    have hdΦv0 : dΦv_t 0 = vc := by
      dsimp [dΦv_t]; rw [zero_smul, add_zero, hvc_eq]
    have hΦ0 : Φ (z₀ + (0 : ℝ) • w) = x₀ := by dsimp [x₀]; rw [zero_smul, add_zero]
    have hterm : ∀ β σ : Fin 4,
        HasDerivAt (fun t : ℝ => g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ)
          ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
            g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
            g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) 0 := by
      intro β σ
      have hg_d : DifferentiableAt ℝ (fun z => g z β σ) x₀ :=
        (((hg_sm β σ).contDiffAt (hΩ.mem_nhds hx₀_mem)).of_le (by simp)).differentiableAt
          (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hat : HasFDerivAt (fun z => g z β σ) (fderiv ℝ (fun z => g z β σ) x₀)
          (Φ (z₀ + (0 : ℝ) • w)) := by rw [hΦ0]; exact hg_d.hasFDerivAt
      have hg_t : HasDerivAt (fun t : ℝ => g (Φ (z₀ + t • w)) β σ)
          (∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) 0 := by
        have h1 := hat.comp_hasDerivAt 0 hΦ_lin_d
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d (fderiv ℝ Φ z₀ w)] at h1
      have hd1 : HasDerivAt (fun t : ℝ => dΦv_t t β) (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) 0 :=
        (vec4_hasDerivAt_iff_coords.mp hdΦv_d) β
      have hd2 : HasDerivAt (fun t : ℝ => dΦv_t t σ) (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ) 0 :=
        (vec4_hasDerivAt_iff_coords.mp hdΦv_d) σ
      have hm := (hg_t.fun_mul hd1).fun_mul hd2
      rw [hΦ0, hdΦv0] at hm
      exact hm.congr_deriv (by ring)
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ β : Fin 4, ∑ σ : Fin 4, g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ)
        (∑ β : Fin 4, ∑ σ : Fin 4,
          ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
            g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
            g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ))) 0 := by
      have hfn : (fun t : ℝ =>
          ∑ β : Fin 4, ∑ σ : Fin 4, g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ) =
          ∑ β ∈ (Finset.univ : Finset (Fin 4)),
            ∑ σ ∈ (Finset.univ : Finset (Fin 4)),
              fun t => g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun β _ => HasDerivAt.sum fun σ _ => hterm β σ
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hsym_x₀ : ∀ β σ : Fin 4, g x₀ β σ = g x₀ σ β := by
      intro β σ
      have := congr_fun (congr_fun (hg_lor x₀ hx₀_mem).isSymm σ) β
      simpa [Matrix.transpose_apply] using this
    have hsym_bil :
        (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ) =
        (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hsym_x₀ σ β]; ring
    have hsplit2 :
        (∑ β : Fin 4, ∑ σ : Fin 4,
          ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
            g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
            g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ))) =
        (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          pderiv4 ρ (fun z => g z β σ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        2 * (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) := by
      have h1 :
          (∑ β : Fin 4, ∑ σ : Fin 4,
            ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
              g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
              g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ))) =
          (∑ β : Fin 4, ∑ σ : Fin 4,
            (∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ) +
          (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ) +
          (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [h1, hsym_bil]
      have h2 :
          (∑ β : Fin 4, ∑ σ : Fin 4,
            (∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ) =
          (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            pderiv4 ρ (fun z => g z β σ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      rw [h2]; ring
    rw [hsplit2]; ring
  -- Symmetry of second Fréchet derivative `(fderiv ℝ (fderiv ℝ Φ) z₀ v) w = (fderiv ℝ (fderiv ℝ Φ) z₀ w) v`
  have hsymm_d2 : (fderiv ℝ (fderiv ℝ Φ) z₀ v) w = (fderiv ℝ (fderiv ℝ Φ) z₀ w) v :=
    (hΦ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt (by simp) v w
  have heq1 := hF₁_lhs.unique hF₁_rhs
  have heq2 := hF₂_lhs.unique hF₂_rhs
  rw [hsymm_d2] at heq1
  have hlhs_cov := bilinForm4_covAccelVec4_eq hpb_symm hpb_det v a w
  have hrhs_cov := bilinForm4_covAccelVec4_eq (hg_lor x₀ hx₀_mem).isSymm
    (ne_of_lt (hg_lor x₀ hx₀_mem).det_neg) vc ac (fderiv ℝ Φ z₀ w)
  change bilinForm4 (g_pb z₀) (covAccelVec4 g_pb z₀ v a) w =
    bilinForm4 (g x₀) (covAccelVec4 g x₀ vc ac) (fderiv ℝ Φ z₀ w)
  rw [hlhs_cov, hrhs_cov]
  linarith [heq1, heq2]

/-! ### 2A2. Asymptotic End Diffeomorphism, Metric/Inverse/Christoffel Bounds & Radial Convexity -/

lemma vec3_coord_sq_le_norm_sq (u : Vec3) (i : Fin 3) : (u i) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hsum : ‖u‖ ^ 2 = ∑ j : Fin 3, (u j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

lemma vec3_abs_coord_le_norm (u : Vec3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have h := Real.sqrt_le_sqrt (vec3_coord_sq_le_norm_sq u i)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg u)] at h

lemma vec3_sum_coord_sq (u : Vec3) : (∑ j : Fin 3, (u j) ^ 2) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma minkowskiMat4_mul_self : minkowskiMat4 * minkowskiMat4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat4, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Max-row bound `|M⁻¹ σ ρ| ≤ 2` for any `4 × 4` invertible matrix within `1 / 1000` entrywise
of `minkowskiMat4 = diag(-1, 1, 1, 1)`. -/
lemma inv_entry_abs_le_two_of_close_minkowski4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0)
    (hclose : ∀ μ ν : Fin 4, |M μ ν - minkowskiMat4 μ ν| ≤ 1 / 1000)
    (σ ρ : Fin 4) :
    |M⁻¹ σ ρ| ≤ 2 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨σ₀, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun τ => |M⁻¹ τ ρ|)
      Finset.univ_nonempty
  have hmul : ∑ τ : Fin 4, M σ₀ τ * M⁻¹ τ ρ = (1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ := by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv M hu) σ₀) ρ
    simpa [Matrix.mul_apply] using this
  have hη_diag : ∑ τ : Fin 4, minkowskiMat4 σ₀ τ * M⁻¹ τ ρ =
      minkowskiMat4 σ₀ σ₀ * M⁻¹ σ₀ ρ := by
    fin_cases σ₀ <;>
      simp [minkowskiMat4, Matrix.diagonal_apply]
  have hη_abs : |minkowskiMat4 σ₀ σ₀| = 1 := by
    fin_cases σ₀ <;> simp [minkowskiMat4]
  have hsplit : minkowskiMat4 σ₀ σ₀ * M⁻¹ σ₀ ρ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ -
        ∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ := by
    have h1 : (∑ τ : Fin 4, M σ₀ τ * M⁻¹ τ ρ) =
        (∑ τ : Fin 4, minkowskiMat4 σ₀ τ * M⁻¹ τ ρ) +
        (∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => by ring
    linarith
  have hone_le : |(1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ| ≤ 1 := by
    by_cases h : σ₀ = ρ <;> simp [Matrix.one_apply, h]
  have hdiff_le :
      |∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| ≤
        (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by
    calc |∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ|
        ≤ ∑ τ : Fin 4, |(M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ : Fin 4, |M σ₀ τ - minkowskiMat4 σ₀ τ| * |M⁻¹ τ ρ| := by
          refine Finset.sum_congr rfl fun τ _ => abs_mul _ _
      _ ≤ ∑ _τ : Fin 4, (1 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by
          refine Finset.sum_le_sum fun τ _ =>
            mul_le_mul (hclose σ₀ τ) (hmax τ (Finset.mem_univ τ))
              (abs_nonneg _) (by norm_num)
      _ = (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by simp; ring
  have hbd0 : |M⁻¹ σ₀ ρ| ≤ 1 + (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by
    have h1 : |M⁻¹ σ₀ ρ| =
        |(1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ -
          ∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| := by
      calc |M⁻¹ σ₀ ρ| = |minkowskiMat4 σ₀ σ₀| * |M⁻¹ σ₀ ρ| := by rw [hη_abs, one_mul]
        _ = |minkowskiMat4 σ₀ σ₀ * M⁻¹ σ₀ ρ| := (abs_mul _ _).symm
        _ = _ := by rw [hsplit]
    have h2 :
        |(1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ -
          ∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| ≤
        1 + (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| :=
      (abs_sub _ _).trans (add_le_add hone_le hdiff_le)
    linarith
  have hle_max : |M⁻¹ σ ρ| ≤ |M⁻¹ σ₀ ρ| := hmax σ (Finset.mem_univ σ)
  linarith

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

/-- Lifted 4D stationary end chart `Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))`. -/
def endMap4 : Vec4 → Vec4 :=
  stationaryEndMap4 S.τ_end S.Φ_end

/-- Inverse 4D stationary end chart `Φ̂_end⁻¹(x) = (x₀ - τ_end(Φ_end⁻¹(π x)), Φ_end⁻¹(π x))`. -/
def endMap4Inv (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)))
    (S.Φ_end_inv (spatialProj4 x))

/-- Pulled-back metric `g_end = Φ̂_end^* g` on `ℝ × exteriorBall3 S.R_end`. -/
def g_end : Sym2Field4 :=
  pullbackSym2_4 S.endMap4 S.g

/-- Far wave-zone radius threshold `R_asymp = max (2 * R_end + 2) (4000 * (C_af + 1))`. -/
def asympRadius : ℝ :=
  max (2 * S.R_end + 2) (4000 * (S.C_af + 1))

lemma asympRadius_gt_R_end : S.R_end < S.asympRadius := by
  have h1 : 2 * S.R_end + 2 ≤ S.asympRadius := le_max_left _ _
  have h2 := S.R_end_pos
  linarith

lemma asympRadius_pos : 0 < S.asympRadius :=
  lt_trans S.R_end_pos S.asympRadius_gt_R_end

lemma spatialProj4_endMap4 (z : Vec4) :
    spatialProj4 (S.endMap4 z) = S.Φ_end (spatialProj4 z) := by
  dsimp [endMap4, stationaryEndMap4]
  exact spatialProj4_spacetimePoint4_e4 _ _

lemma zero_coord_endMap4 (z : Vec4) :
    S.endMap4 z 0 = z 0 + S.τ_end (spatialProj4 z) := rfl

lemma endMap4_stationaryFlow (s : ℝ) (z : Vec4) :
    S.endMap4 (stationaryFlow4 s z) = stationaryFlow4 s (S.endMap4 z) := by
  ext μ
  cases μ using Fin.cases with
  | zero =>
    rw [zero_coord_endMap4, spatialProj4_stationaryFlow4_e4]
    change (z 0 + s * (basisVec4 0 : Vec4) 0) + S.τ_end (spatialProj4 z) =
      S.endMap4 z 0 + s * (basisVec4 0 : Vec4) 0
    rw [zero_coord_endMap4, basisVec4_coord_ite]
    simp only [↓reduceIte, mul_one]; ring
  | succ i =>
    have h1 : S.endMap4 (stationaryFlow4 s z) i.succ =
        S.Φ_end (spatialProj4 (stationaryFlow4 s z)) i := by
      dsimp [endMap4, stationaryEndMap4]
    have h2 : (stationaryFlow4 s (S.endMap4 z)) i.succ = S.endMap4 z i.succ := by
      change S.endMap4 z i.succ + s * (basisVec4 0 : Vec4) i.succ = S.endMap4 z i.succ
      rw [basisVec4_coord_ite]; simp
    have h3 : S.endMap4 z i.succ = S.Φ_end (spatialProj4 z) i := by
      dsimp [endMap4, stationaryEndMap4]
    rw [h1, spatialProj4_stationaryFlow4_e4, h2, h3]

lemma endMap4_spacetimePoint4_eq_flow (t : ℝ) (y : Vec3) :
    S.endMap4 (spacetimePoint4 t y) = stationaryFlow4 t (S.endMap4 (spacetimePoint4 0 y)) := by
  rw [← S.endMap4_stationaryFlow t (spacetimePoint4 0 y), stationaryFlow4_spacetimePoint4_e4,
      zero_add]

lemma endMap4_maps :
    MapsTo S.endMap4 (stationaryCylinder4 (exteriorBall3 S.R_end))
      (stationaryCylinder4 S.Q_end) := by
  intro z hz
  change spatialProj4 (S.endMap4 z) ∈ S.Q_end
  rw [S.spatialProj4_endMap4]
  exact S.Φ_end_maps hz

lemma endMap4_maps_exterior :
    MapsTo S.endMap4 (stationaryCylinder4 (exteriorBall3 S.R_end)) S.exteriorDomain :=
  fun _ hz => S.Q_end_sub_Q (S.endMap4_maps hz)

lemma endMap4Inv_maps :
    MapsTo S.endMap4Inv (stationaryCylinder4 S.Q_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  intro x hx
  change spatialProj4 (S.endMap4Inv x) ∈ exteriorBall3 S.R_end
  dsimp [endMap4Inv]
  rw [spatialProj4_spacetimePoint4_e4]
  exact S.Φ_end_inv_maps hx

lemma endMap4_left_inv {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    S.endMap4Inv (S.endMap4 z) = z := by
  dsimp [endMap4Inv]
  rw [S.spatialProj4_endMap4, S.zero_coord_endMap4, S.Φ_end_left_inv (spatialProj4 z) hz]
  have hsub : z 0 + S.τ_end (spatialProj4 z) - S.τ_end (spatialProj4 z) = z 0 := by ring
  rw [hsub]
  exact spacetimePoint4_spatialProj4_e4 z

lemma endMap4_right_inv {x : Vec4}
    (hx : x ∈ stationaryCylinder4 S.Q_end) :
    S.endMap4 (S.endMap4Inv x) = x := by
  have ht : (S.endMap4Inv x) 0 = x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)) := rfl
  have hsp : spatialProj4 (S.endMap4Inv x) = S.Φ_end_inv (spatialProj4 x) := by
    dsimp [endMap4Inv]; exact spatialProj4_spacetimePoint4_e4 _ _
  change spacetimePoint4 ((S.endMap4Inv x) 0 + S.τ_end (spatialProj4 (S.endMap4Inv x)))
      (S.Φ_end (spatialProj4 (S.endMap4Inv x))) = x
  rw [ht, hsp, S.Φ_end_right_inv (spatialProj4 x) hx]
  have hadd : x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)) +
      S.τ_end (S.Φ_end_inv (spatialProj4 x)) = x 0 := by ring
  rw [hadd]
  exact spacetimePoint4_spatialProj4_e4 x

lemma contDiffOn_endMap4 :
    ContDiffOn ℝ (⊤ : ℕ∞) S.endMap4 (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  have hsp : MapsTo spatialProj4 (stationaryCylinder4 (exteriorBall3 S.R_end))
      (exteriorBall3 S.R_end) := fun _ hz => hz
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0 + S.τ_end (spatialProj4 z))
      (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    (vec4CoordCLM 0).contDiff.contDiffOn.add
      (S.τ_end_smooth.comp contDiff_spatialProj4_e4.contDiffOn hsp)
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => S.Φ_end (spatialProj4 z))
      (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    S.Φ_end_smooth.comp contDiff_spatialProj4_e4.contDiffOn hsp
  exact contDiff_spacetimePoint4_e4.comp_contDiffOn (hτ.prodMk hΦ)

lemma contDiffOn_endMap4Inv :
    ContDiffOn ℝ (⊤ : ℕ∞) S.endMap4Inv (stationaryCylinder4 S.Q_end) := by
  have hsp : MapsTo spatialProj4 (stationaryCylinder4 S.Q_end) S.Q_end := fun _ hx => hx
  have hΦi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.Φ_end_inv (spatialProj4 x))
      (stationaryCylinder4 S.Q_end) :=
    S.Φ_end_inv_smooth.comp contDiff_spatialProj4_e4.contDiffOn hsp
  have hΦi_maps : MapsTo (fun x : Vec4 => S.Φ_end_inv (spatialProj4 x))
      (stationaryCylinder4 S.Q_end) (exteriorBall3 S.R_end) :=
    fun _ hx => S.Φ_end_inv_maps hx
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)))
      (stationaryCylinder4 S.Q_end) :=
    (vec4CoordCLM 0).contDiff.contDiffOn.sub (S.τ_end_smooth.comp hΦi hΦi_maps)
  exact contDiff_spacetimePoint4_e4.comp_contDiffOn (hτ.prodMk hΦi)

lemma fderiv_vec4_coord_eq_jacobianMat4 {f : Vec4 → Vec4} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (u : Vec4) (μ : Fin 4) :
    (fderiv ℝ f z u) μ = ∑ τ : Fin 4, jacobianMat4 f z μ τ * u τ := by
  have hμ : DifferentiableAt ℝ (fun y : Vec4 => f y μ) z :=
    (vec4CoordCLM μ).differentiableAt.comp z hf
  have hc : fderiv ℝ (fun y : Vec4 => f y μ) z u = (fderiv ℝ f z u) μ := by
    change fderiv ℝ ((vec4CoordCLM μ) ∘ f) z u = _
    rw [fderiv_comp z (vec4CoordCLM μ).differentiableAt hf, ContinuousLinearMap.fderiv]
    rfl
  rw [← hc, fderiv_apply_eq_sum_pderiv4_qh hμ u]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold jacobianMat4
  ring

lemma jacobianMat4_endMap4_det_ne_zero {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    (jacobianMat4 S.endMap4 z).det ≠ 0 := by
  have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hV_open : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4_e4 S.Q_end_open
  have hd1 : DifferentiableAt ℝ S.endMap4 z :=
    ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt
      (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hd2 : DifferentiableAt ℝ S.endMap4Inv (S.endMap4 z) :=
    ((S.contDiffOn_endMap4Inv.contDiffAt
      (hV_open.mem_nhds (S.endMap4_maps hz))).of_le (by simp)).differentiableAt
      (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hev : (S.endMap4Inv ∘ S.endMap4) =ᶠ[𝓝 z] (fun w : Vec4 => w) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact S.endMap4_left_inv hw
  have hfd_comp : (fderiv ℝ S.endMap4Inv (S.endMap4 z)).comp (fderiv ℝ S.endMap4 z) =
      ContinuousLinearMap.id ℝ Vec4 := by
    rw [← fderiv_comp z hd2 hd1, hev.fderiv_eq, fderiv_fun_id]
  let A := jacobianMat4 S.endMap4Inv (S.endMap4 z)
  let B := jacobianMat4 S.endMap4 z
  have hAB : A * B = 1 := by
    ext μ ν
    have h1 := congr_arg (fun T : Vec4 →L[ℝ] Vec4 => (T (basisVec4 ν)) μ) hfd_comp
    dsimp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [fderiv_vec4_coord_eq_jacobianMat4 hd2 _ μ] at h1
    have h2 : ∑ σ : Fin 4, A μ σ * (fderiv ℝ S.endMap4 z (basisVec4 ν)) σ =
        ∑ σ : Fin 4, A μ σ * B σ ν := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [fderiv_vec4_coord_eq_jacobianMat4 hd1 (basisVec4 ν) σ]
      have hb : ∑ τ : Fin 4, B σ τ * basisVec4 ν τ = B σ ν := by
        simp [basisVec4_coord_ite]
      rw [hb]
    rw [h2] at h1
    rw [Matrix.mul_apply, h1, basisVec4_coord_ite, Matrix.one_apply]
  intro hdet0
  have hd := congr_arg Matrix.det hAB
  rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

lemma g_end_isSymm {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    (S.g_end z).IsSymm := by
  ext μ ν
  dsimp [g_end, pullbackSym2_4]
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  have hx : S.endMap4 z ∈ stationaryCylinder4 S.Ω₃ :=
    S.exteriorDomain_sub_ambient (S.endMap4_maps_exterior hz)
  have hgs : ∀ σ τ : Fin 4, S.g (S.endMap4 z) σ τ = S.g (S.endMap4 z) τ σ := by
    intro σ τ
    have := congr_fun (congr_fun (S.horizon_data.vacuum.lorentzian _ hx).isSymm τ) σ
    simpa [Matrix.transpose_apply] using this
  calc (∑ τ : Fin 4,
          (∑ σ : Fin 4, jacobianMat4 S.endMap4 z σ ν * S.g (S.endMap4 z) σ τ) *
            jacobianMat4 S.endMap4 z τ μ)
      = ∑ τ : Fin 4, ∑ σ : Fin 4,
          jacobianMat4 S.endMap4 z τ μ * S.g (S.endMap4 z) τ σ * jacobianMat4 S.endMap4 z σ ν := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ τ]; ring
    _ = ∑ σ : Fin 4, ∑ τ : Fin 4,
          jacobianMat4 S.endMap4 z τ μ * S.g (S.endMap4 z) τ σ * jacobianMat4 S.endMap4 z σ ν :=
          Finset.sum_comm
    _ = ∑ σ : Fin 4,
          (∑ τ : Fin 4, jacobianMat4 S.endMap4 z τ μ * S.g (S.endMap4 z) τ σ) *
            jacobianMat4 S.endMap4 z σ ν := by
          refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]

lemma g_end_det_ne_zero {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    (S.g_end z).det ≠ 0 := by
  dsimp [g_end, pullbackSym2_4]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hx : S.endMap4 z ∈ stationaryCylinder4 S.Ω₃ :=
    S.exteriorDomain_sub_ambient (S.endMap4_maps_exterior hz)
  have hJ := S.jacobianMat4_endMap4_det_ne_zero hz
  exact mul_ne_zero
    (mul_ne_zero hJ (ne_of_lt (S.horizon_data.vacuum.lorentzian _ hx).det_neg)) hJ

lemma contDiffOn_g_end (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g_end z μ ν)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hjac : ∀ m a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 S.endMap4 z m a)
        (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
    intro m a
    unfold jacobianMat4 pderiv4
    have hm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.endMap4 z m)
        (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      (vec4CoordCLM m).contDiff.comp_contDiffOn S.contDiffOn_endMap4
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 a)).contDiff.comp_contDiffOn
      (hm.fderiv_of_isOpen hU_open (by simp))
  dsimp [g_end, pullbackSym2_4]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ContDiffOn.sum fun τ _ => ContDiffOn.mul ?_ (hjac τ ν)
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul (hjac σ μ) ?_
  exact (S.horizon_data.vacuum.smooth σ τ).comp S.contDiffOn_endMap4
    (fun _ hz => S.exteriorDomain_sub_ambient (S.endMap4_maps_exterior hz))

lemma g_exterior_stationaryFlow_eq {x : Vec4} (hx : x ∈ S.exteriorDomain) (τ : ℝ) :
    S.g (stationaryFlow4 τ x) = S.g x := by
  have hq : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ hx
  have h1 := S.g_spacetimePoint4_eq hq (x 0 + τ)
  have h2 := S.g_spacetimePoint4_eq hq (x 0)
  have hpt1 : stationaryFlow4 τ x = spacetimePoint4 (x 0 + τ) (spatialProj4 x) := by
    have hfl := stationaryFlow4_spacetimePoint4_e4 τ (x 0) (spatialProj4 x)
    rwa [spacetimePoint4_spatialProj4_e4 x] at hfl
  rw [hpt1, h1, ← h2, spacetimePoint4_spatialProj4_e4 x]

lemma g_end_stationaryFlow_eq (s : ℝ) {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    S.g_end (stationaryFlow4 s z) = S.g_end z := by
  have hjac_shift : jacobianMat4 S.endMap4 (stationaryFlow4 s z) = jacobianMat4 S.endMap4 z := by
    ext m a
    unfold jacobianMat4 pderiv4
    have hfn : (fun w : Vec4 => S.endMap4 w m) ∘ (fun w : Vec4 => stationaryFlow4 s w) =
        fun w : Vec4 => S.endMap4 w m + s * (basisVec4 0 : Vec4) m := by
      funext w
      change S.endMap4 (stationaryFlow4 s w) m = _
      rw [S.endMap4_stationaryFlow]
      rfl
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    have hsz : stationaryFlow4 s z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
      change spatialProj4 (stationaryFlow4 s z) ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_stationaryFlow4_e4]
    have hd_sz : DifferentiableAt ℝ (fun w : Vec4 => S.endMap4 w m) (stationaryFlow4 s z) :=
      ((((vec4CoordCLM m).contDiff.comp_contDiffOn S.contDiffOn_endMap4).contDiffAt
        (hU_open.mem_nhds hsz)).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hd_z : DifferentiableAt ℝ (fun w : Vec4 => S.endMap4 w m) z :=
      ((((vec4CoordCLM m).contDiff.comp_contDiffOn S.contDiffOn_endMap4).contDiffAt
        (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hfl_fderiv : HasFDerivAt (fun w : Vec4 => stationaryFlow4 s w)
        (ContinuousLinearMap.id ℝ Vec4) z := by
      simpa [stationaryFlow4] using (hasFDerivAt_id z).add_const (s • basisVec4 0)
    have h1 := (hd_sz.hasFDerivAt.comp z hfl_fderiv).fderiv
    rw [ContinuousLinearMap.comp_id, hfn] at h1
    have h2 : fderiv ℝ (fun w : Vec4 => S.endMap4 w m + s * (basisVec4 0 : Vec4) m) z =
        fderiv ℝ (fun w : Vec4 => S.endMap4 w m) z :=
      (hd_z.hasFDerivAt.add_const _).fderiv
    rw [h2] at h1
    exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 a)) h1.symm
  have hg_shift : S.g (S.endMap4 (stationaryFlow4 s z)) = S.g (S.endMap4 z) := by
    rw [S.endMap4_stationaryFlow]
    exact S.g_exterior_stationaryFlow_eq (S.endMap4_maps_exterior hz) s
  dsimp [g_end, pullbackSym2_4]
  rw [hjac_shift, hg_shift]

lemma pderiv4_zero_g_end {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) (μ ν : Fin 4) :
    pderiv4 0 (fun w => S.g_end w μ ν) z = 0 := by
  have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hd : DifferentiableAt ℝ (fun w => S.g_end w μ ν) z :=
    (((S.contDiffOn_g_end μ ν).contDiffAt (hU_open.mem_nhds hz)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hlin : HasDerivAt (fun s : ℝ => stationaryFlow4 s z) (basisVec4 0) 0 := by
    refine vec4_hasDerivAt_iff_coords.mpr fun σ => ?_
    simpa [stationaryFlow4] using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 σ)).const_add (z σ)
  have hz0 : stationaryFlow4 0 z = z := by simp [stationaryFlow4]
  have hat : HasFDerivAt (fun w => S.g_end w μ ν)
      (fderiv ℝ (fun w => S.g_end w μ ν) z) (stationaryFlow4 0 z) := by
    rw [hz0]; exact hd.hasFDerivAt
  have hcomp := hat.comp_hasDerivAt 0 hlin
  have hconst : ((fun w => S.g_end w μ ν) ∘ fun s : ℝ => stationaryFlow4 s z) =
      fun _ => S.g_end z μ ν := by
    funext s; exact congr_fun (congr_fun (S.g_end_stationaryFlow_eq s hz) μ) ν
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (S.g_end z μ ν))

/-- Far-zone metric, inverse-metric, and Christoffel bounds on `{z | R / 2 < ‖spatialProj4 z‖}`
for `R ≥ S.asympRadius`. -/
lemma g_end_far_bounds {R : ℝ} (hR : S.asympRadius ≤ R) {z : Vec4}
    (hz : R / 2 < ‖spatialProj4 z‖) :
    let r := ‖spatialProj4 z‖
    z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) ∧
    (∀ μ ν : Fin 4, |S.g_end z μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000) ∧
    (∀ σ ρ : Fin 4, |(S.g_end z)⁻¹ σ ρ| ≤ 2) ∧
    (∀ σ α ν : Fin 4, |christoffel4 S.g_end z σ α ν| ≤ 12 * S.C_af / r ^ 2) := by
  intro r
  have hR_end2 : 2 * S.R_end + 2 ≤ R := (le_max_left _ _).trans hR
  have hR_caf : 4000 * (S.C_af + 1) ≤ R := (le_max_right _ _).trans hR
  have hr_gt_half : R / 2 < r := hz
  have hCaf_pos := S.C_af_pos
  have hr_gt_end : S.R_end < r := by linarith
  have hz_mem : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := hr_gt_end
  have hr_pos : 0 < r := lt_trans S.R_end_pos hr_gt_end
  have hr_ge_2000 : 2000 * S.C_af < r := by linarith
  obtain ⟨hdec0, hdec1, _⟩ := S.asymptotic_flatness_decay z hz_mem
  have hclose2000 : ∀ μ ν : Fin 4, |S.g_end z μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000 := by
    intro μ ν
    calc |S.g_end z μ ν - minkowskiMat4 μ ν|
        ≤ S.C_af / r := hdec0 μ ν
      _ ≤ 1 / 2000 := by
          rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2000)]
          linarith
  have hclose1000 : ∀ μ ν : Fin 4, |S.g_end z μ ν - minkowskiMat4 μ ν| ≤ 1 / 1000 :=
    fun μ ν => (hclose2000 μ ν).trans (by norm_num)
  have hinv : ∀ σ ρ : Fin 4, |(S.g_end z)⁻¹ σ ρ| ≤ 2 :=
    inv_entry_abs_le_two_of_close_minkowski4 (S.g_end_det_ne_zero hz_mem) hclose1000
  have hpderiv_bd : ∀ (α μ ν : Fin 4),
      |pderiv4 α (fun w => S.g_end w μ ν) z| ≤ S.C_af / r ^ 2 := by
    intro α μ ν
    cases α using Fin.cases with
    | zero =>
      rw [S.pderiv4_zero_g_end hz_mem μ ν, abs_zero]
      exact div_nonneg hCaf_pos.le (sq_nonneg r)
    | succ k =>
      exact hdec1 k μ ν
  have hchr : ∀ σ α ν : Fin 4, |christoffel4 S.g_end z σ α ν| ≤ 12 * S.C_af / r ^ 2 := by
    intro σ α ν
    unfold christoffel4
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hsum_bd :
        |∑ ρ : Fin 4, (S.g_end z)⁻¹ σ ρ *
          (pderiv4 α (fun z0 => S.g_end z0 ν ρ) z +
           pderiv4 ν (fun z0 => S.g_end z0 α ρ) z -
           pderiv4 ρ (fun z0 => S.g_end z0 α ν) z)| ≤
          ∑ _ρ : Fin 4, 2 * (3 * (S.C_af / r ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      rw [abs_mul]
      refine mul_le_mul (hinv σ ρ) ?_ (abs_nonneg _) (by norm_num)
      have h1 := hpderiv_bd α ν ρ
      have h2 := hpderiv_bd ν α ρ
      have h3 := hpderiv_bd ρ α ν
      have htri1 :
          |pderiv4 α (fun z0 => S.g_end z0 ν ρ) z +
            pderiv4 ν (fun z0 => S.g_end z0 α ρ) z -
            pderiv4 ρ (fun z0 => S.g_end z0 α ν) z| ≤
          |pderiv4 α (fun z0 => S.g_end z0 ν ρ) z| +
            |pderiv4 ν (fun z0 => S.g_end z0 α ρ) z| +
            |pderiv4 ρ (fun z0 => S.g_end z0 α ν) z| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsimp : (1 / 2 : ℝ) * (∑ _ρ : Fin 4, 2 * (3 * (S.C_af / r ^ 2))) =
        12 * S.C_af / r ^ 2 := by
      simp; ring
    exact hm.trans_eq hsimp
  exact ⟨hz_mem, hclose2000, hinv, hchr⟩

/-- Exact linear stationary shift `S.ϑ (stationaryFlow4 τ x) = S.ϑ x + τ` on `S.exteriorDomain`. -/
lemma temporal_stationaryFlow_eq {x : Vec4} (hx : x ∈ S.exteriorDomain) (τ : ℝ) :
    S.ϑ (stationaryFlow4 τ x) = S.ϑ x + τ := by
  let φ : ℝ → ℝ := fun s => S.ϑ (stationaryFlow4 s x) - s
  have hφ_hd : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hsx : stationaryFlow4 s x ∈ S.exteriorDomain := by
      change spatialProj4 (stationaryFlow4 s x) ∈ S.Q
      rwa [spatialProj4_stationaryFlow4_e4]
    have hϑ_d : DifferentiableAt ℝ S.ϑ (stationaryFlow4 s x) :=
      ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hsx)).of_le
        (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hfl_hd : HasDerivAt (fun u : ℝ => stationaryFlow4 u x) (basisVec4 0) s := by
      refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
      simpa [stationaryFlow4] using
        ((hasDerivAt_id s).mul_const (basisVec4 0 μ)).const_add (x μ)
    have hc := hϑ_d.hasFDerivAt.comp_hasDerivAt s hfl_hd
    rw [← dirDeriv4_eq_fderiv_apply (basisVec4 0)] at hc
    have hrate : dirDeriv4 S.ϑ (stationaryFlow4 s x) (basisVec4 0) = 1 :=
      S.ϑ_stationary_rate (stationaryFlow4 s x) hsx
    rw [hrate] at hc
    exact (hc.sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _ => (hφ_hd s).differentiableAt.differentiableWithinAt)
    (fun s _ => (hφ_hd s).deriv) (mem_univ τ) (mem_univ 0)
  dsimp [φ] at hconst
  have hz0 : stationaryFlow4 0 x = x := by simp [stationaryFlow4]
  rw [hz0, sub_zero] at hconst
  linarith

lemma dirDeriv4_temporal_stationaryFlow_eq {x : Vec4} (hx : x ∈ S.exteriorDomain)
    (τ : ℝ) (u : Vec4) :
    dirDeriv4 S.ϑ (stationaryFlow4 τ x) u = dirDeriv4 S.ϑ x u := by
  have hτx : stationaryFlow4 τ x ∈ S.exteriorDomain := by
    change spatialProj4 (stationaryFlow4 τ x) ∈ S.Q
    rwa [spatialProj4_stationaryFlow4_e4]
  have hd_x : DifferentiableAt ℝ S.ϑ x :=
    ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hx)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hd_τx : DifferentiableAt ℝ S.ϑ (stationaryFlow4 τ x) :=
    ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hτx)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  rw [dirDeriv4_eq_fderiv_apply u, dirDeriv4_eq_fderiv_apply u]
  have hev : (fun y : Vec4 => S.ϑ (stationaryFlow4 τ y)) =ᶠ[𝓝 x] (fun y : Vec4 => S.ϑ y + τ) := by
    filter_upwards [S.isOpen_exteriorDomain.mem_nhds hx] with y hy
    exact S.temporal_stationaryFlow_eq hy τ
  have hfl : HasFDerivAt (fun y : Vec4 => stationaryFlow4 τ y)
      (ContinuousLinearMap.id ℝ Vec4) x := by
    simpa [stationaryFlow4] using (hasFDerivAt_id x).add_const (τ • basisVec4 0)
  have h1 := (hd_τx.hasFDerivAt.comp x hfl).fderiv
  rw [ContinuousLinearMap.comp_id] at h1
  have h2 : fderiv ℝ (S.ϑ ∘ stationaryFlow4 τ) x = fderiv ℝ S.ϑ x := by
    change fderiv ℝ (fun y : Vec4 => S.ϑ (stationaryFlow4 τ y)) x = fderiv ℝ S.ϑ x
    rw [hev.fderiv_eq]
    exact (hd_x.hasFDerivAt.add_const τ).fderiv
  exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) (h1.symm.trans h2)

lemma isFutureCausalPieceOn4_stationaryFlow (τ : ℝ) {a b : ℝ} {c : ℝ → Vec4}
    (hc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain a b c) :
    IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain a b (fun s => stationaryFlow4 τ (c s)) := by
  rcases hc with ⟨hab, hmaps, hsm, hcone⟩
  have hfl_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => stationaryFlow4 τ x) :=
    contDiff_id.add contDiff_const
  refine ⟨hab, ?_, ?_, ?_⟩
  · intro s hs
    change spatialProj4 (stationaryFlow4 τ (c s)) ∈ S.Q
    rw [spatialProj4_stationaryFlow4_e4]
    exact hmaps hs
  · intro s hs
    exact hfl_sm.contDiffAt.comp s (hsm s hs)
  · intro s hs
    have hd : DifferentiableAt ℝ c s :=
      ((hsm s hs).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hfl_fderiv : HasFDerivAt (fun x : Vec4 => stationaryFlow4 τ x)
        (ContinuousLinearMap.id ℝ Vec4) (c s) := by
      simpa [stationaryFlow4] using (hasFDerivAt_id (c s)).add_const (τ • basisVec4 0)
    have hder : deriv (fun u => stationaryFlow4 τ (c u)) s = deriv c s :=
      (hfl_fderiv.comp_hasDerivAt s hd.hasDerivAt).deriv
    rw [hder, S.g_exterior_stationaryFlow_eq (hmaps hs) τ,
        S.dirDeriv4_temporal_stationaryFlow_eq (hmaps hs) τ]
    exact hcone s hs

lemma causalIn4_stationaryFlow (τ : ℝ) {p q : Vec4}
    (hpq : CausalIn4 S.g S.ϑ S.exteriorDomain p q) :
    CausalIn4 S.g S.ϑ S.exteriorDomain (stationaryFlow4 τ p) (stationaryFlow4 τ q) := by
  rcases hpq with ⟨hp, hq, hrel⟩
  have hshift_mem : ∀ x ∈ S.exteriorDomain, stationaryFlow4 τ x ∈ S.exteriorDomain := by
    intro x hx
    change spatialProj4 (stationaryFlow4 τ x) ∈ S.Q
    rwa [spatialProj4_stationaryFlow4_e4]
  refine ⟨hshift_mem p hp, hshift_mem q hq, ?_⟩
  clear hp hq
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y w _ hyw ih =>
    rcases hyw with ⟨a, b, c, hpc, hca, hcb⟩
    refine Relation.ReflTransGen.tail ih ⟨a, b, fun s => stationaryFlow4 τ (c s),
      S.isFutureCausalPieceOn4_stationaryFlow τ hpc, ?_, ?_⟩
    · dsimp; rw [hca]
    · dsimp; rw [hcb]

/-- Same-cone orientation criterion: at `x ∈ S.exteriorDomain`, if `T₀` is future-directed timelike
(`quadForm4 (S.g x) T₀ < 0` and `0 < dirDeriv4 S.ϑ x T₀`) and `v` is causal
(`quadForm4 (S.g x) v ≤ 0`, `v ≠ 0`) with `bilinForm4 (S.g x) T₀ v < 0`, then
`0 < dirDeriv4 S.ϑ x v`. -/
lemma dirDeriv4_temporal_pos_of_causal_pair_neg {x : Vec4} (hx : x ∈ S.exteriorDomain)
    {T₀ v : Vec4} (hT₀_tl : quadForm4 (S.g x) T₀ < 0) (hT₀_fut : 0 < dirDeriv4 S.ϑ x T₀)
    (hv_caus : quadForm4 (S.g x) v ≤ 0) (hv_ne : v ≠ 0)
    (hpair : bilinForm4 (S.g x) T₀ v < 0) :
    0 < dirDeriv4 S.ϑ x v := by
  have hE := S.isOpen_exteriorDomain
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono S.exteriorDomain_sub_ambient
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.horizon_data.vacuum.lorentzian y (S.exteriorDomain_sub_ambient hy)
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T := coreTimeOrientation4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  let xU : OpenSpacetime4 S.exteriorDomain hE := ⟨x, hx⟩
  have hT₀_fc : G.FutureCausalAt (T.field xU) T₀ :=
    ((futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU T₀).mpr ⟨hT₀_tl.le, hT₀_fut⟩).1
  have hdv_ne : dirDeriv4 S.ϑ x v ≠ 0 := by
    intro hdv0
    have horth : bilinForm4 (S.g x) (lorentzGrad4 S.g S.ϑ x) v = 0 := by
      rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor x hx) v, hdv0]
    have hgrad_tl : quadForm4 (S.g x) (lorentzGrad4 S.g S.ϑ x) < 0 := by
      have h1 := bilinForm4_neg_lorentzGrad4_self (ϑ := S.ϑ) (hg_lor x hx)
      have h2 : quadForm4 (S.g x) (lorentzGrad4 S.g S.ϑ x) =
          bilinForm4 (S.g x) (-lorentzGrad4 S.g S.ϑ x) (-lorentzGrad4 S.g S.ϑ x) := by
        unfold quadForm4 bilinForm4
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change S.g x μ ν * lorentzGrad4 S.g S.ϑ x μ * lorentzGrad4 S.g S.ϑ x ν =
          S.g x μ ν * -(lorentzGrad4 S.g S.ϑ x μ) * -(lorentzGrad4 S.g S.ϑ x ν)
        ring
      rw [h2, h1]
      exact S.ϑ_timelike_gradient x hx
    have hsp := spacelike_of_lorentzian_orth_timelike_ci (hg_lor x hx) hgrad_tl horth hv_ne
    linarith
  by_contra hnot_pos
  have hdv_neg : dirDeriv4 S.ϑ x v < 0 := lt_of_le_of_ne (le_of_not_gt hnot_pos) hdv_ne
  have hneg_caus : quadForm4 (S.g x) (-v) ≤ 0 := by
    unfold quadForm4 bilinForm4
    have heq : (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x μ ν * (-v) μ * (-v) ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, S.g x μ ν * v μ * v ν := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      change S.g x μ ν * -(v μ) * -(v ν) = S.g x μ ν * v μ * v ν
      ring
    rw [heq]; exact hv_caus
  have hneg_dv : 0 < dirDeriv4 S.ϑ x (-v) := by
    have : dirDeriv4 S.ϑ x (-v) = -dirDeriv4 S.ϑ x v := by
      unfold dirDeriv4
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => by change (-v μ) * _ = -(v μ * _); ring
    rw [this]; linarith
  obtain ⟨hneg_fc, hneg_ne⟩ :=
    (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU (-v)).mpr ⟨hneg_caus, hneg_dv⟩
  have hT₀_form_tl : G.form xU T₀ T₀ < 0 := by
    change matrixBilinCLM4 (S.g x) T₀ T₀ < 0
    rw [matrixBilinCLM4_apply]; exact hT₀_tl
  have hT₀_orient : G.form xU (T.field xU) T₀ < 0 := by
    change matrixBilinCLM4 (S.g x) (-lorentzGrad4 S.g S.ϑ x) T₀ < 0
    rw [matrixBilinCLM4_apply, bilinForm4_neg_left,
        bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor x hx) T₀]
    linarith
  have hpair_lt : G.form xU T₀ (-v) < 0 :=
    G.pair_neg_of_future (T.timelike xU) hT₀_form_tl hT₀_orient hneg_fc hneg_ne
  have hform_eq : G.form xU T₀ (-v) = -bilinForm4 (S.g x) T₀ v := by
    change matrixBilinCLM4 (S.g x) T₀ (-v) = -bilinForm4 (S.g x) T₀ v
    rw [matrixBilinCLM4_apply, bilinForm4_symm_of_isSymm (hg_lor x hx).isSymm,
        bilinForm4_neg_left, bilinForm4_symm_of_isSymm (hg_lor x hx).isSymm]
  rw [hform_eq] at hpair_lt
  linarith

/-- For every `R ≥ S.asympRadius` and every `q₀ ∈ S.Q`, `(0, q₀)` lies simultaneously to the
future and to the past inside `S.exteriorDomain` of points on `S.endMap4({t} × S²_R)`. -/
lemma exists_sphere_causal_flight {R : ℝ} (hR : S.asympRadius ≤ R)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.Q) :
    ∃ (y₁ y₂ : Vec3) (t₁ t₂ : ℝ),
      ‖y₁‖ = R ∧ ‖y₂‖ = R ∧
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (S.endMap4 (spacetimePoint4 t₁ y₁)) (spacetimePoint4 0 q₀) ∧
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (spacetimePoint4 0 q₀) (S.endMap4 (spacetimePoint4 t₂ y₂)) := by
  have hR_gt : S.R_end < R := lt_of_lt_of_le S.asympRadius_gt_R_end hR
  have hR_pos : 0 < R := lt_trans S.R_end_pos hR_gt
  have hp₀ : spacetimePoint4 0 q₀ ∈ S.exteriorDomain := by
    change spatialProj4 (spacetimePoint4 0 q₀) ∈ S.Q
    rwa [spatialProj4_spacetimePoint4_e4]
  obtain ⟨a, ha_im, b, hb_im, ha_p, hp_b⟩ := S.exterior_in_doc R hR_gt (spacetimePoint4 0 q₀) hp₀
  rcases ha_im with ⟨y_a, hy_a_R, hy_a_eq⟩
  rcases hb_im with ⟨y_b, hy_b_R, hy_b_eq⟩
  have hy_a_end : y_a ∈ exteriorBall3 S.R_end := lt_trans hR_gt hy_a_R
  have hy_b_end : y_b ∈ exteriorBall3 S.R_end := lt_trans hR_gt hy_b_R
  have ha_Qend : a ∈ stationaryCylinder4 S.Q_end := by
    change spatialProj4 a ∈ S.Q_end
    rw [← hy_a_eq]; exact S.Φ_end_maps hy_a_end
  have hb_Qend : b ∈ stationaryCylinder4 S.Q_end := by
    change spatialProj4 b ∈ S.Q_end
    rw [← hy_b_eq]; exact S.Φ_end_maps hy_b_end
  have hya_inv : S.Φ_end_inv (spatialProj4 a) = y_a := by
    rw [← hy_a_eq]; exact S.Φ_end_left_inv y_a hy_a_end
  have hyb_inv : S.Φ_end_inv (spatialProj4 b) = y_b := by
    rw [← hy_b_eq]; exact S.Φ_end_left_inv y_b hy_b_end
  let t_a : ℝ := a 0 - S.τ_end y_a
  let t_b : ℝ := b 0 - S.τ_end y_b
  have ha_repr : S.endMap4 (spacetimePoint4 t_a y_a) = a := by
    have : spacetimePoint4 t_a y_a = S.endMap4Inv a := by
      dsimp [t_a, endMap4Inv]; rw [hya_inv]
    rw [this]; exact S.endMap4_right_inv ha_Qend
  have hb_repr : S.endMap4 (spacetimePoint4 t_b y_b) = b := by
    have : spacetimePoint4 t_b y_b = S.endMap4Inv b := by
      dsimp [t_b, endMap4Inv]; rw [hyb_inv]
    rw [this]; exact S.endMap4_right_inv hb_Qend
  have hya_norm_pos : 0 < ‖y_a‖ := lt_trans hR_pos hy_a_R
  have hyb_norm_pos : 0 < ‖y_b‖ := lt_trans hR_pos hy_b_R
  let y₁ : Vec3 := (R / ‖y_a‖) • y_a
  let y₂ : Vec3 := (R / ‖y_b‖) • y_b
  have hy₁_norm : ‖y₁‖ = R := by
    dsimp [y₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hya_norm_pos),
        div_mul_cancel₀ R (ne_of_gt hya_norm_pos)]
  have hy₂_norm : ‖y₂‖ = R := by
    dsimp [y₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hyb_norm_pos),
        div_mul_cancel₀ R (ne_of_gt hyb_norm_pos)]
  let Δ_a : ℝ := ‖y_a‖ - R
  have hΔ_a_pos : 0 < Δ_a := sub_pos.mpr hy_a_R
  let t₁ : ℝ := t_a - 2 * Δ_a
  let z_in : ℝ → Vec4 := fun s =>
    spacetimePoint4 (t₁ + 2 * Δ_a * s) (((1 - s) * (R / ‖y_a‖) + s) • y_a)
  let c_in : ℝ → Vec4 := S.endMap4 ∘ z_in
  have hwave_cone : ∀ {z : Vec4} {v_z : Vec4} {Δ : ℝ},
      R ≤ ‖spatialProj4 z‖ → 0 < Δ →
      v_z 0 = 2 * Δ → ‖spatialProj4 v_z‖ = Δ →
      quadForm4 (S.g (S.endMap4 z)) (fderiv ℝ S.endMap4 z v_z) ≤ 0 ∧
      0 < dirDeriv4 S.ϑ (S.endMap4 z) (fderiv ℝ S.endMap4 z v_z) := by
    intro z v_z Δ hz_R hΔ_pos hv0 hv_sp
    have hz_half : R / 2 < ‖spatialProj4 z‖ := by linarith
    obtain ⟨hz_mem, hclose, _, _⟩ := S.g_end_far_bounds hR hz_half
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    have hd_end : DifferentiableAt ℝ S.endMap4 z :=
      ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).of_le
        (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hv_coord : ∀ i : Fin 3, |v_z i.succ| ≤ Δ := by
      intro i
      have hi : |spatialProj4 v_z i| ≤ ‖spatialProj4 v_z‖ :=
        vec3_abs_coord_le_norm (spatialProj4 v_z) i
      rw [hv_sp] at hi
      simpa [spatialProj4] using hi
    have hv_all : ∀ μ : Fin 4, |v_z μ| ≤ 2 * Δ := by
      intro μ
      cases μ using Fin.cases with
      | zero => rw [hv0, abs_of_pos (by positivity)]
      | succ i => exact (hv_coord i).trans (by linarith)
    have hv_sp_sq : ∑ i : Fin 3, (v_z i.succ) ^ 2 = Δ ^ 2 := by
      have h1 := vec3_sum_coord_sq (spatialProj4 v_z)
      rw [hv_sp] at h1
      simpa [spatialProj4] using h1
    have hη_quad : quadForm4 minkowskiMat4 v_z = -3 * Δ ^ 2 := by
      unfold quadForm4 bilinForm4
      simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h3 : (v_z 1) ^ 2 + (v_z 2) ^ 2 + (v_z 3) ^ 2 = Δ ^ 2 := by
        simpa [Fin.sum_univ_three] using hv_sp_sq
      nlinarith [hv0, h3]
    have hquad_diff :
        |quadForm4 (S.g_end z) v_z - quadForm4 minkowskiMat4 v_z| ≤
          (16 / 2000 : ℝ) * (2 * Δ) ^ 2 := by
      unfold quadForm4 bilinForm4
      have hsub :
          (∑ μ : Fin 4, ∑ ν : Fin 4, S.g_end z μ ν * v_z μ * v_z ν) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiMat4 μ ν * v_z μ * v_z ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v_z μ * v_z ν := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hsub]
      calc |∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v_z μ * v_z ν|
          ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
              |(S.g_end z μ ν - minkowskiMat4 μ ν) * v_z μ * v_z ν| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (1 / 2000 : ℝ) * (2 * Δ) * (2 * Δ) := by
            refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul (hclose μ ν) (hv_all μ) (abs_nonneg _) (by norm_num))
              (hv_all ν) (abs_nonneg _) (by positivity)
        _ = (16 / 2000 : ℝ) * (2 * Δ) ^ 2 := by simp; ring
    have hquad_neg : quadForm4 (S.g (S.endMap4 z)) (fderiv ℝ S.endMap4 z v_z) < 0 := by
      unfold quadForm4
      rw [← pullbackSym2_4_bilinForm4_eq hd_end]
      change quadForm4 (S.g_end z) v_z < 0
      have h1 := (abs_le.mp hquad_diff).2
      have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
      nlinarith
    have hT0_eq : fderiv ℝ S.endMap4 z (basisVec4 0) = basisVec4 0 := by
      have hlin : HasDerivAt (fun s : ℝ => stationaryFlow4 s z) (basisVec4 0) 0 := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        simpa [stationaryFlow4] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add (z μ)
      have hz0 : stationaryFlow4 0 z = z := by simp [stationaryFlow4]
      have hat : HasFDerivAt S.endMap4 (fderiv ℝ S.endMap4 z) (stationaryFlow4 0 z) := by
        rw [hz0]; exact hd_end.hasFDerivAt
      have hc1 := hat.comp_hasDerivAt 0 hlin
      have hfn : (S.endMap4 ∘ fun s : ℝ => stationaryFlow4 s z) =
          fun s : ℝ => stationaryFlow4 s (S.endMap4 z) := by
        funext s; exact S.endMap4_stationaryFlow s z
      rw [hfn] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => stationaryFlow4 s (S.endMap4 z)) (basisVec4 0) 0 := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        simpa [stationaryFlow4] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add ((S.endMap4 z) μ)
      exact hc1.unique hc2
    have hT0_tl : quadForm4 (S.g (S.endMap4 z)) (basisVec4 0) < 0 := by
      unfold quadForm4
      rw [← hT0_eq, ← pullbackSym2_4_bilinForm4_eq hd_end]
      change bilinForm4 (S.g_end z) (basisVec4 0) (basisVec4 0) < 0
      have h00 : bilinForm4 (S.g_end z) (basisVec4 0) (basisVec4 0) = S.g_end z 0 0 := by
        unfold bilinForm4; simp [basisVec4_coord_ite]
      rw [h00]
      have hc00 := (abs_le.mp (hclose 0 0)).2
      have hη00 : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
      linarith
    have hpair_neg : bilinForm4 (S.g (S.endMap4 z)) (basisVec4 0) (fderiv ℝ S.endMap4 z v_z) < 0 := by
      conv_lhs => rw [← hT0_eq]
      rw [← pullbackSym2_4_bilinForm4_eq hd_end]
      change bilinForm4 (S.g_end z) (basisVec4 0) v_z < 0
      have hb0 : bilinForm4 (S.g_end z) (basisVec4 0) v_z =
          ∑ ν : Fin 4, S.g_end z 0 ν * v_z ν := by
        unfold bilinForm4; simp [basisVec4_coord_ite]
      rw [hb0]
      have hdiff0 :
          |(∑ ν : Fin 4, S.g_end z 0 ν * v_z ν) - (-2 * Δ)| ≤
            (4 / 2000 : ℝ) * (2 * Δ) := by
        have hη0 : ∑ ν : Fin 4, minkowskiMat4 0 ν * v_z ν = -2 * Δ := by
          simp [minkowskiMat4, Matrix.diagonal_apply, hv0]
        have hsub0 :
            (∑ ν : Fin 4, S.g_end z 0 ν * v_z ν) - (∑ ν : Fin 4, minkowskiMat4 0 ν * v_z ν) =
              ∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v_z ν := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ν _ => by ring
        rw [← hη0, hsub0]
        calc |∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v_z ν|
            ≤ ∑ ν : Fin 4, |(S.g_end z 0 ν - minkowskiMat4 0 ν) * v_z ν| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ν : Fin 4, (1 / 2000 : ℝ) * (2 * Δ) := by
              refine Finset.sum_le_sum fun ν _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hclose 0 ν) (hv_all ν) (abs_nonneg _) (by norm_num)
          _ = (4 / 2000 : ℝ) * (2 * Δ) := by simp; ring
      linarith [(abs_le.mp hdiff0).2]
    have hv_ne : fderiv ℝ S.endMap4 z v_z ≠ 0 := by
      intro h0; rw [h0] at hquad_neg
      unfold quadForm4 bilinForm4 at hquad_neg; simp at hquad_neg
    have hT0_fut : 0 < dirDeriv4 S.ϑ (S.endMap4 z) (basisVec4 0) := by
      have hr := S.ϑ_stationary_rate (S.endMap4 z) (S.endMap4_maps_exterior hz_mem)
      change dirDeriv4 S.ϑ (S.endMap4 z) (basisVec4 0) = 1 at hr
      linarith
    refine ⟨hquad_neg.le, ?_⟩
    exact S.dirDeriv4_temporal_pos_of_causal_pair_neg (S.endMap4_maps_exterior hz_mem)
      hT0_tl hT0_fut hquad_neg.le hv_ne hpair_neg
  have hz_in_R : ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖spatialProj4 (z_in s)‖ := by
    intro s hs
    dsimp [z_in]
    rw [spatialProj4_spacetimePoint4_e4]
    have hcoeff_pos : 0 < (1 - s) * (R / ‖y_a‖) + s := by
      have h1 : 0 ≤ (1 - s) * (R / ‖y_a‖) :=
        mul_nonneg (sub_nonneg.mpr hs.2) (div_nonneg hR_pos.le hya_norm_pos.le)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp; exact div_pos hR_pos hya_norm_pos
      · linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos]
    calc R = (1 - s) * R + s * R := by ring
      _ ≤ (1 - s) * R + s * ‖y_a‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hy_a_R.le hs.1)
      _ = ((1 - s) * (R / ‖y_a‖) + s) * ‖y_a‖ := by
          field_simp [ne_of_gt hya_norm_pos]
  have hz_in_sm : ContDiff ℝ (⊤ : ℕ∞) z_in := by
    have ht_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => t₁ + 2 * Δ_a * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ((1 - s) * (R / ‖y_a‖) + s) • y_a) :=
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add contDiff_id).smul contDiff_const
    exact contDiff_spacetimePoint4_e4.comp (ht_sm.prodMk hy_sm)
  have hc_in_piece : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_in := by
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · intro s hs
      exact S.endMap4_maps_exterior (lt_of_lt_of_le hR_gt (hz_in_R s hs))
    · intro s hs
      have hz_mem : z_in s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_in_R s hs)
      exact (S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).comp s hz_in_sm.contDiffAt
    · intro s hs
      have hz_mem : z_in s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_in_R s hs)
      have hd_end : DifferentiableAt ℝ S.endMap4 (z_in s) :=
        ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).of_le
          (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      let v_in : Vec4 := spacetimePoint4 (2 * Δ_a) ((1 - R / ‖y_a‖) • y_a)
      have hz_hd : HasDerivAt z_in v_in s := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        cases μ using Fin.cases with
        | zero =>
          change HasDerivAt (fun u : ℝ => t₁ + 2 * Δ_a * u) (2 * Δ_a) s
          simpa using ((hasDerivAt_id s).const_mul (2 * Δ_a)).const_add t₁
        | succ i =>
          change HasDerivAt (fun u : ℝ => ((1 - u) * (R / ‖y_a‖) + u) * y_a i)
            ((1 - R / ‖y_a‖) * y_a i) s
          have h1 : HasDerivAt (fun u : ℝ => ((1 - u) * (R / ‖y_a‖) + u) * y_a i)
              (((0 - 1) * (R / ‖y_a‖) + 1) * y_a i) s :=
            ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const
              (R / ‖y_a‖)).add (hasDerivAt_id s)).mul_const (y_a i)
          exact h1.congr_deriv (by ring)
      have hder_c : deriv c_in s = fderiv ℝ S.endMap4 (z_in s) v_in :=
        (hd_end.hasFDerivAt.comp_hasDerivAt s hz_hd).deriv
      rw [hder_c]
      have hv0 : v_in 0 = 2 * Δ_a := spacetimePoint4_zero_coord_e4 _ _
      have hv_sp : ‖spatialProj4 v_in‖ = Δ_a := by
        dsimp [v_in]
        rw [spatialProj4_spacetimePoint4_e4, norm_smul, Real.norm_eq_abs]
        have hpos_c : 0 < 1 - R / ‖y_a‖ := by
          rw [sub_pos, div_lt_one hya_norm_pos]; exact hy_a_R
        rw [abs_of_pos hpos_c]
        dsimp [Δ_a]
        field_simp [ne_of_gt hya_norm_pos]
      exact hwave_cone (hz_in_R s hs) hΔ_a_pos hv0 hv_sp
  have hc_in_0 : c_in 0 = S.endMap4 (spacetimePoint4 t₁ y₁) := by
    dsimp [c_in, z_in, y₁]; congr 2 <;> simp
  have hc_in_1 : c_in 1 = a := by
    have hz1 : z_in 1 = spacetimePoint4 t_a y_a := by
      dsimp [z_in, t₁]; congr 1; · ring
      · simp
    dsimp [c_in]; rw [hz1, ha_repr]
  let Δ_b : ℝ := ‖y_b‖ - R
  have hΔ_b_pos : 0 < Δ_b := sub_pos.mpr hy_b_R
  let t₂ : ℝ := t_b + 2 * Δ_b
  let z_out : ℝ → Vec4 := fun s =>
    spacetimePoint4 (t_b + 2 * Δ_b * s) (((1 - s) + s * (R / ‖y_b‖)) • y_b)
  let c_out : ℝ → Vec4 := S.endMap4 ∘ z_out
  have hz_out_R : ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖spatialProj4 (z_out s)‖ := by
    intro s hs
    dsimp [z_out]
    rw [spatialProj4_spacetimePoint4_e4]
    have hcoeff_pos : 0 < (1 - s) + s * (R / ‖y_b‖) := by
      have h2 : 0 ≤ s * (R / ‖y_b‖) :=
        mul_nonneg hs.1 (div_nonneg hR_pos.le hyb_norm_pos.le)
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · simp; exact div_pos hR_pos hyb_norm_pos
      · linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos]
    calc R = (1 - s) * R + s * R := by ring
      _ ≤ (1 - s) * ‖y_b‖ + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left hy_b_R.le (sub_nonneg.mpr hs.2)) le_rfl
      _ = ((1 - s) + s * (R / ‖y_b‖)) * ‖y_b‖ := by
          field_simp [ne_of_gt hyb_norm_pos]
  have hz_out_sm : ContDiff ℝ (⊤ : ℕ∞) z_out := by
    have ht_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => t_b + 2 * Δ_b * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ((1 - s) + s * (R / ‖y_b‖)) • y_b) :=
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)).smul contDiff_const
    exact contDiff_spacetimePoint4_e4.comp (ht_sm.prodMk hy_sm)
  have hc_out_piece : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_out := by
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · intro s hs
      exact S.endMap4_maps_exterior (lt_of_lt_of_le hR_gt (hz_out_R s hs))
    · intro s hs
      have hz_mem : z_out s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_out_R s hs)
      exact (S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).comp s hz_out_sm.contDiffAt
    · intro s hs
      have hz_mem : z_out s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_out_R s hs)
      have hd_end : DifferentiableAt ℝ S.endMap4 (z_out s) :=
        ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).of_le
          (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      let v_out : Vec4 := spacetimePoint4 (2 * Δ_b) ((R / ‖y_b‖ - 1) • y_b)
      have hz_hd : HasDerivAt z_out v_out s := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        cases μ using Fin.cases with
        | zero =>
          change HasDerivAt (fun u : ℝ => t_b + 2 * Δ_b * u) (2 * Δ_b) s
          simpa using ((hasDerivAt_id s).const_mul (2 * Δ_b)).const_add t_b
        | succ i =>
          change HasDerivAt (fun u : ℝ => ((1 - u) + u * (R / ‖y_b‖)) * y_b i)
            ((R / ‖y_b‖ - 1) * y_b i) s
          have h1 : HasDerivAt (fun u : ℝ => ((1 - u) + u * (R / ‖y_b‖)) * y_b i)
              (((0 - 1) + 1 * (R / ‖y_b‖)) * y_b i) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
              ((hasDerivAt_id s).mul_const (R / ‖y_b‖))).mul_const (y_b i)
          exact h1.congr_deriv (by ring)
      have hder_c : deriv c_out s = fderiv ℝ S.endMap4 (z_out s) v_out :=
        (hd_end.hasFDerivAt.comp_hasDerivAt s hz_hd).deriv
      rw [hder_c]
      have hv0 : v_out 0 = 2 * Δ_b := spacetimePoint4_zero_coord_e4 _ _
      have hv_sp : ‖spatialProj4 v_out‖ = Δ_b := by
        dsimp [v_out]
        rw [spatialProj4_spacetimePoint4_e4, norm_smul, Real.norm_eq_abs]
        have hneg_c : R / ‖y_b‖ - 1 < 0 := by
          rw [sub_neg, div_lt_one hyb_norm_pos]; exact hy_b_R
        rw [abs_of_neg hneg_c]
        dsimp [Δ_b]
        field_simp [ne_of_gt hyb_norm_pos]; ring
      exact hwave_cone (hz_out_R s hs) hΔ_b_pos hv0 hv_sp
  have hc_out_0 : c_out 0 = b := by
    have hz0 : z_out 0 = spacetimePoint4 t_b y_b := by
      dsimp [z_out]; congr 1 <;> simp
    dsimp [c_out]; rw [hz0, hb_repr]
  have hc_out_1 : c_out 1 = S.endMap4 (spacetimePoint4 t₂ y₂) := by
    dsimp [c_out, z_out, t₂, y₂]; congr 2; · ring
    · simp
  have h1_mem : S.endMap4 (spacetimePoint4 t₁ y₁) ∈ S.exteriorDomain := by
    rw [← hc_in_0]; exact hc_in_piece.2.1 ⟨le_rfl, zero_le_one⟩
  have h2_mem : S.endMap4 (spacetimePoint4 t₂ y₂) ∈ S.exteriorDomain := by
    rw [← hc_out_1]; exact hc_out_piece.2.1 ⟨zero_le_one, le_rfl⟩
  refine ⟨y₁, y₂, t₁, t₂, hy₁_norm, hy₂_norm, ?_, ?_⟩
  · exact ⟨h1_mem, hp₀,
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨0, 1, c_in, hc_in_piece, hc_in_0, hc_in_1⟩)
        ha_p.2.2⟩
  · exact ⟨hp₀, h2_mem,
      Relation.ReflTransGen.trans hp_b.2.2
        (Relation.ReflTransGen.single ⟨0, 1, c_out, hc_out_piece, hc_out_0, hc_out_1⟩)⟩

/-- **Stationary Killing Energy Conservation (`killing_energy_const_along_geodesic`)**:
along any smooth affine geodesic `γ` in `S.exteriorDomain`, the stationary Killing energy
`bilinForm4 (S.g (γ s)) (deriv γ s) (basisVec4 0)` has zero derivative everywhere. -/
lemma hasDerivAt_killing_energy_zero_along_geodesic
    {γ : ℝ → Vec4} {s₀ : ℝ}
    (hγ_sm : ContDiffAt ℝ (⊤ : ℕ∞) γ s₀)
    (hγ_mem : γ s₀ ∈ S.exteriorDomain)
    (hgeod : covAccelVec4 S.g (γ s₀) (deriv γ s₀) (deriv (deriv γ) s₀) = 0) :
    HasDerivAt (fun s => bilinForm4 (S.g (γ s)) (deriv γ s) (basisVec4 0)) 0 s₀ := by
  have hx_amb : γ s₀ ∈ stationaryCylinder4 S.Ω₃ := S.exteriorDomain_sub_ambient hγ_mem
  have hlor := S.horizon_data.vacuum.lorentzian (γ s₀) hx_amb
  let v := deriv γ s₀
  let a := deriv (deriv γ) s₀
  have hγ_d1 : HasDerivAt γ v s₀ :=
    ((hγ_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hγ_d2 : HasDerivAt (deriv γ) a s₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ γ u) (1 : ℝ)) s₀ :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp s₀
        (hγ_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv γ = fun u => (fderiv ℝ γ u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv γ) (deriv (deriv γ) s₀) s₀
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  unfold bilinForm4
  have hterm : ∀ ν τ : Fin 4,
      HasDerivAt (fun s => S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ)
        ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
          (basisVec4 0 : Vec4) τ +
          S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ) s₀ := by
    intro ν τ
    have hg_d : DifferentiableAt ℝ (fun z => S.g z ν τ) (γ s₀) :=
      (((S.horizon_data.vacuum.smooth ν τ).contDiffAt
        ((isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds hx_amb)).of_le
        (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hg_s : HasDerivAt (fun s => S.g (γ s) ν τ)
        (∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) s₀ := by
      have h1 := hg_d.hasFDerivAt.comp_hasDerivAt s₀ hγ_d1
      rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d v] at h1
    have hv_s : HasDerivAt (fun s => deriv γ s ν) (a ν) s₀ :=
      (vec4_hasDerivAt_iff_coords.mp hγ_d2) ν
    exact ((hg_s.mul hv_s).mul_const ((basisVec4 0 : Vec4) τ)).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun s => ∑ ν : Fin 4, ∑ τ : Fin 4, S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ)
      (∑ ν : Fin 4, ∑ τ : Fin 4,
        ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
          (basisVec4 0 : Vec4) τ +
          S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ)) s₀ := by
    have hfn : (fun s => ∑ ν : Fin 4, ∑ τ : Fin 4,
        S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ) =
        ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
          ∑ τ ∈ (Finset.univ : Finset (Fin 4)),
            fun s => S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ := by
      funext s; simp only [Finset.sum_apply]
    rw [hfn]
    exact HasDerivAt.sum fun ν _ => HasDerivAt.sum fun τ _ => hterm ν τ
  refine hsum.congr_deriv ?_
  have hcov := bilinForm4_covAccelVec4_eq hlor.isSymm (ne_of_lt hlor.det_neg) v a (basisVec4 0)
  change bilinForm4 (S.g (γ s₀)) (covAccelVec4 S.g (γ s₀) v a) (basisVec4 0) = _ at hcov
  rw [hgeod] at hcov
  have hlhs0 : bilinForm4 (S.g (γ s₀)) 0 (basisVec4 0) = 0 := by
    unfold bilinForm4; simp
  rw [hlhs0] at hcov
  have hzero_term :
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => S.g z α ν) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ) = 0 := by
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun ν _ =>
      Finset.sum_eq_zero fun τ _ => ?_
    cases τ using Fin.cases with
    | zero =>
      rw [S.pderiv4_zero_metric hx_amb α ν]; ring
    | succ i =>
      have : (basisVec4 0 : Vec4) i.succ = 0 := by rw [basisVec4_coord_ite]; simp
      rw [this]; ring
  rw [hzero_term, mul_zero, sub_zero] at hcov
  have hrew :
      (∑ ν : Fin 4, ∑ τ : Fin 4,
        ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
          (basisVec4 0 : Vec4) τ +
          S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ)) =
      bilinForm4 (S.g (γ s₀)) a (basisVec4 0) +
        ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
          pderiv4 α (fun z => S.g z ν τ) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ := by
    have h1 :
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
            (basisVec4 0 : Vec4) τ +
            S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ)) =
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          (∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
            (basisVec4 0 : Vec4) τ) +
        bilinForm4 (S.g (γ s₀)) a (basisVec4 0) := by
      unfold bilinForm4
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_add_distrib
    rw [h1, add_comm]
    congr 1
    calc (∑ ν : Fin 4, ∑ τ : Fin 4,
            (∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
              (basisVec4 0 : Vec4) τ)
        = ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4,
            pderiv4 α (fun z => S.g z ν τ) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ ν : Fin 4, ∑ α : Fin 4, ∑ τ : Fin 4,
            pderiv4 α (fun z => S.g z ν τ) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hrew]
  exact hcov.symm

/-- Far-zone null velocity and stationary Killing-energy bounds on `{z | R / 2 < ‖spatialProj4 z‖}`:
any null vector `v` of `S.g_end z` with `0 < v 0` satisfies `(98 / 100) (v 0)² ≤ ‖spatialProj4 v‖² ≤
(102 / 100) (v 0)²`, `|v μ| ≤ (11 / 10) (v 0)`, and `(98 / 100) (v 0) ≤ -g_end(e₀, v) ≤
(102 / 100) (v 0)`. -/
lemma g_end_null_vel_and_energy_bounds {R : ℝ} (hR : S.asympRadius ≤ R) {z : Vec4}
    (hz : R / 2 < ‖spatialProj4 z‖) {v : Vec4}
    (hv0 : 0 < v 0) (hnull : quadForm4 (S.g_end z) v = 0) :
    (98 / 100 : ℝ) * (v 0) ^ 2 ≤ ‖spatialProj4 v‖ ^ 2 ∧
    ‖spatialProj4 v‖ ^ 2 ≤ (102 / 100 : ℝ) * (v 0) ^ 2 ∧
    (∀ μ : Fin 4, |v μ| ≤ (11 / 10 : ℝ) * v 0) ∧
    (98 / 100 : ℝ) * v 0 ≤ -bilinForm4 (S.g_end z) (basisVec4 0) v ∧
    -bilinForm4 (S.g_end z) (basisVec4 0) v ≤ (102 / 100 : ℝ) * v 0 := by
  obtain ⟨_, hclose, _, _⟩ := S.g_end_far_bounds hR hz
  let u : Vec3 := spatialProj4 v
  have hu_sq : ∑ i : Fin 3, (v i.succ) ^ 2 = ‖u‖ ^ 2 := by
    have h1 := vec3_sum_coord_sq u
    simpa [u, spatialProj4] using h1
  have hv_abs_le : ∀ i : Fin 3, |v i.succ| ≤ ‖u‖ := fun i => by
    simpa [u, spatialProj4] using vec3_abs_coord_le_norm u i
  have hsum_v : ∑ μ : Fin 4, |v μ| ≤ v 0 + 3 * ‖u‖ := by
    rw [Fin.sum_univ_four, abs_of_pos hv0]
    have h1 : |v 1| ≤ ‖u‖ := hv_abs_le 0
    have h2 : |v 2| ≤ ‖u‖ := hv_abs_le 1
    have h3 : |v 3| ≤ ‖u‖ := hv_abs_le 2
    linarith
  have hη_quad : quadForm4 minkowskiMat4 v = -(v 0) ^ 2 + ‖u‖ ^ 2 := by
    unfold quadForm4 bilinForm4
    simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h3 : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = ‖u‖ ^ 2 := by
      simpa [Fin.sum_univ_three] using hu_sq
    linarith
  have hquad_err :
      |-(v 0) ^ 2 + ‖u‖ ^ 2| ≤ (1 / 2000 : ℝ) * (v 0 + 3 * ‖u‖) ^ 2 := by
    have hdiff : -(v 0) ^ 2 + ‖u‖ ^ 2 =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν) := by
      have h1 : quadForm4 (S.g_end z) v - quadForm4 minkowskiMat4 v =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν := by
        unfold quadForm4 bilinForm4
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hnull, hη_quad] at h1
      linarith
    rw [hdiff, abs_neg]
    calc |∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |(S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (1 / 2000 : ℝ) * |v μ| * |v ν| := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hclose μ ν) le_rfl (abs_nonneg _) (by norm_num))
            le_rfl (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = (1 / 2000 : ℝ) * (∑ μ : Fin 4, |v μ|) ^ 2 := by
          simp only [Fin.sum_univ_four]; ring
      _ ≤ (1 / 2000 : ℝ) * (v 0 + 3 * ‖u‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact sq_le_sq' (by linarith [Finset.sum_nonneg (fun μ (_ : μ ∈ Finset.univ) => abs_nonneg (v μ)), norm_nonneg u]) hsum_v
  have hsq_young : (v 0 + 3 * ‖u‖) ^ 2 ≤ 2 * (v 0) ^ 2 + 18 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (v 0 - 3 * ‖u‖)]
  have herr2 : |-(v 0) ^ 2 + ‖u‖ ^ 2| ≤ (1 / 2000 : ℝ) * (2 * (v 0) ^ 2 + 18 * ‖u‖ ^ 2) :=
    hquad_err.trans (mul_le_mul_of_nonneg_left hsq_young (by norm_num))
  have hlo : (98 / 100 : ℝ) * (v 0) ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 := (abs_le.mp herr2).1
    have h2 := sq_nonneg (v 0)
    linarith
  have hhi : ‖u‖ ^ 2 ≤ (102 / 100 : ℝ) * (v 0) ^ 2 := by
    have h1 := (abs_le.mp herr2).2
    have h2 := sq_nonneg (v 0)
    linarith
  have hu_le_11 : ‖u‖ ≤ (11 / 10 : ℝ) * v 0 := by
    have h1 : ‖u‖ ^ 2 ≤ ((11 / 10 : ℝ) * v 0) ^ 2 := by
      calc ‖u‖ ^ 2 ≤ (102 / 100 : ℝ) * (v 0) ^ 2 := hhi
        _ ≤ (121 / 100 : ℝ) * (v 0) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = ((11 / 10 : ℝ) * v 0) ^ 2 := by ring
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (by positivity)] at hrt
  have hv_coord_bd : ∀ μ : Fin 4, |v μ| ≤ (11 / 10 : ℝ) * v 0 := by
    intro μ
    cases μ using Fin.cases with
    | zero => rw [abs_of_pos hv0]; linarith
    | succ i => exact (hv_abs_le i).trans hu_le_11
  have hen_diff :
      |(-bilinForm4 (S.g_end z) (basisVec4 0) v) - v 0| ≤ (1 / 100 : ℝ) * v 0 := by
    have hb0 : bilinForm4 (S.g_end z) (basisVec4 0) v = ∑ ν : Fin 4, S.g_end z 0 ν * v ν := by
      unfold bilinForm4; simp [basisVec4_coord_ite]
    have hη0 : -∑ ν : Fin 4, minkowskiMat4 0 ν * v ν = v 0 := by
      simp [minkowskiMat4, Matrix.diagonal_apply]
    have hsub : (-∑ ν : Fin 4, S.g_end z 0 ν * v ν) - (-∑ ν : Fin 4, minkowskiMat4 0 ν * v ν) =
        -∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν := by
      have h1 : (∑ ν : Fin 4, S.g_end z 0 ν * v ν) - (∑ ν : Fin 4, minkowskiMat4 0 ν * v ν) =
          ∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      linarith
    rw [hb0, ← hη0, hsub, hη0, abs_neg]
    calc |∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν|
        ≤ ∑ ν : Fin 4, |(S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ν : Fin 4, (1 / 2000 : ℝ) * ((11 / 10 : ℝ) * v 0) := by
          refine Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hclose 0 ν) (hv_coord_bd ν) (abs_nonneg _) (by norm_num)
      _ = (22 / 10000 : ℝ) * v 0 := by simp; ring
      _ ≤ (1 / 100 : ℝ) * v 0 := mul_le_mul_of_nonneg_right (by norm_num) hv0.le
  exact ⟨hlo, hhi, hv_coord_bd,
    by linarith [(abs_le.mp hen_diff).1],
    by linarith [(abs_le.mp hen_diff).2]⟩

/-- Pointwise radial magnitude for a `g_end`-null vector `v` orthogonal to `{t₀} × S²_R`:
`|⟪y₀, spatialProj4 v⟫ / R| ≥ (95 / 100) * v 0`. -/
lemma g_end_null_orth_sphere_radial_abs {R : ℝ} (hR : S.asympRadius ≤ R)
    {t₀ : ℝ} {y₀ : Vec3} (hy₀ : ‖y₀‖ = R)
    {v : Vec4} (hv0 : 0 < v 0) (hnull : quadForm4 (S.g_end (spacetimePoint4 t₀ y₀)) v = 0)
    (horth : ∀ w : Vec3, @inner ℝ Vec3 _ y₀ w = 0 →
      bilinForm4 (S.g_end (spacetimePoint4 t₀ y₀)) v (spacetimePoint4 0 w) = 0) :
    (95 / 100 : ℝ) * v 0 ≤ |@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R| := by
  let z₀ := spacetimePoint4 t₀ y₀
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hz₀_half : R / 2 < ‖spatialProj4 z₀‖ := by
    dsimp [z₀]; rw [spatialProj4_spacetimePoint4_e4, hy₀]; linarith
  obtain ⟨_, hclose, _, _⟩ := S.g_end_far_bounds hR hz₀_half
  obtain ⟨hlo, _, hv_bd, _, _⟩ := S.g_end_null_vel_and_energy_bounds hR hz₀_half hv0 hnull
  let u : Vec3 := spatialProj4 v
  let c_rad : ℝ := @inner ℝ Vec3 _ y₀ u / R ^ 2
  let u_tan : Vec3 := u - c_rad • y₀
  have hy₀_inner : @inner ℝ Vec3 _ y₀ y₀ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hy₀]
  have hutan_orth : @inner ℝ Vec3 _ y₀ u_tan = 0 := by
    dsimp [u_tan, c_rad]
    rw [inner_sub_right, real_inner_smul_right, hy₀_inner]
    field_simp [ne_of_gt hR_pos]; ring
  have hpyth : ‖u‖ ^ 2 = (@inner ℝ Vec3 _ y₀ u / R) ^ 2 + ‖u_tan‖ ^ 2 := by
    have hu_eq : u = u_tan + c_rad • y₀ := by dsimp [u_tan]; abel
    conv_lhs => rw [hu_eq]
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm y₀ u_tan, hutan_orth,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hy₀]
    have hsq : (|c_rad| * R) ^ 2 = (@inner ℝ Vec3 _ y₀ u / R) ^ 2 := by
      rw [mul_pow, sq_abs]
      dsimp [c_rad]
      field_simp [ne_of_gt hR_pos]
    linarith
  -- Bound `‖u_tan‖ ≤ (1 / 100) * v 0` from `bilinForm4 (g_end z₀) v (0, u_tan) = 0`
  let w₄ : Vec4 := spacetimePoint4 0 u_tan
  have hw₄_bd : ∀ ν : Fin 4, |w₄ ν| ≤ ‖u_tan‖ := by
    intro ν
    cases ν using Fin.cases with
    | zero =>
      change |(0 : ℝ)| ≤ ‖u_tan‖
      rw [abs_zero]; exact norm_nonneg _
    | succ i =>
      change |u_tan i| ≤ ‖u_tan‖
      exact vec3_abs_coord_le_norm u_tan i
  have hη_vw : bilinForm4 minkowskiMat4 v w₄ = ‖u_tan‖ ^ 2 := by
    have hdot : @inner ℝ Vec3 _ u u_tan = ‖u_tan‖ ^ 2 := by
      have hu_eq : u = u_tan + c_rad • y₀ := by dsimp [u_tan]; abel
      conv_lhs => rw [hu_eq]
      rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hutan_orth,
          mul_zero, add_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hdot
    unfold bilinForm4
    simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have hw0 : w₄ 0 = 0 := rfl
    have hw1 : w₄ 1 = u_tan 0 := rfl
    have hw2 : w₄ 2 = u_tan 1 := rfl
    have hw3 : w₄ 3 = u_tan 2 := rfl
    have hv1 : v 1 = u 0 := rfl
    have hv2 : v 2 = u 1 := rfl
    have hv3 : v 3 = u 2 := rfl
    rw [hw0, hw1, hw2, hw3, hv1, hv2, hv3]
    simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hdot
  have horth_w := horth u_tan hutan_orth
  have hutan_sq_bd : ‖u_tan‖ ^ 2 ≤ (1 / 100 : ℝ) * v 0 * ‖u_tan‖ := by
    have hdiff : ‖u_tan‖ ^ 2 =
        -∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν := by
      have h1 : bilinForm4 (S.g_end z₀) v w₄ - bilinForm4 minkowskiMat4 v w₄ =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν := by
        unfold bilinForm4
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [horth_w, hη_vw] at h1
      linarith
    calc ‖u_tan‖ ^ 2 ≤ |‖u_tan‖ ^ 2| := le_abs_self _
      _ = |∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν| := by
          rw [hdiff, abs_neg]
      _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |(S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4,
            (1 / 2000 : ℝ) * ((11 / 10 : ℝ) * v 0) * ‖u_tan‖ := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hclose μ ν) (hv_bd μ) (abs_nonneg _) (by norm_num))
            (hw₄_bd ν) (abs_nonneg _) (by positivity)
      _ = (88 / 10000 : ℝ) * v 0 * ‖u_tan‖ := by simp; ring
      _ ≤ (1 / 100 : ℝ) * v 0 * ‖u_tan‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hv0.le) (norm_nonneg _)
  have hutan_le : ‖u_tan‖ ≤ (1 / 100 : ℝ) * v 0 := by
    by_cases h0 : ‖u_tan‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖u_tan‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hutan_sq_le : ‖u_tan‖ ^ 2 ≤ (1 / 10000 : ℝ) * (v 0) ^ 2 := by
    calc ‖u_tan‖ ^ 2 ≤ ((1 / 100 : ℝ) * v 0) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg u_tan]) hutan_le
      _ = (1 / 10000 : ℝ) * (v 0) ^ 2 := by ring
  have hrad_sq : ((95 / 100 : ℝ) * v 0) ^ 2 ≤ (@inner ℝ Vec3 _ y₀ u / R) ^ 2 := by
    nlinarith [hlo, hpyth, hutan_sq_le]
  have hrt := Real.sqrt_le_sqrt hrad_sq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at hrt

/-- **Strict Radial Convexity Along Far-Zone Null Geodesics (`g_end_null_geod_normSq_convex`)**:
along any smooth curve `z : ℝ → Vec4` at `s` with `3 * R / 4 ≤ ‖spatialProj4 (z s)‖`
(`R ≥ S.asympRadius`), `0 < deriv z s 0`, `quadForm4 (S.g_end (z s)) (deriv z s) = 0`, and
`covAccelVec4 S.g_end (z s) (deriv z s) (deriv (deriv z) s) = 0`, the squared Euclidean spatial
radius `f_r(u) = ‖spatialProj4 (z u)‖²` satisfies `f_r'(s) = 2 ⟪y(s), y'(s)⟫` and `0 < f_r''(s)`. -/
lemma g_end_null_geod_normSq_convex {R : ℝ} (hR : S.asympRadius ≤ R)
    {z : ℝ → Vec4} {s : ℝ} (hz_sm : ContDiffAt ℝ (⊤ : ℕ∞) z s)
    (hz_rad : 3 * R / 4 ≤ ‖spatialProj4 (z s)‖)
    (hv0 : 0 < deriv z s 0)
    (hnull : quadForm4 (S.g_end (z s)) (deriv z s) = 0)
    (hgeod : covAccelVec4 S.g_end (z s) (deriv z s) (deriv (deriv z) s) = 0) :
    HasDerivAt (fun u => ‖spatialProj4 (z u)‖ ^ 2)
      (2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s))) s ∧
    0 < deriv (deriv (fun u => ‖spatialProj4 (z u)‖ ^ 2)) s := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hz_half : R / 2 < ‖spatialProj4 (z s)‖ := by linarith
  let r : ℝ := ‖spatialProj4 (z s)‖
  have hr_pos : 0 < r := lt_trans (half_pos hR_pos) hz_half
  have hR_caf : 4000 * (S.C_af + 1) ≤ R := (le_max_right _ _).trans hR
  have hr_ge_3000 : 3000 * S.C_af ≤ r := by
    have : 3 * R / 4 ≤ r := hz_rad
    linarith [S.C_af_pos]
  obtain ⟨_, _, _, hchr⟩ := S.g_end_far_bounds hR hz_half
  obtain ⟨hlo, _, hv_bd, _, _⟩ := S.g_end_null_vel_and_energy_bounds hR hz_half hv0 hnull
  have hfn_eq : (fun u => ‖spatialProj4 (z u)‖ ^ 2) =
      fun u => ∑ i : Fin 3, (z u i.succ) ^ 2 := by
    funext u
    have h1 := (vec3_sum_coord_sq (spatialProj4 (z u))).symm
    simpa [spatialProj4] using h1
  -- Differentiate `∑ i, (z u i.succ)^2` twice on a neighborhood of `s`
  have hev_sm : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ z u := by
    filter_upwards [(hz_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).eventually (by simp)] with u hu
    exact hu.differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hd1_at : ∀ u, DifferentiableAt ℝ z u →
      HasDerivAt (fun w => ∑ i : Fin 3, (z w i.succ) ^ 2)
        (2 * ∑ i : Fin 3, z u i.succ * deriv z u i.succ) u := by
    intro u hzu
    have hzd : HasDerivAt z (deriv z u) u := hzu.hasDerivAt
    have hsum : HasDerivAt (fun w => ∑ i : Fin 3, (z w i.succ) ^ 2)
        (∑ i : Fin 3, 2 * z u i.succ * deriv z u i.succ) u := by
      have hfn : (fun w => ∑ i : Fin 3, (z w i.succ) ^ 2) =
          ∑ i ∈ (Finset.univ : Finset (Fin 3)), fun w => (z w i.succ) ^ 2 := by
        funext w; simp only [Finset.sum_apply]
      rw [hfn]
      refine HasDerivAt.sum fun i _ => ?_
      have hi : HasDerivAt (fun w => z w i.succ) (deriv z u i.succ) u :=
        (vec4_hasDerivAt_iff_coords.mp hzd) i.succ
      have hsq_fn : (fun w => (z w i.succ) ^ 2) = fun w => z w i.succ * z w i.succ := by
        funext w; ring
      rw [hsq_fn]
      exact (hi.mul hi).congr_deriv (by ring)
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hinner_eq : 2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s)) =
      2 * ∑ i : Fin 3, z s i.succ * deriv z s i.succ := by
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, spatialProj4, Fin.sum_univ_three, mul_comm]
  have hfirst : HasDerivAt (fun u => ‖spatialProj4 (z u)‖ ^ 2)
      (2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s))) s := by
    rw [hfn_eq, hinner_eq]
    exact hd1_at s (((hz_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)))
  -- Second derivative at `s`
  have hzd1 : HasDerivAt z (deriv z s) s :=
    ((hz_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hzd2 : HasDerivAt (deriv z) (deriv (deriv z) s) s := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ z u) (1 : ℝ)) s :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp s
        (hz_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv z = fun u => (fderiv ℝ z u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv z) (deriv (deriv z) s) s
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hd2_raw : HasDerivAt (fun u => 2 * ∑ i : Fin 3, z u i.succ * deriv z u i.succ)
      (2 * ∑ i : Fin 3, ((deriv z s i.succ) ^ 2 + z s i.succ * deriv (deriv z) s i.succ)) s := by
    have hsum : HasDerivAt (fun u => ∑ i : Fin 3, z u i.succ * deriv z u i.succ)
        (∑ i : Fin 3, (deriv z s i.succ * deriv z s i.succ +
          z s i.succ * deriv (deriv z) s i.succ)) s := by
      have hfn : (fun u => ∑ i : Fin 3, z u i.succ * deriv z u i.succ) =
          ∑ i ∈ (Finset.univ : Finset (Fin 3)), fun u => z u i.succ * deriv z u i.succ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      refine HasDerivAt.sum fun i _ => ?_
      exact ((vec4_hasDerivAt_iff_coords.mp hzd1 i.succ).mul
        (vec4_hasDerivAt_iff_coords.mp hzd2 i.succ))
    refine (hsum.const_mul 2).congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hev_d1 : deriv (fun u => ‖spatialProj4 (z u)‖ ^ 2) =ᶠ[𝓝 s]
      fun u => 2 * ∑ i : Fin 3, z u i.succ * deriv z u i.succ := by
    filter_upwards [hev_sm] with u hzu
    rw [hfn_eq]
    exact (hd1_at u hzu).deriv
  have hd2_eq : deriv (deriv (fun u => ‖spatialProj4 (z u)‖ ^ 2)) s =
      2 * ∑ i : Fin 3, ((deriv z s i.succ) ^ 2 + z s i.succ * deriv (deriv z) s i.succ) :=
    (hd2_raw.congr_of_eventuallyEq hev_d1).deriv
  -- Bound `|deriv (deriv z) s i.succ|` using `hgeod` and `hchr`
  have haccel_bd : ∀ i : Fin 3,
      |deriv (deriv z) s i.succ| ≤ (240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by
    intro i
    have h0 := congr_arg (fun w : Vec4 => w i.succ) hgeod
    change deriv (deriv z) s i.succ +
      ∑ α : Fin 4, ∑ ν : Fin 4,
        christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν = 0 at h0
    have heq_neg : deriv (deriv z) s i.succ =
        -∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν := by linarith
    rw [heq_neg, abs_neg]
    calc |∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν|
        ≤ ∑ α : Fin 4, ∑ ν : Fin 4,
            |christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _α : Fin 4, ∑ _ν : Fin 4,
            (12 * S.C_af / r ^ 2) * ((11 / 10 : ℝ) * deriv z s 0) *
              ((11 / 10 : ℝ) * deriv z s 0) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hchr i.succ α ν) (hv_bd α) (abs_nonneg _)
              (div_nonneg (by linarith [S.C_af_pos]) (sq_nonneg r)))
            (hv_bd ν) (abs_nonneg _)
            (mul_nonneg (div_nonneg (by linarith [S.C_af_pos]) (sq_nonneg r))
              (by linarith))
      _ = (5808 / 25 : ℝ) * (S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by simp; ring
      _ ≤ (240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by
          have h1 : (5808 / 25 : ℝ) ≤ 240 := by norm_num
          have h2 : 0 ≤ (S.C_af / r ^ 2) * (deriv z s 0) ^ 2 :=
            mul_nonneg (div_nonneg S.C_af_pos.le (sq_nonneg r)) (sq_nonneg _)
          calc (5808 / 25 : ℝ) * (S.C_af / r ^ 2) * (deriv z s 0) ^ 2
              = (5808 / 25 : ℝ) * ((S.C_af / r ^ 2) * (deriv z s 0) ^ 2) := by ring
            _ ≤ 240 * ((S.C_af / r ^ 2) * (deriv z s 0) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = (240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by ring
  have hdot_accel_bd :
      |∑ i : Fin 3, z s i.succ * deriv (deriv z) s i.succ| ≤
        (3 / 10 : ℝ) * (deriv z s 0) ^ 2 := by
    calc |∑ i : Fin 3, z s i.succ * deriv (deriv z) s i.succ|
        ≤ ∑ i : Fin 3, |z s i.succ * deriv (deriv z) s i.succ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, r * ((240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hzi : |z s i.succ| ≤ r := by
            simpa [r, spatialProj4] using vec3_abs_coord_le_norm (spatialProj4 (z s)) i
          exact mul_le_mul hzi (haccel_bd i) (abs_nonneg _) hr_pos.le
      _ = (720 * S.C_af / r) * (deriv z s 0) ^ 2 := by
          simp; field_simp [ne_of_gt hr_pos]; ring
      _ ≤ (3 / 10 : ℝ) * (deriv z s 0) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 10)]
          linarith
  have hvel_sq_sum : (98 / 100 : ℝ) * (deriv z s 0) ^ 2 ≤
      ∑ i : Fin 3, (deriv z s i.succ) ^ 2 := by
    have h1 := vec3_sum_coord_sq (spatialProj4 (deriv z s))
    have h2 : ∑ i : Fin 3, (deriv z s i.succ) ^ 2 = ‖spatialProj4 (deriv z s)‖ ^ 2 := by
      simpa [spatialProj4] using h1
    rw [h2]; exact hlo
  refine ⟨hfirst, ?_⟩
  rw [hd2_eq]
  have hsplit_sum :
      (∑ i : Fin 3, ((deriv z s i.succ) ^ 2 + z s i.succ * deriv (deriv z) s i.succ)) =
      (∑ i : Fin 3, (deriv z s i.succ) ^ 2) +
        (∑ i : Fin 3, z s i.succ * deriv (deriv z) s i.succ) := Finset.sum_add_distrib
  rw [hsplit_sum]
  have hlo_acc := (abs_le.mp hdot_accel_bd).1
  have hv0_sq_pos : 0 < (deriv z s 0) ^ 2 := sq_pos_of_pos hv0
  linarith

end NontrappingFreeRotatingDegenerateVacuumExterior4

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
