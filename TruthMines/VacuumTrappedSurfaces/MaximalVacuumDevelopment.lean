module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.MGHD
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GlobalMaximum
public import TruthMines.BlackHoleUniqueness.TenComponentHarmonicWave
public import TruthMines.BlackHoleUniqueness.ChartVacuumCriterion
public import TruthMines.VacuumTrappedSurfaces.WholeInitialCauchyDevelopment
public import TruthMines.VacuumTrappedSurfaces.CommonCauchyDevelopment

/-!
# Unconditional 4D Choquet-Bruhat--Geroch Maximal Globally Hyperbolic Development

Connects the general MGHD theory in `TruthMines.Core.Geometry.Lorentzian.MGHD` to:
1. The ten-component harmonic-gauge vacuum Einstein reduction in
   `TruthMines.BlackHoleUniqueness.TenComponentHarmonicWave` (`harmonicVacuumWaveSystem4`).
2. Local Cauchy uniqueness on a common globally hyperbolic subdevelopment in
   `TruthMines.VacuumTrappedSurfaces.CommonCauchyDevelopment` (`commonSubdev_of_ghDevelopments`).
3. Whole-slice vacuum Cauchy existence in
   `TruthMines.VacuumTrappedSurfaces.WholeInitialCauchyDevelopment`, shrunk to a
   compact-exhaustion spacelike-boundary slab to obtain a genuine globally hyperbolic
   vacuum development (`exists_ghDevelopment_of_vacuumInitialData`).
4. The unconditional 4D Choquet-Bruhat--Geroch theorems
   `choquet_bruhat_geroch_mghd_exists`, `choquet_bruhat_geroch_mghd_unique`,
   `choquet_bruhat_geroch_mghd`, and `choquet_bruhat_geroch_mghd_extends`
   for any smooth, connected, Hausdorff,
   second-countable, nonempty 3-manifold carrying smooth vacuum initial data.

References:
- Y. Choquet-Bruhat and R. Geroch, *Global aspects of the Cauchy problem in
  general relativity*, Comm. Math. Phys. 14 (1969), 329--335.
- H. Ringström, *The Cauchy Problem in General Relativity*, Ch. 16.
- J. Sbierski, *On the existence of a maximal Cauchy development for the
  Einstein equations: a dezornification*, Ann. Henri Poincaré 17 (2016), 301--329.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter Bundle Topology
open scoped ContDiff Manifold BigOperators Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD hiding Vec4
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.BlackHoleUniqueness.HarmonicReduced
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
open TruthMines.VacuumTrappedSurfaces.GaussianData

namespace TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment

noncomputable section

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ## 1. Ten-component harmonic-gauge vacuum wave system -/

/-- Pack any `4 × 4` matrix into the ten independent symmetric-pair coordinates. -/
def pack4Metric (g : Matrix (Fin 4) (Fin 4) ℝ) : MetricValues :=
  WithLp.toLp 2 fun t => g (metricPairs.symm t).out.1 (metricPairs.symm t).out.2

theorem pack4Metric_eq_metricCoordinates {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) :
    pack4Metric g = metricCoordinates g hg := by
  ext t
  change g (metricPairs.symm t).out.1 (metricPairs.symm t).out.2 =
    Sym2.lift ⟨fun i j => g i j, fun i j => hg.apply j i⟩ (metricPairs.symm t)
  conv_rhs => rw [← Quot.out_eq (metricPairs.symm t)]
  rfl

theorem metricMatrix_pack4Metric {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) :
    metricMatrix (pack4Metric g) = g := by
  rw [pack4Metric_eq_metricCoordinates hg, metricMatrix_coordinates]

theorem pack4Metric_smooth :
    ContDiff ℝ ∞ (fun g : Fin 4 → Fin 4 → ℝ => pack4Metric (Matrix.of g)) := by
  have hpi : ContDiff ℝ ∞
      (fun g : Fin 4 → Fin 4 → ℝ => fun t : Fin 10 =>
        g (metricPairs.symm t).out.1 (metricPairs.symm t).out.2) :=
    contDiff_pi.2 fun t =>
      have h1 : ContDiff ℝ ∞ (fun f : Fin 4 → ℝ => f (metricPairs.symm t).out.2) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (metricPairs.symm t).out.2).contDiff
      have h2 : ContDiff ℝ ∞ (fun g : Fin 4 → Fin 4 → ℝ => g (metricPairs.symm t).out.1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) (metricPairs.symm t).out.1).contDiff
      h1.comp h2
  exact (WithLp.linearEquiv 2 ℝ (Fin 10 → ℝ)).symm.toContinuousLinearMap.contDiff.comp hpi

private theorem christoffel4_symm {g : Sym2Field4} {x : Vec4} (hs : ∀ z, (g z).IsSymm)
    (σ μ ν : Fin 4) : christoffel4 g x σ μ ν = christoffel4 g x σ ν μ := by
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hmn : (fun z => g z μ ν) = (fun z => g z ν μ) := funext fun z => (hs z).apply ν μ
  rw [hmn]; ring

private theorem metricMatInChart_eq_metricInChart4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (G : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (y : Vec4) :
    metricMatInChart G c y = metricInChart4 G c y := rfl

/-- Unconditional instantiation of `HarmonicVacuumWaveSystem 10` from the
ten-component reduced Einstein equations in `TenComponentHarmonicWave`. -/
def harmonicVacuumWaveSystem4 : HarmonicVacuumWaveSystem 10 where
  dom := metricDomain
  open_dom := metricDomain_open
  principal := reducedPrincipal
  source := reducedSource
  principal_smooth := fun a b => (reducedCoefficients_regular.1 a b).of_le (by simp)
  principal_symm := reducedCoefficients_regular.2.1
  source_smooth := reducedCoefficients_regular.2.2.of_le (by simp)
  pack := pack4Metric
  unpack := metricMatrix
  pack_smooth := pack4Metric_smooth
  unpack_pack_symm := fun _ hg => metricMatrix_pack4Metric hg
  mem_dom_of_nondeg := fun y g hg hdet => by
    change (metricMatrix (pack4Metric g)).det ≠ 0
    rwa [metricMatrix_pack4Metric hg]
  principal_eq_inv := fun y g hg _ => by
    change (metricMatrix (pack4Metric g))⁻¹ = g⁻¹
    rw [metricMatrix_pack4Metric hg]
  vacuum_wave := by
    intro M _ _ _ G hvac c hc D hmet htor W oW hW hharm y hy
    let u : Vec4 → MetricValues :=
      fun z => pack4Metric (metricMatInChart G.toPseudoRiemannianMetric c z)
    have hmat_eq : (fun z => metricMatrix (u z)) = metricInChart4 G.toPseudoRiemannianMetric c := by
      funext z
      exact (metricMatrix_pack4Metric (metricMatInChart_symm G.toPseudoRiemannianMetric c z)).trans
        (metricMatInChart_eq_metricInChart4 G.toPseudoRiemannianMetric c z)
    have hu_sm : ContDiffOn ℝ 2 u W := by
      have hG : ContDiffOn ℝ ∞
          (fun z : Vec4 => fun i j : Fin 4 =>
            AtlasChart.metricInChart G.toPseudoRiemannianMetric c z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) W :=
        contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
          ((((AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c hc).mono hW).clm_apply
            contDiffOn_const).clm_apply contDiffOn_const)
      exact (pack4Metric_smooth.comp_contDiffOn hG).of_le (by norm_num)
    have hdom : ∀ z ∈ W, (z, u z) ∈ metricDomain := fun z hz => by
      change (metricMatrix (u z)).det ≠ 0
      rw [metricMatrix_pack4Metric (metricMatInChart_symm G.toPseudoRiemannianMetric c z)]
      exact metricMatInChart_det_ne_zero G.toPseudoRiemannianMetric c hc (hW hz)
    have hgauge : ∀ z ∈ W, ∀ k : Fin 4,
        contractedGamma (fun w => metricMatrix (u w)) z k = 0 := by
      intro z hz k
      rw [hmat_eq]
      have hsym_all : ∀ w : Vec4, (metricInChart4 G.toPseudoRiemannianMetric c w).IsSymm :=
        fun w => metricMatInChart_symm G.toPseudoRiemannianMetric c w
      have hsrc : c.symm z ∈ c.source := c.map_target (hW hz)
      have hinv : c (c.symm z) = z := c.right_inv (hW hz)
      have hterm (a b : Fin 4) :
          christoffel4 (metricInChart4 G.toPseudoRiemannianMetric c) z k a b =
            (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c D
              (c.symm z) (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k := by
        rw [AtlasChart.connectionSymbol_apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c hc D hsrc]
        have hcc := connectionComponent4_eq_christoffel4 G.toPseudoRiemannianMetric D hmet htor
          c hc hsrc k b a
        rw [hinv] at hcc
        exact (christoffel4_symm hsym_all k a b).trans hcc.symm
      unfold contractedGamma
      have hsum :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (metricInChart4 G.toPseudoRiemannianMetric c z)⁻¹ a b *
              christoffel4 (metricInChart4 G.toPseudoRiemannianMetric c) z k a b =
          ∑ a : Fin 4, ∑ b : Fin 4,
            (metricMatInChart G.toPseudoRiemannianMetric c z)⁻¹ a b *
              (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c D
                (c.symm z) (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [hterm a b, metricMatInChart_eq_metricInChart4]
      exact hsum.trans (hharm z hz k)
    have hric : ∀ i j : Fin 4, ricci4 (fun w => metricMatrix (u w)) y i j = 0 := by
      obtain ⟨D', hm', ht', hreg', hric'⟩ := hvac
      rw [hmat_eq]
      have hsrc : c.symm y ∈ c.source := c.map_target (hW hy)
      have h0 : CurvatureOperator.ricciTensor D'
          (leviCivita_contMDiffOn G.toPseudoRiemannianMetric D' hm' ht') ht' (c.symm y) = 0 :=
        hric' (c.symm y)
      have hrep : metricInChart4 G.toPseudoRiemannianMetric c =ᶠ[𝓝 (c (c.symm y))]
          metricInChart4 G.toPseudoRiemannianMetric c := Filter.EventuallyEq.rfl
      have h := (ricci_zero_iff_coordinate_germ G.toPseudoRiemannianMetric D' hm' ht'
        c hc hsrc hrep).1 h0
      simpa [c.right_inv (hW hy)] using h
    exact (vacuum_iff_ten_wave u oW hu_sm hdom hgauge hy).1 hric

/-! ## 2. Common globally hyperbolic subdevelopment from local Cauchy uniqueness -/

/-- Any two 4D globally hyperbolic vacuum developments of the same initial data
share a common globally hyperbolic subdevelopment. -/
theorem commonSubdev_of_ghDevelopments.{uM₁, uM₂, uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [Nonempty S] {a : VacuumInitialData Vec3 S}
    (D₁ : GHDevelopment.{uM₁, 0, uS, 0} a Vec4)
    (D₂ : GHDevelopment.{uM₂, 0, uS, 0} a Vec4) :
    Nonempty (CommonSubdev D₁ D₂) := by
  have : Nonempty D₁.M := D₁.nonempty
  have : Nonempty D₂.M := D₂.nonempty
  obtain ⟨F, _, _, hiso, hori, hmark, _, hcs, hct, _⟩ :=
    common_marked_vacuum_cauchy_development
      D₁.marking D₂.marking D₁.orient D₂.orient D₁.future_normal D₂.future_normal
      D₁.vacuum D₂.vacuum
      (fun s v w => (D₁.first_form s v w).trans (D₂.first_form s v w).symm)
      a.second D₁.second_form D₂.second_form
      isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  exact ⟨{
    map := F
    isometry := hiso
    preserves_orient := hori
    marking_sub := fun _ ⟨s, hs⟩ => by
      subst hs
      exact hcs.1 (mem_range_self s)
    fixes_marking := fun s => (hmark s).1.self_of_nhds
    fixes_normal := fun s =>
      congrArg (fun z : TangentBundle I₄ D₂.M => (z.2 : Vec4)) (hmark s).2.self_of_nhds
    cauchy_source := hcs
    cauchy_target := hct
  }⟩

/-! ## 3. Compact-exhaustion globally hyperbolic vacuum slab -/

section SlabConstruction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [T2Space S] [SecondCountableTopology S] [Nonempty S]

omit [SecondCountableTopology S] [Nonempty S] in
/-- A smooth cutoff equal to `1` on a compact set `A` and vanishing outside an open set `O ⊇ A`. -/
private theorem exists_smooth_cutoff_between {A O : Set S}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ φ : S → ℝ, ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ s, 0 ≤ φ s ∧ φ s ≤ 1) ∧
      (∀ s ∈ A, φ s = 1) ∧
      (∀ s ∉ O, φ s = 0) := by
  classical
  have hlocal (x : S) (hx : x ∈ A) :
      ∃ b : S → ℝ, ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ b ∧
        (∀ s, 0 ≤ b s ∧ b s ≤ 1) ∧
        (∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∀ s ∈ U, b s = 1) ∧
        (∀ s ∉ O, b s = 0) := by
    let c := chartAt Vec3 x
    have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas x
    have hxc : x ∈ c.source := mem_chart_source Vec3 x
    have hW_open : IsOpen (c.target ∩ c.symm ⁻¹' O) :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target hO
    have hcx_mem : c x ∈ c.target ∩ c.symm ⁻¹' O :=
      ⟨c.map_source hxc, by show c.symm (c x) ∈ O; rw [c.left_inv hxc]; exact hAO hx⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 hW_open (c x) hcx_mem
    let r : ℝ := R / 3
    have hr_pos : 0 < r := by positivity
    have hclosed_sub : Metric.closedBall (c x) (2 * r) ⊆ c.target ∩ c.symm ⁻¹' O :=
      fun y hy => hR_sub (by
        rw [Metric.mem_closedBall] at hy
        rw [Metric.mem_ball]; dsimp only [r] at hy; linarith)
    let K : Set S := c.symm '' Metric.closedBall (c x) (2 * r)
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall (c x) (2 * r)).image_of_continuousOn
        (c.continuousOn_symm.mono fun _ hy => (hclosed_sub hy).1)
    have hK_closed : IsClosed K := hK_cpt.isClosed
    have hK_sub_src : K ⊆ c.source := by
      rintro _ ⟨y, hy, rfl⟩; exact c.map_target (hclosed_sub hy).1
    have hK_sub_O : K ⊆ O := by
      rintro _ ⟨y, hy, rfl⟩; exact (hclosed_sub hy).2
    let b : S → ℝ := fun s =>
      if s ∈ c.source then Real.smoothTransition ((4 * r ^ 2 - ‖c s - c x‖ ^ 2) / (3 * r ^ 2))
      else 0
    have hb_sm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ b := fun s => by
      by_cases hs : s ∈ c.source
      · have hev : b =ᶠ[𝓝 s] fun q =>
            Real.smoothTransition ((4 * r ^ 2 - ‖c q - c x‖ ^ 2) / (3 * r ^ 2)) :=
          Filter.mem_of_superset (c.open_source.mem_nhds hs) fun q hq => ite_eq_left hq
        have hnorm_sq : ContDiff ℝ ∞ (fun y : Vec3 => ‖y - c x‖ ^ 2) := by
          have heq : (fun y : Vec3 => ‖y - c x‖ ^ 2) =
              fun y => ∑ i : Fin 3, ((y i - (c x) i) ^ 2) :=
            funext fun y => by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
          rw [heq]
          exact ContDiff.sum fun i _ =>
            (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2)
        have harg : ContDiff ℝ ∞ (fun y : Vec3 => (4 * r ^ 2 - ‖y - c x‖ ^ 2) / (3 * r ^ 2)) :=
          (contDiff_const.sub hnorm_sq).div_const _
        have hsm : ContMDiffAt I₃ 𝓘(ℝ, ℝ) ∞
            (fun q => Real.smoothTransition ((4 * r ^ 2 - ‖c q - c x‖ ^ 2) / (3 * r ^ 2))) s :=
          (Real.smoothTransition.contDiff.comp harg).contDiffAt.contMDiffAt.comp s
            (contMDiffAt_of_mem_maximalAtlas hc hs)
        exact hsm.congr_of_eventuallyEq hev
      · have hsK : s ∈ Kᶜ := fun hmem => hs (hK_sub_src hmem)
        have hev : b =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (hK_closed.isOpen_compl.mem_nhds hsK) fun q hq => by
            by_cases hqc : q ∈ c.source
            · have hgt : 2 * r < ‖c q - c x‖ := by
                by_contra hle; push Not at hle
                exact hq ⟨c q, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, c.left_inv hqc⟩
              change (if q ∈ c.source then
                Real.smoothTransition ((4 * r ^ 2 - ‖c q - c x‖ ^ 2) / (3 * r ^ 2)) else 0) = 0
              rw [ite_eq_left hqc]
              exact Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
            · change (if q ∈ c.source then
                Real.smoothTransition ((4 * r ^ 2 - ‖c q - c x‖ ^ 2) / (3 * r ^ 2)) else 0) = 0
              exact ite_eq_right hqc
        exact contMDiffAt_const.congr_of_eventuallyEq hev
    have hb_bounds (s : S) : 0 ≤ b s ∧ b s ≤ 1 := by
      dsimp only [b]; split_ifs
      · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hb_one : ∀ s ∈ c.source ∩ c ⁻¹' Metric.ball (c x) r, b s = 1 := fun s ⟨hss, hsb⟩ => by
      dsimp only [b]; rw [ite_eq_left hss]
      change c s ∈ Metric.ball (c x) r at hsb
      rw [Metric.mem_ball, dist_eq_norm] at hsb
      exact Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity : 0 < 3 * r ^ 2)).2 (by nlinarith [norm_nonneg (c s - c x)]))
    have hb_zero : ∀ s ∉ O, b s = 0 := fun s hsO => by
      dsimp only [b]; split_ifs with hss
      · have hgt : 2 * r < ‖c s - c x‖ := by
          by_contra hle; push Not at hle
          exact hsO (hK_sub_O ⟨c s, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, c.left_inv hss⟩)
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      · rfl
    exact ⟨b, hb_sm, hb_bounds,
      ⟨c.source ∩ c ⁻¹' Metric.ball (c x) r,
       c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball,
       ⟨hxc, Metric.mem_ball_self hr_pos⟩, hb_one⟩,
      hb_zero⟩
  choose b hb_sm hb_bounds hb_U hb_zero using hlocal
  choose U hU_open hxU hU_one using hb_U
  obtain ⟨F, hF_cov⟩ := hA.elim_nhds_subcover' (fun x hx => U x hx)
    (fun x hx => (hU_open x hx).mem_nhds (hxU x hx))
  let φ : S → ℝ := fun s => Real.smoothTransition (∑ p ∈ F, b p.1 p.2 s)
  have hsum_sm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ (fun s => ∑ p ∈ F, b p.1 p.2 s) :=
    fun s => ContMDiffAt.sum fun p _ => hb_sm p.1 p.2 s
  refine ⟨φ, (Real.smoothTransition.contDiff.contMDiff.comp hsum_sm),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun s hs => ?_, fun s hsO => ?_⟩
  · obtain ⟨p, hpF, hsp⟩ := mem_iUnion₂.1 (hF_cov hs)
    have hge : 1 ≤ ∑ q ∈ F, b q.1 q.2 s := by
      calc (1 : ℝ) = b p.1 p.2 s := (hU_one p.1 p.2 s hsp).symm
        _ ≤ ∑ q ∈ F, b q.1 q.2 s :=
          Finset.single_le_sum (fun q _ => (hb_bounds q.1 q.2 s).1) hpF
    exact Real.smoothTransition.one_of_one_le hge
  · have hzero : ∑ q ∈ F, b q.1 q.2 s = 0 :=
      Finset.sum_eq_zero fun q _ => hb_zero q.1 q.2 s hsO
    change Real.smoothTransition (∑ q ∈ F, b q.1 q.2 s) = 0
    rw [hzero]
    exact Real.smoothTransition.zero_of_nonpos le_rfl

omit [SecondCountableTopology S] [Nonempty S] in
/-- A smooth nonnegative proper exhaustion function adapted to `K`. -/
private theorem exists_smooth_exhaustion_fn (K : CompactExhaustion S) :
    ∃ f : S → ℝ, ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ f ∧ (∀ s, 0 ≤ f s) ∧
      ∀ n : ℕ, ∀ s, f s < (n : ℝ) + 1 → s ∈ K (n + 1) := by
  have hφ (n : ℕ) :=
    exists_smooth_cutoff_between (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  choose φ hφ_sm hφ_bd hφ_one hφ_zero using hφ
  let f : S → ℝ := fun s => ∑' n : ℕ, (1 - φ n s)
  have hlocal_eq (m : ℕ) {s : S} (hs : s ∈ interior (K m)) :
      f s = ∑ n ∈ Finset.range m, (1 - φ n s) := by
    refine tsum_eq_sum fun n hn => ?_
    have hmn : m ≤ n := not_lt.1 (by simpa [Finset.mem_range] using hn)
    have hsm : s ∈ K n := K.subset hmn (interior_subset hs)
    rw [hφ_one n s hsm, sub_self]
  have hsm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ f := fun s => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_eq ▸ mem_univ s)
    have hs_int : s ∈ interior (K (m + 1)) := K.subset_interior_succ m hm
    have hev : f =ᶠ[𝓝 s] fun q => ∑ n ∈ Finset.range (m + 1), (1 - φ n q) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hs_int) fun q hq => hlocal_eq (m + 1) hq
    exact (ContMDiffAt.sum fun n _ => contMDiffAt_const.sub (hφ_sm n s)).congr_of_eventuallyEq hev
  have hnn (s : S) : 0 ≤ f s := by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_eq ▸ mem_univ s)
    rw [hlocal_eq (m + 1) (K.subset_interior_succ m hm)]
    exact Finset.sum_nonneg fun n _ => sub_nonneg.2 (hφ_bd n s).2
  have hprop (n : ℕ) (s : S) (hlt : f s < (n : ℝ) + 1) : s ∈ K (n + 1) := by
    by_contra hnot
    obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_eq ▸ mem_univ s)
    have hnm : n + 1 ≤ m + 1 := by
      by_contra h; push Not at h
      exact hnot (K.subset (by omega) hm)
    have hsum_eq := hlocal_eq (m + 1) (K.subset_interior_succ m hm)
    have hge : ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range (m + 1), (1 - φ k s) := by
      have hsub : Finset.range (n + 1) ⊆ Finset.range (m + 1) := Finset.range_mono hnm
      have h1 : ∑ k ∈ Finset.range (n + 1), (1 - φ k s) = (n : ℝ) + 1 := by
        have hk (k : ℕ) (hk_mem : k ∈ Finset.range (n + 1)) : 1 - φ k s = 1 := by
          have hk_le : k + 1 ≤ n + 1 := Finset.mem_range.1 hk_mem
          have hnot_int : s ∉ interior (K (k + 1)) := fun h =>
            hnot (K.subset hk_le (interior_subset h))
          rw [hφ_zero k s hnot_int, sub_zero]
        rw [Finset.sum_congr rfl hk]
        simp
      rw [← h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sub_nonneg.2 (hφ_bd k s).2
    linarith [hsum_eq, hge, hlt]
  exact ⟨f, hsm, hnn, hprop⟩

omit [T2Space S] [SecondCountableTopology S] [Nonempty S] in
/-- Uniform gradient bound on a smooth scalar function `f` over a compact set `L`
with respect to a Riemannian metric `g` on `S`. -/
private theorem exists_gradient_bound_on_compact
    (g : PseudoRiemannianMetric I₃ S) (hg_pos : ∀ s v, v ≠ 0 → 0 < g.form s v v)
    {f : S → ℝ} (hf : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ f)
    {L : Set S} (hL : IsCompact L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ L, ∀ v : TangentSpace I₃ s,
      (id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)) ^ 2 ≤ C ^ 2 * g.form s v v := by
  classical
  have hlocal (x : S) (_hx : x ∈ L) :
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∃ Cx : ℝ, 1 ≤ Cx ∧
        ∀ s ∈ U, ∀ v : TangentSpace I₃ s,
          (id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)) ^ 2 ≤ Cx ^ 2 * g.form s v v := by
    let c := chartAt Vec3 x
    have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas x
    have hxc : x ∈ c.source := mem_chart_source Vec3 x
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 c.open_target (c x) (c.map_source hxc)
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hcb_sub : Metric.closedBall (c x) r ⊆ c.target := fun y hy =>
      hR_sub (by rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; dsimp only [r] at hy; linarith)
    let K : Set (Vec3 × Vec3) := Metric.closedBall (c x) r ×ˢ Metric.sphere (0 : Vec3) 1
    have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hK_ne : K.Nonempty := by
      refine ⟨(c x, EuclideanSpace.single (0 : Fin 3) 1), Metric.mem_closedBall_self hr_pos.le, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)]
    let gC (p : Vec3 × Vec3) : ℝ :=
      AtlasChart.metricInChart g c p.1 p.2 p.2
    let dfC (p : Vec3 × Vec3) : ℝ := fderiv ℝ (f ∘ c.symm) p.1 p.2
    have hgC_cont : ContinuousOn gC K := by
      have hG : ContinuousOn (fun y : Vec3 => AtlasChart.metricInChart g c y) c.target :=
        (AtlasChart.metricInChart_smooth g c hc).continuousOn
      have hfun : ContinuousOn (fun p : Vec3 × Vec3 =>
          (AtlasChart.metricInChart g c p.1) p.2 p.2)
          (c.target ×ˢ univ) :=
        ((hG.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd).clm_apply continuousOn_snd
      exact hfun.mono fun _ h => ⟨hcb_sub h.1, mem_univ _⟩
    have hdfC_cont : ContinuousOn (fun p : Vec3 × Vec3 => (dfC p) ^ 2) K := by
      have hfc : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target := fun y hy =>
        ((hf (c.symm y)).comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt
      have hfd : ContinuousOn (fun y : Vec3 => fderiv ℝ (f ∘ c.symm) y) c.target :=
        fun y hy => ((hfc.contDiffAt (c.open_target.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun p : Vec3 × Vec3 => (fderiv ℝ (f ∘ c.symm) p.1 p.2) ^ 2)
          (c.target ×ˢ univ) :=
        ((hfd.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd).pow 2
      exact h1.mono fun _ h => ⟨hcb_sub h.1, mem_univ _⟩
    obtain ⟨p_min, hp_min, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hgC_cont
    obtain ⟨p_max, hp_max, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hdfC_cont
    have hm_pos : 0 < gC p_min := by
      have hne_w : p_min.2 ≠ 0 := by
        intro h0; have := hp_min.2; rw [h0, Metric.mem_sphere, dist_self] at this; norm_num at this
      have hne_v : AtlasChart.field c p_min.2 (c.symm p_min.1) ≠ 0 := fun h0 => by
        have := congrArg (mfderiv I₃ I₃ c (c.symm p_min.1)) h0
        rw [AtlasChart.push_field c hc p_min.2 (c.map_target (hcb_sub hp_min.1)), map_zero] at this
        exact hne_w this
      exact hg_pos (c.symm p_min.1) _ hne_v
    let Cx : ℝ := max 1 (Real.sqrt (max 0 (dfC p_max ^ 2) / gC p_min))
    refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) r,
      c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball,
      ⟨hxc, Metric.mem_ball_self hr_pos⟩, Cx, le_max_left _ _, fun s ⟨hss, hsb⟩ v => ?_⟩
    let w : Vec3 := mfderiv I₃ I₃ c s v
    have hcs_cb : c s ∈ Metric.closedBall (c x) r := Metric.ball_subset_closedBall hsb
    have hv_eq : AtlasChart.field c w (c.symm (c s)) = v := by
      have hA := AtlasChart.deriv_invertible c hc hss
      have hleft : c.symm (c s) = s := c.left_inv hss
      have hfield : AtlasChart.field c w s = v := by
        apply hA.injective
        rw [AtlasChart.push_field c hc w hss]
      exact (show AtlasChart.field c w (c.symm (c s)) = AtlasChart.field c w s by rw [hleft]).trans hfield
    have hdf_eq : id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v) = dfC (c s, w) := by
      have hfc_sm : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ) ∞ (f ∘ c.symm) (c s) :=
        (hf (c.symm (c s))).comp (c s) (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hss))
      have hev : (f ∘ c.symm) ∘ c =ᶠ[𝓝 s] f :=
        Filter.mem_of_superset (c.open_source.mem_nhds hss) fun q hq => by
          show f (c.symm (c q)) = f q; rw [c.left_inv hq]
      have hch := mfderiv_comp_apply s (hfc_sm.mdifferentiableAt (by simp))
        ((contMDiffAt_of_mem_maximalAtlas hc hss).mdifferentiableAt (by simp)) v
      rw [hev.mfderiv_eq (I := I₃) (I' := 𝓘(ℝ, ℝ)), mfderiv_eq_fderiv] at hch
      exact hch
    have hg_eq : g.form s v v = gC (c s, w) := by
      change g.form s v v = g.form (c.symm (c s)) (AtlasChart.field c w (c.symm (c s)))
        (AtlasChart.field c w (c.symm (c s)))
      rw [hv_eq, c.left_inv hss]
    rw [hdf_eq, hg_eq]
    by_cases hw : w = 0
    · simp [hw, dfC, gC]
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      let u : Vec3 := ‖w‖⁻¹ • w
      have hu_sph : u ∈ Metric.sphere (0 : Vec3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hnw_pos), inv_mul_cancel₀ hnw_pos.ne']
      have hw_eq : w = ‖w‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
      have hg_hom : gC (c s, w) = ‖w‖ ^ 2 * gC (c s, u) := by
        dsimp only [gC]
        conv_lhs => rw [hw_eq]
        rw [(AtlasChart.metricInChart g c (c s)).map_smul ‖w‖ u, smul_apply,
            (AtlasChart.metricInChart g c (c s) u).map_smul ‖w‖ u,
            smul_eq_mul, smul_eq_mul]; ring
      have hd_hom : (dfC (c s, w)) ^ 2 = ‖w‖ ^ 2 * (dfC (c s, u)) ^ 2 := by
        dsimp only [dfC]
        conv_lhs => rw [hw_eq]
        rw [map_smul, smul_eq_mul]; ring
      have hcsu_mem : (c s, u) ∈ K := ⟨hcs_cb, hu_sph⟩
      have hgm : gC p_min ≤ gC (c s, u) := hmin hcsu_mem
      have hdm : (dfC (c s, u)) ^ 2 ≤ (dfC p_max) ^ 2 := hmax hcsu_mem
      have hC_sq : max 0 (dfC p_max ^ 2) / gC p_min ≤ Cx ^ 2 := by
        set r0 := Real.sqrt (max 0 (dfC p_max ^ 2) / gC p_min)
        have h1 : r0 ≤ Cx := le_max_right _ _
        have hnn : 0 ≤ max 0 (dfC p_max ^ 2) / gC p_min :=
          div_nonneg (le_max_left _ _) hm_pos.le
        calc max 0 (dfC p_max ^ 2) / gC p_min
            = r0 ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ Cx ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hbound_u : (dfC (c s, u)) ^ 2 ≤ Cx ^ 2 * gC (c s, u) := by
        have h2 : dfC p_max ^ 2 / gC p_min ≤ Cx ^ 2 :=
          (div_le_div_of_nonneg_right (le_max_right 0 _) hm_pos.le).trans hC_sq
        calc (dfC (c s, u)) ^ 2
            ≤ dfC p_max ^ 2 := hdm
          _ = (dfC p_max ^ 2 / gC p_min) * gC p_min :=
              (div_mul_cancel₀ _ hm_pos.ne').symm
          _ ≤ Cx ^ 2 * gC (c s, u) :=
              mul_le_mul h2 hgm hm_pos.le (sq_nonneg Cx)
      rw [hd_hom, hg_hom, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hbound_u (sq_nonneg ‖w‖)
  choose U hU_open hxU Cx hCx_ge hbound using hlocal
  obtain ⟨F, hF_cov⟩ := hL.elim_nhds_subcover' (fun x hx => U x hx)
    (fun x hx => (hU_open x hx).mem_nhds (hxU x hx))
  by_cases hF_ne : F.Nonempty
  · let C := F.sup' hF_ne fun p => Cx p.1 p.2
    refine ⟨C, ?_, fun s hs v => ?_⟩
    · obtain ⟨p, hp⟩ := hF_ne
      exact (hCx_ge p.1 p.2).trans (Finset.le_sup' (fun q => Cx q.1 q.2) hp)
    · obtain ⟨p, hpF, hsp⟩ := mem_iUnion₂.1 (hF_cov hs)
      have hle : Cx p.1 p.2 ≤ C := Finset.le_sup' (fun q => Cx q.1 q.2) hpF
      have hg_nn : 0 ≤ g.form s v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (hg_pos s v hv).le
      exact (hbound p.1 p.2 s hsp v).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hCx_ge p.1 p.2]) hle 2) hg_nn)
  · exact ⟨1, le_rfl, fun s hs => absurd (mem_iUnion₂.1 (hF_cov hs) |> fun ⟨p, hp, _⟩ => ⟨p, hp⟩) hF_ne⟩

/-- Spatial part of the glued Gaussian metric bilinear form at `(t, s) ∈ ℝ × S`. -/
private def sliceQuad {a : VacuumInitialData Vec3 S} (A : WholeSliceRealization a)
    (z : ℝ × S) (v : TangentSpace I₃ z.2) : ℝ :=
  A.B z (mfderiv I₃ I₄ (Prod.mk z.1) z.2 v) (mfderiv I₃ I₄ (Prod.mk z.1) z.2 v)

omit [T2Space S] [SecondCountableTopology S] [Nonempty S] in
/-- Evaluate `sliceQuad` inside a local Gaussian patch chart. -/
private theorem sliceQuad_in_patch {a : VacuumInitialData Vec3 S} (A : WholeSliceRealization a)
    (i : S) {z : ℝ × S} (hz : z ∈ (A.P i).domain) (heq : A.B z = (A.P i).form z)
    (v : TangentSpace I₃ z.2) :
    sliceQuad A z v =
      matrixPair4 ((A.P i).h (productChart (A.P i).c z))
        (splitChart.symm (0, mfderiv I₃ I₃ (A.P i).c z.2 v))
        (splitChart.symm (0, mfderiv I₃ I₃ (A.P i).c z.2 v)) := by
  have hcs : z.2 ∈ (A.P i).c.source := by
    have h1 := hz.1; rw [productChart_source] at h1; exact h1
  have hC := productChart_mem_maximalAtlas (A.P i).c (A.P i).atlas_mem
  have hL : ContinuousLinearMap.inr ℝ ℝ Vec3 = (ContinuousLinearMap.inr ℝ ℝ Vec3) := rfl
  let L : Vec3 →L[ℝ] Vec4 := splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Vec3)
  have hcomp : (productChart (A.P i).c : ℝ × S → Vec4) ∘ Prod.mk z.1 =
      (fun y : Vec3 => splitChart.symm (z.1, y)) ∘ (A.P i).c := rfl
  have hmf : mfderiv I₄ I₄ (productChart (A.P i).c : ℝ × S → Vec4) z
      (mfderiv I₃ I₄ (Prod.mk z.1) z.2 v) = splitChart.symm (0, mfderiv I₃ I₃ (A.P i).c z.2 v) := by
    have haff : (fun y : Vec3 => splitChart.symm (z.1, y)) =
        fun y : Vec3 => splitChart.symm (z.1, 0) + L y := funext fun y => by
      change splitChart.symm (z.1, y) = splitChart.symm (z.1, 0) + splitChart.symm (0, y)
      rw [← map_add]; simp
    have hmk_md : MDifferentiableAt I₃ I₄ (Prod.mk z.1) z.2 := by
      rw [mdifferentiableAt_iff]
      refine ⟨(continuous_const.prodMk continuous_id).continuousAt, ?_⟩
      let cs := chartAt Vec3 z.2
      have hcs0 : z.2 ∈ cs.source := mem_chart_source Vec3 z.2
      have hev : (extChartAt I₄ z ∘ Prod.mk z.1 ∘ (extChartAt I₃ z.2).symm) =ᶠ[𝓝 (cs z.2)]
          fun y : Vec3 => splitChart.symm (z.1, y) :=
        Filter.mem_of_superset (cs.open_target.mem_nhds (cs.map_source hcs0)) fun y hy => by
          change splitChart.symm (z.1, cs (cs.symm y)) = splitChart.symm (z.1, y)
          rw [cs.right_inv hy]
      have hdiff : DifferentiableAt ℝ (fun y : Vec3 => splitChart.symm (z.1, y)) (cs z.2) := by
        rw [haff]; exact (differentiableAt_const _).add L.differentiableAt
      exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
    have h1 := mfderiv_comp_apply (I := I₃) (I' := I₄) (I'' := I₄) z.2
      ((contMDiffAt_of_mem_maximalAtlas hC hz.1).mdifferentiableAt (by simp))
      hmk_md v
    rw [← h1, hcomp]
    have h2 : MDifferentiableAt I₃ I₄ (fun y : Vec3 => splitChart.symm (z.1, y)) ((A.P i).c z.2) := by
      rw [haff]; exact (differentiableAt_const _ |>.add L.differentiableAt).mdifferentiableAt
    have h3 : MDifferentiableAt I₃ I₃ ((A.P i).c : S → Vec3) z.2 :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) (A.P i).atlas_mem) hcs).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply z.2 h2 h3 v, mfderiv_eq_fderiv, haff,
        fderiv_const_add, L.fderiv]
    rfl
  change A.B z _ _ = _
  rw [heq]
  change matrixPair4 ((A.P i).h (productChart (A.P i).c z))
    (mfderiv I₄ I₄ (productChart (A.P i).c : ℝ × S → Vec4) z (mfderiv I₃ I₄ (Prod.mk z.1) z.2 v))
    (mfderiv I₄ I₄ (productChart (A.P i).c : ℝ × S → Vec4) z (mfderiv I₃ I₄ (Prod.mk z.1) z.2 v)) = _
  rw [hmf]

omit [T2Space S] [SecondCountableTopology S] [Nonempty S] in
/-- On any compact `L ⊆ S`, there is a uniform time half-width `ε > 0` such that
`[-ε, ε] × L ⊆ A.N` and `(1/4) a.metric ≤ sliceQuad` on `[-ε, ε] × L`. -/
private theorem exists_time_width_on_compact {a : VacuumInitialData Vec3 S}
    (A : WholeSliceRealization a) {L : Set S} (hL : IsCompact L) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (-ε) ε ×ˢ L ⊆ (A.N : Set (ℝ × S)) ∧
      ∀ t ∈ Icc (-ε) ε, ∀ s ∈ L, ∀ v : TangentSpace I₃ s,
        (1 / 4 : ℝ) * a.metric.form s v v ≤ sliceQuad A (t, s) v := by
  classical
  have hlocal (x : S) (_hx : x ∈ L) :
      ∃ (U : Set S) (εx : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < εx ∧
        Icc (-εx) εx ×ˢ U ⊆ (A.N : Set (ℝ × S)) ∧
        ∀ t ∈ Icc (-εx) εx, ∀ s ∈ U, ∀ v : TangentSpace I₃ s,
          (1 / 4 : ℝ) * a.metric.form s v v ≤ sliceQuad A (t, s) v := by
    obtain ⟨i, hi_dom, hi_eq⟩ := A.local_rep (0, x) (A.covers x)
    let P := A.P i
    have hxc : x ∈ P.c.source := by
      have h1 := hi_dom.1; rw [productChart_source] at h1; exact h1
    have hbox_mem : (0, P.c x) ∈ Ioo (-P.δ) P.δ ×ˢ P.W := by
      have h2 := hi_dom.2
      change splitChart (splitChart.symm (0, P.c x)) ∈ Ioo (-P.δ) P.δ ×ˢ P.W at h2
      rwa [splitChart.apply_symm_apply] at h2
    have hopen_eq : ∃ V : Set (ℝ × S), IsOpen V ∧ (0, x) ∈ V ∧ V ⊆ (A.N : Set (ℝ × S)) ∧
        V ⊆ P.domain ∧ ∀ z ∈ V, A.B z = P.form z := by
      obtain ⟨V₁, hV₁_eq, hV₁_open, hV₁_mem⟩ := mem_nhds_iff.1 hi_eq
      refine ⟨V₁ ∩ A.N ∩ P.domain, (hV₁_open.inter A.N.isOpen).inter P.open_domain,
        ⟨⟨hV₁_mem, A.covers x⟩, hi_dom⟩, fun _ h => h.1.2, fun _ h => h.2, fun z hz => hV₁_eq hz.1.1⟩
    obtain ⟨V, hV_open, hV_mem, hV_N, hV_dom, hV_eq⟩ := hopen_eq
    obtain ⟨Vt, Vs, hVt_open, hVs_open, h0_Vt, hx_Vs, hVprod⟩ := isOpen_prod_iff.1 hV_open 0 x hV_mem
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.1 hVt_open 0 h0_Vt
    have hW_open : IsOpen (P.c.target ∩ P.c.symm ⁻¹' Vs) :=
      P.c.continuousOn_symm.isOpen_inter_preimage P.c.open_target hVs_open
    have hcx_mem : P.c x ∈ P.c.target ∩ P.c.symm ⁻¹' Vs :=
      ⟨P.c.map_source hxc, by show P.c.symm (P.c x) ∈ Vs; rw [P.c.left_inv hxc]; exact hx_Vs⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 hW_open (P.c x) hcx_mem
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hcb_sub : Metric.closedBall (P.c x) r ⊆ P.c.target ∩ P.c.symm ⁻¹' Vs := fun y hy =>
      hR_sub (by rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; dsimp only [r] at hy; linarith)
    let K : Set (Vec3 × Vec3) := Metric.closedBall (P.c x) r ×ˢ Metric.sphere (0 : Vec3) 1
    have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hK_ne : K.Nonempty := by
      refine ⟨(P.c x, EuclideanSpace.single (0 : Fin 3) 1), Metric.mem_closedBall_self hr_pos.le, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)]
    let qF (t : ℝ) (y : Vec3) (w : Vec3) : ℝ :=
      matrixPair4 (P.h (splitChart.symm (t, y))) (splitChart.symm (0, w)) (splitChart.symm (0, w))
    let qFu (p : ℝ × Vec3 × Vec3) : ℝ := qF p.1 p.2.1 p.2.2
    have hbox_sub : Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ Metric.closedBall (P.c x) r ⊆
        Ioo (-P.δ) P.δ ×ˢ P.W := fun ⟨t, y⟩ ⟨ht, hy⟩ => by
      have htp : (t, P.c.symm y) ∈ V := hVprod ⟨hε₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩), (hcb_sub hy).2⟩
      have hd := (hV_dom htp).2
      change splitChart (splitChart.symm (t, P.c (P.c.symm y))) ∈ Ioo (-P.δ) P.δ ×ˢ P.W at hd
      rwa [splitChart.apply_symm_apply, P.c.right_inv (hcb_sub hy).1] at hd
    have hqF_cont : ContinuousOn qFu (Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ K) := by
      have hh_cont : ContinuousOn (fun z : Vec4 => matrixPair4 (P.h z)) (box P.δ P.W) := by
        have hcomp : ContinuousOn (fun z : Vec4 => fun μ ν : Fin 4 => P.h z μ ν) (box P.δ P.W) :=
          continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => (P.vacuum.smooth μ ν).continuousOn
        exact matrixPair4.continuous.comp_continuousOn hcomp
      have hmap : Continuous (fun p : ℝ × Vec3 × Vec3 => splitChart.symm (p.1, p.2.1)) :=
        splitChart.symm.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hw : Continuous (fun p : ℝ × Vec3 × Vec3 => splitChart.symm (0, p.2.2)) :=
        splitChart.symm.continuous.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))
      have hm_cont : ContinuousOn (fun p : ℝ × Vec3 × Vec3 => matrixPair4 (P.h (splitChart.symm (p.1, p.2.1))))
          (Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ K) :=
        hh_cont.comp hmap.continuousOn fun p hp => by
          show splitChart (splitChart.symm (p.1, p.2.1)) ∈ Ioo (-P.δ) P.δ ×ˢ P.W
          rw [splitChart.apply_symm_apply]
          exact hbox_sub ⟨hp.1, hp.2.1⟩
      exact (hm_cont.clm_apply hw.continuousOn).clm_apply hw.continuousOn
    have h0I : (0 : ℝ) ∈ Icc (-(ε₁ / 2)) (ε₁ / 2) :=
      ⟨by linarith only [hε₁_pos], by linarith only [hε₁_pos]⟩
    have hpos_0 : ∀ p ∈ K, 0 < qF 0 p.1 p.2 := fun p hp => by
      have hne : p.2 ≠ 0 := by
        intro h0; have := hp.2; rw [h0, Metric.mem_sphere, dist_self] at this; norm_num at this
      have hmem : splitChart (splitChart.symm (0, p.1)) ∈ Ioo (-P.δ) P.δ ×ˢ P.W := by
        rw [splitChart.apply_symm_apply]; exact hbox_sub ⟨h0I, hp.1⟩
      exact P.block.positive (splitChart.symm (0, p.1)) hmem p.2 hne
    let bad : Set (ℝ × Vec3 × Vec3) :=
      {p ∈ Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ K | qFu p ≤ (1 / 4 : ℝ) * qFu (0, p.2)}
    have hq0_cont : ContinuousOn (fun p : ℝ × Vec3 × Vec3 => qFu (0, p.2))
        (Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ K) :=
      hqF_cont.comp (continuous_const.prodMk continuous_snd).continuousOn fun _ hp =>
        ⟨h0I, hp.2⟩
    have hbad_cpt : IsCompact bad := by
      have hdom_cpt : IsCompact (Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ K) := isCompact_Icc.prod hK_cpt
      have hcl : IsClosed bad := by
        have h := (hqF_cont.sub ((continuousOn_const (c := (1 / 4 : ℝ))).mul hq0_cont)).preimage_isClosed_of_isClosed
          hdom_cpt.isClosed (isClosed_Iic (a := (0 : ℝ)))
        have heq : (Icc (-(ε₁ / 2)) (ε₁ / 2) ×ˢ K) ∩
            (fun p => qFu p - (1 / 4 : ℝ) * qFu (0, p.2)) ⁻¹' Iic 0 = bad := by
          ext p; change (p ∈ _ ∧ qFu p - _ ≤ 0) ↔ (p ∈ _ ∧ qFu p ≤ _); simp
        exact heq ▸ h
      exact hdom_cpt.of_isClosed_subset hcl (fun _ h => h.1)
    have hεx_ex : ∃ εx : ℝ, 0 < εx ∧ εx ≤ ε₁ / 2 ∧
        ∀ t ∈ Icc (-εx) εx, ∀ p ∈ K, (1 / 4 : ℝ) * qF 0 p.1 p.2 ≤ qF t p.1 p.2 := by
      by_cases hne : bad.Nonempty
      · obtain ⟨p_min, hp_min, hmin⟩ := hbad_cpt.exists_isMinOn hne (continuous_fst.abs.continuousOn)
        have ht_pos : 0 < |p_min.1| := by
          by_contra h; push Not at h
          have ht0 : p_min.1 = 0 := abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
          have hle : qF p_min.1 p_min.2.1 p_min.2.2 ≤ (1 / 4 : ℝ) * qF 0 p_min.2.1 p_min.2.2 := hp_min.2
          rw [ht0] at hle
          linarith [hpos_0 p_min.2 hp_min.1.2]
        refine ⟨min (|p_min.1| / 2) (ε₁ / 2), lt_min (half_pos ht_pos) (half_pos hε₁_pos), min_le_right _ _,
          fun t ht p hp => ?_⟩
        by_contra hlt; push Not at hlt
        have hmem : (t, p) ∈ bad :=
          ⟨⟨⟨by linarith [ht.1, min_le_right (|p_min.1| / 2) (ε₁ / 2)],
             by linarith [ht.2, min_le_right (|p_min.1| / 2) (ε₁ / 2)]⟩, hp⟩, hlt.le⟩
        have habs := hmin hmem
        change |p_min.1| ≤ |t| at habs
        have htabs : |t| ≤ min (|p_min.1| / 2) (ε₁ / 2) := abs_le.2 ht
        linarith [min_le_left (|p_min.1| / 2) (ε₁ / 2)]
      · exact ⟨ε₁ / 2, half_pos hε₁_pos, le_rfl, fun t ht p hp => by
          by_contra hlt; push Not at hlt
          exact hne ⟨(t, p), ⟨ht, hp⟩, hlt.le⟩⟩
    obtain ⟨εx, hεx_pos, hεx_le, hq_bound⟩ := hεx_ex
    refine ⟨P.c.source ∩ P.c ⁻¹' Metric.ball (P.c x) r, εx,
      P.c.continuousOn.isOpen_inter_preimage P.c.open_source Metric.isOpen_ball,
      ⟨hxc, Metric.mem_ball_self hr_pos⟩, hεx_pos,
      fun ⟨t, s⟩ ⟨ht, hs⟩ => hV_N (hVprod ⟨hε₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩), by
        have := (hcb_sub (Metric.ball_subset_closedBall hs.2)).2
        rwa [mem_preimage, P.c.left_inv hs.1] at this⟩),
      fun t ht s hs v => ?_⟩
    have htp : (t, s) ∈ V := hVprod ⟨hε₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩), by
      have := (hcb_sub (Metric.ball_subset_closedBall hs.2)).2
      rwa [mem_preimage, P.c.left_inv hs.1] at this⟩
    have h0p : (0, s) ∈ V := hVprod ⟨h0_Vt, by
      have := (hcb_sub (Metric.ball_subset_closedBall hs.2)).2
      rwa [mem_preimage, P.c.left_inv hs.1] at this⟩
    have hsq_t : sliceQuad A (t, s) v = qF t (P.c s) (mfderiv I₃ I₃ P.c s v) := by
      exact sliceQuad_in_patch A i (hV_dom htp) (hV_eq (t, s) htp) v
    have hsq_0 : a.metric.form s v v = qF 0 (P.c s) (mfderiv I₃ I₃ P.c s v) := by
      have : Nonempty S := ⟨s⟩
      have hff := A.first_form s v v
      have h := sliceQuad_in_patch A i (hV_dom h0p) (hV_eq (0, s) h0p) v
      have hpair : A.G.sliceFlat I₃ A.marking.map s v v = sliceQuad A (0, s) v := by
        change A.G.form (wholeSlice A.N A.covers s)
          (mfderiv I₃ I₄ (wholeSlice A.N A.covers) s v)
          (mfderiv I₃ I₄ (wholeSlice A.N A.covers) s v) =
          A.B (0, s) (mfderiv I₃ I₄ (Prod.mk (0 : ℝ)) s v) (mfderiv I₃ I₄ (Prod.mk (0 : ℝ)) s v)
        rw [A.metric_eq]; unfold restrictForm
        have hch := mfderiv_comp_apply s
          ((contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
          ((wholeSlice_embedded A.N A.covers).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) v
        change A.B (0, s) (mfderiv I₄ I₄ (Subtype.val : A.N → ℝ × S) (wholeSlice A.N A.covers s)
            (mfderiv I₃ I₄ (wholeSlice A.N A.covers) s v))
          (mfderiv I₄ I₄ (Subtype.val : A.N → ℝ × S) (wholeSlice A.N A.covers s)
            (mfderiv I₃ I₄ (wholeSlice A.N A.covers) s v)) = _
        have hval : (Subtype.val : A.N → ℝ × S) ∘ wholeSlice A.N A.covers = Prod.mk (0 : ℝ) := rfl
        rw [← hch, hval]
      rw [← hff, hpair]
      exact h
    rw [hsq_t, hsq_0]
    let w : Vec3 := mfderiv I₃ I₃ P.c s v
    by_cases hw : w = 0
    · have h0 : splitChart.symm (0, (0 : Vec3)) = 0 := map_zero splitChart.symm
      change (1 / 4 : ℝ) * qF 0 (P.c s) w ≤ qF t (P.c s) w
      simp [qF, hw, h0]
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      let u : Vec3 := ‖w‖⁻¹ • w
      have hu_sph : u ∈ Metric.sphere (0 : Vec3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hnw_pos), inv_mul_cancel₀ hnw_pos.ne']
      have hw_eq : w = ‖w‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
      have hhom (τ : ℝ) : qF τ (P.c s) w = ‖w‖ ^ 2 * qF τ (P.c s) u := by
        dsimp only [qF]
        conv_lhs => rw [hw_eq]
        have hs0 : splitChart.symm (0, ‖w‖ • u) = ‖w‖ • splitChart.symm (0, u) := by
          rw [← map_smul]; congr 1; simp
        rw [hs0, (matrixPair4 (P.h (splitChart.symm (τ, P.c s)))).map_smul ‖w‖ _, smul_apply,
            (matrixPair4 (P.h (splitChart.symm (τ, P.c s))) _).map_smul ‖w‖ _,
            smul_eq_mul, smul_eq_mul]; ring
      rw [hhom t, hhom 0]
      have hb := hq_bound t ht (P.c s, u) ⟨Metric.ball_subset_closedBall hs.2, hu_sph⟩
      nlinarith [sq_nonneg ‖w‖, hb]
  choose U εx hU_open hxU hεx_pos hU_N hU_bd using hlocal
  obtain ⟨F, hF_cov⟩ := hL.elim_nhds_subcover' (fun x hx => U x hx)
    (fun x hx => (hU_open x hx).mem_nhds (hxU x hx))
  by_cases hF_ne : F.Nonempty
  · let ε : ℝ := F.inf' hF_ne fun p => εx p.1 p.2
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hF_ne).2 fun p _ => hεx_pos p.1 p.2
    refine ⟨ε, hε_pos, fun ⟨t, s⟩ ⟨ht, hs⟩ => ?_, fun t ht s hs v => ?_⟩
    · obtain ⟨p, hpF, hsp⟩ := mem_iUnion₂.1 (hF_cov hs)
      have hle : ε ≤ εx p.1 p.2 := Finset.inf'_le (fun q => εx q.1 q.2) hpF
      exact hU_N p.1 p.2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hsp⟩
    · obtain ⟨p, hpF, hsp⟩ := mem_iUnion₂.1 (hF_cov hs)
      have hle : ε ≤ εx p.1 p.2 := Finset.inf'_le (fun q => εx q.1 q.2) hpF
      exact hU_bd p.1 p.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hsp v
  · exact ⟨1, one_pos,
      fun ⟨_, s⟩ ⟨_, hs⟩ => absurd (mem_iUnion₂.1 (hF_cov hs) |> fun ⟨p, hp, _⟩ => ⟨p, hp⟩) hF_ne,
      fun _ _ s hs => absurd (mem_iUnion₂.1 (hF_cov hs) |> fun ⟨p, hp, _⟩ => ⟨p, hp⟩) hF_ne⟩

omit [T2Space S] [SecondCountableTopology S] [Nonempty S] in
/-- Uniform lower bound on a Riemannian metric in a chart over a closed ball. -/
private theorem exists_riemannian_lower_bound (g : PseudoRiemannianMetric I₃ S)
    (hg_pos : ∀ s v, v ≠ 0 → 0 < g.form s v v)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {x₀ : Vec3} {r : ℝ} (hr : 0 < r) (hcb : Metric.closedBall x₀ r ⊆ c.target) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s ∈ c.source, c s ∈ Metric.closedBall x₀ r →
      ∀ v : TangentSpace I₃ s, c₀ * ‖id (α := Vec3) (mfderiv I₃ I₃ c s v)‖ ^ 2 ≤ g.form s v v := by
  let K : Set (Vec3 × Vec3) := Metric.closedBall x₀ r ×ˢ Metric.sphere (0 : Vec3) 1
  have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hK_ne : K.Nonempty := by
    refine ⟨(x₀, EuclideanSpace.single (0 : Fin 3) 1), Metric.mem_closedBall_self hr.le, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)]
  let gC (p : Vec3 × Vec3) : ℝ :=
    (AtlasChart.metricInChart g c p.1) p.2 p.2
  have hgC_cont : ContinuousOn gC K :=
    ((((AtlasChart.metricInChart_smooth g c hc).continuousOn.comp
      continuousOn_fst (fun _ h => hcb h.1)).clm_apply continuousOn_snd).clm_apply continuousOn_snd)
  obtain ⟨p_min, hp_min, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hgC_cont
  have hc₀_pos : 0 < gC p_min := by
    have hne_w : p_min.2 ≠ 0 := by
      intro h0; have := hp_min.2; rw [h0, Metric.mem_sphere, dist_self] at this; norm_num at this
    have hne_v : AtlasChart.field c p_min.2 (c.symm p_min.1) ≠ 0 := fun h0 => by
      have := congrArg (mfderiv I₃ I₃ c (c.symm p_min.1)) h0
      rw [AtlasChart.push_field c hc p_min.2 (c.map_target (hcb hp_min.1)), map_zero] at this
      exact hne_w this
    exact hg_pos (c.symm p_min.1) _ hne_v
  refine ⟨gC p_min, hc₀_pos, fun s hss hcs v => ?_⟩
  let w : Vec3 := mfderiv I₃ I₃ c s v
  have hg_eq : g.form s v v = gC (c s, w) := by
    change g.form s v v =
      g.form (c.symm (c s)) ((mfderiv I₃ I₃ c (c.symm (c s))).inverse w)
        ((mfderiv I₃ I₃ c (c.symm (c s))).inverse w)
    have hleft : c.symm (c s) = s := c.left_inv hss
    have hA := AtlasChart.deriv_invertible c hc hss
    have hinv : AtlasChart.field c w s = v := by
      apply hA.injective; rw [AtlasChart.push_field c hc w hss]
    change g.form s v v = g.form (c.symm (c s)) (AtlasChart.field c w (c.symm (c s)))
      (AtlasChart.field c w (c.symm (c s)))
    rw [hleft, hinv]
  rw [hg_eq]
  by_cases hw : w = 0
  · have h0 : id (α := Vec3) (mfderiv I₃ I₃ c s v) = 0 := hw
    simp [gC, hw, h0]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
    let u : Vec3 := ‖w‖⁻¹ • w
    have hu : u ∈ Metric.sphere (0 : Vec3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hnw), inv_mul_cancel₀ hnw.ne']
    have hw_eq : w = ‖w‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]
    have hhom : gC (c s, w) = ‖w‖ ^ 2 * gC (c s, u) := by
      dsimp only [gC]
      conv_lhs => rw [hw_eq]
      rw [(AtlasChart.metricInChart g c (c s)).map_smul ‖w‖ u, smul_apply,
          (AtlasChart.metricInChart g c (c s) u).map_smul ‖w‖ u,
          smul_eq_mul, smul_eq_mul]; ring
    rw [hhom, mul_comm (gC p_min)]
    have hm : gC p_min ≤ gC (c s, u) := hmin ⟨hcs, hu⟩
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg ‖w‖)

/-- Integrate `‖deriv cs_fn‖ ≤ M * deriv t_fn` on a compact interval `[a, b]`. -/
private theorem chart_lip_of_deriv_bd {a b M : ℝ} (hab : a ≤ b)
    {cs_fn : ℝ → Vec3} {t_fn : ℝ → ℝ}
    (hcs_sm : ∀ w ∈ Icc a b, ContDiffAt ℝ ∞ cs_fn w)
    (ht_sm : ∀ w ∈ Icc a b, ContDiffAt ℝ ∞ t_fn w)
    (hbd : ∀ w ∈ Icc a b, ‖deriv cs_fn w‖ ≤ M * deriv t_fn w) :
    ‖cs_fn b - cs_fn a‖ ≤ M * (t_fn b - t_fn a) := by
  have hcs_d_cont : ContinuousOn (deriv cs_fn) (Icc a b) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun ⟨w, hw⟩ =>
      ((((hcs_sm w hw).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const).comp continuous_subtype_val.continuousAt))
  have ht_d_cont : ContinuousOn (deriv t_fn) (Icc a b) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun ⟨w, hw⟩ =>
      ((((ht_sm w hw).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const).comp continuous_subtype_val.continuousAt))
  have h1 : cs_fn b - cs_fn a = ∫ w in a..b, deriv cs_fn w :=
    (intervalIntegral.integral_deriv_eq_sub
      (fun w hw => (hcs_sm w (by rwa [uIcc_of_le hab] at hw)).differentiableAt (by simp))
      (hcs_d_cont.mono (by rw [uIcc_of_le hab])).intervalIntegrable).symm
  have h2 : M * (t_fn b - t_fn a) = ∫ w in a..b, M * deriv t_fn w := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    exact (intervalIntegral.integral_deriv_eq_sub
      (fun w hw => (ht_sm w (by rwa [uIcc_of_le hab] at hw)).differentiableAt (by simp))
      (ht_d_cont.mono (by rw [uIcc_of_le hab])).intervalIntegrable).symm
  rw [h1, h2]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  exact intervalIntegral.integral_mono_on hab
    (hcs_d_cont.norm.mono (by rw [uIcc_of_le hab])).intervalIntegrable
    ((continuousOn_const.mul ht_d_cont).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    hbd

end SlabConstruction

/-- First projection `ℝ × S → ℝ` is smooth with respect to the `Vec4` product atlas. -/
private theorem contMDiffAt_prod_fst {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S]
    [IsManifold I₃ ∞ S] {z : ℝ × S} :
    ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × S → ℝ) z := by
  rw [contMDiffAt_iff]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let c := chartAt Vec3 z.2
  have hzc : z.2 ∈ c.source := mem_chart_source Vec3 z.2
  have hmem : splitChart.symm (z.1, c z.2) ∈ (productChart c).target := by
    rw [productChart_target]
    show (splitChart (splitChart.symm (z.1, c z.2))).2 ∈ c.target
    rw [splitChart.apply_symm_apply]; exact c.map_source hzc
  have hev : (extChartAt 𝓘(ℝ, ℝ) z.1 ∘ Prod.fst ∘ (extChartAt I₄ z).symm) =ᶠ[𝓝 (extChartAt I₄ z z)]
      (fun y : Vec4 => (splitChart y).1) :=
    Filter.mem_of_superset ((productChart c).open_target.mem_nhds hmem) fun _ _ => rfl
  exact (((ContinuousLinearMap.fst ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap).contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Second projection `ℝ × S → S` is smooth with respect to the `Vec4` product atlas. -/
private theorem contMDiffAt_prod_snd {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S]
    [IsManifold I₃ ∞ S] {z : ℝ × S} :
    ContMDiffAt I₄ I₃ ∞ (Prod.snd : ℝ × S → S) z := by
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  let c := chartAt Vec3 z.2
  have hzc : z.2 ∈ c.source := mem_chart_source Vec3 z.2
  have hmem : splitChart.symm (z.1, c z.2) ∈ (productChart c).target := by
    rw [productChart_target]
    show (splitChart (splitChart.symm (z.1, c z.2))).2 ∈ c.target
    rw [splitChart.apply_symm_apply]; exact c.map_source hzc
  have hev : (extChartAt I₃ z.2 ∘ Prod.snd ∘ (extChartAt I₄ z).symm) =ᶠ[𝓝 (extChartAt I₄ z z)]
      (fun y : Vec4 => (splitChart y).2) :=
    Filter.mem_of_superset ((productChart c).open_target.mem_nhds hmem) fun y hy => by
      have hcy : (splitChart y).2 ∈ c.target := by rwa [productChart_target] at hy
      exact c.right_inv hcy
  exact (((ContinuousLinearMap.snd ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap).contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- An inextendible future timelike curve in a spacelike-boundary slab cannot stay strictly in `{t < 0}`. -/
private theorem slab_no_neg_inext.{uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] [Nonempty S]
    {a : VacuumInitialData Vec3 S}
    (A' : WholeSliceRealization a) (K : CompactExhaustion S) (h : S → ℝ)
    (hh_sm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ h) (hh_pos : ∀ s, 0 < h s)
    (hh_prop : ∀ η, 0 < η → ∃ N, ∀ s, η ≤ h s → s ∈ K N)
    (hN_iff : ∀ z : ℝ × S, z ∈ A'.N ↔ |z.1| < h z.2)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : OrdConnected J)
    {γ : ℝ → A'.N} (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₄ ∞ γ J)
    (hfree : EndpointFreeOn γ J univ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ J)
    (hno : ∀ r ∈ J, (γ r).val.1 ≠ 0)
    (hneg : (γ u₀).val.1 < 0)
    (hmono_all : ∀ {u₁ u₂ : ℝ}, u₁ ∈ J → u₂ ∈ J → u₁ < u₂ →
      (γ u₁).val.1 < (γ u₂).val.1 ∧
      (γ u₁).val.1 + h (γ u₁).val.2 < (γ u₂).val.1 + h (γ u₂).val.2 ∧
      h (γ u₂).val.2 - (γ u₂).val.1 < h (γ u₁).val.2 - (γ u₁).val.1)
    (hlip_in : ∀ (c : OpenPartialHomeomorph S Vec3), c ∈ IsManifold.maximalAtlas I₃ ∞ S →
      ∀ {c₀ : ℝ}, 0 < c₀ → ∀ {r : ℝ} {x₀ : Vec3},
      (∀ s ∈ c.source, c s ∈ Metric.closedBall x₀ r → ∀ v : TangentSpace I₃ s,
        c₀ * ‖id (α := Vec3) (mfderiv I₃ I₃ c s v)‖ ^ 2 ≤ a.metric.form s v v) →
      ∀ {p q : ℝ}, p ∈ J → q ∈ J → p ≤ q →
      (∀ w ∈ Icc p q, (γ w).val.2 ∈ c.source ∧ c (γ w).val.2 ∈ Metric.ball x₀ r) →
      ‖c (γ q).val.2 - c (γ p).val.2‖ ≤ (2 / Real.sqrt c₀) * ((γ q).val.1 - (γ p).val.1)) :
    False := by
  let U : TopologicalSpace.Opens (ℝ × S) := A'.N
  have hmem_U (p : U) : |p.val.1| < h p.val.2 := (hN_iff p.val).1 p.property
  let t_fn : ℝ → ℝ := fun u => (γ u).val.1
  let s_fn : ℝ → S := fun u => (γ u).val.2
  have hall_neg : ∀ u ∈ J, t_fn u < 0 := fun u hu => by
    by_contra hge; push Not at hge
    have hcont : ContinuousOn t_fn (Icc u₀ u) :=
      fun v hv => (contMDiffAt_prod_fst.comp v (contMDiff_subtype_val.contMDiffAt.comp v
        (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hu₀ hu hv))))).continuousAt.continuousWithinAt
    have hu_gt : u₀ ≤ u := by
      by_contra hlt; push Not at hlt; linarith [(hmono_all hu hu₀ hlt).1]
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hu_gt hcont ⟨hneg.le, hge⟩
    exact hno r (hJ_ord.out hu₀ hu hr) hr0
  let η : ℝ := t_fn u₀ + h (s_fn u₀)
  have hη : 0 < η := by linarith only [(abs_lt.1 (hmem_U (γ u₀))).1]
  obtain ⟨N, hN⟩ := hh_prop η hη
  let B₀ : Set (ℝ × S) := {z | z.1 ∈ Icc (t_fn u₀) 0 ∧ z.2 ∈ K N ∧ η ≤ z.1 + h z.2}
  have hB₀_cpt : IsCompact B₀ :=
    (isCompact_Icc.prod (K.isCompact N)).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter
        (((K.isCompact N).isClosed.preimage continuous_snd).inter
          (isClosed_le continuous_const (continuous_fst.add (hh_sm.continuous.comp continuous_snd)))))
      (fun _ hz => ⟨hz.1, hz.2.1⟩)
  have hB₀_sub : B₀ ⊆ (U : Set (ℝ × S)) := fun z ⟨hz1, _, hz3⟩ =>
    (hN_iff z).2 (abs_lt.2 ⟨by linarith only [hz3, hη], by linarith only [hh_pos z.2, hz1.2]⟩)
  have ht_bdd : BddAbove (t_fn '' (J ∩ Ici u₀)) := ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (hall_neg u hu.1).le⟩
  let t_lim : ℝ := sSup (t_fn '' (J ∩ Ici u₀))
  have ht_tend : Tendsto (fun u : J => t_fn u.1) atTop (𝓝 t_lim) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hne_im : (t_fn '' (J ∩ Ici u₀)).Nonempty := ⟨t_fn u₀, u₀, ⟨hu₀, le_rfl⟩, rfl⟩
      obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_im ha
      filter_upwards [Filter.eventually_ge_atTop (⟨u₁, hu₁.1⟩ : J)] with u hu
      rcases eq_or_lt_of_le (show u₁ ≤ u.1 from hu) with heq | hlt
      · simpa [heq] using hgt
      · exact hgt.trans (hmono_all hu₁.1 u.2 hlt).1
    · exact Filter.Eventually.of_forall fun u => by
        by_cases hge : u₀ ≤ u.1
        · exact lt_of_le_of_lt (le_csSup ht_bdd ⟨u.1, ⟨u.2, hge⟩, rfl⟩) hb
        · push Not at hge
          exact lt_of_lt_of_le (hmono_all u.2 hu₀ hge).1 (le_csSup ht_bdd ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩) |>.trans hb
  have hmem_B₀ : ∀ᶠ u : J in atTop, (γ u.1).val ∈ B₀ := by
    filter_upwards [Filter.eventually_ge_atTop (⟨u₀, hu₀⟩ : J)] with u hu
    have hle_t : t_fn u₀ ≤ t_fn u.1 := by
      rcases eq_or_lt_of_le (show u₀ ≤ u.1 from hu) with heq | hlt
      · rw [heq]
      · exact (hmono_all hu₀ u.2 hlt).1.le
    have hge_η : η ≤ t_fn u.1 + h (s_fn u.1) := by
      rcases eq_or_lt_of_le (show u₀ ≤ u.1 from hu) with heq | hlt
      · change t_fn u₀ + h (s_fn u₀) ≤ t_fn u.1 + h (s_fn u.1); rw [heq]
      · exact (hmono_all hu₀ u.2 hlt).2.1.le
    exact ⟨⟨hle_t, (hall_neg u.1 u.2).le⟩, hN _ (by linarith [(hall_neg u.1 u.2).le]), hge_η⟩
  have : Nonempty J := ⟨⟨u₀, hu₀⟩⟩
  have : NeBot (atTop : Filter J) := inferInstance
  obtain ⟨z₀, hz₀_B₀, hz₀_cl⟩ := hB₀_cpt.exists_clusterPt (show Filter.map (fun u : J => (γ u.1).val) atTop ≤ 𝓟 B₀ from
    Filter.le_principal_iff.2 hmem_B₀)
  let c := chartAt Vec3 z₀.2
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas z₀.2
  have hzc : z₀.2 ∈ c.source := mem_chart_source Vec3 z₀.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 c.open_target (c z₀.2) (c.map_source hzc)
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hcb : Metric.closedBall (c z₀.2) r ⊆ c.target := fun y hy =>
    hR_sub (by rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; dsimp only [r] at hy; linarith)
  obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ := exists_riemannian_lower_bound a.metric a.positive c hc hr_pos hcb
  let M : ℝ := 2 / Real.sqrt c₀
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := r / (4 * M)
  have hδ_pos : 0 < δ := by positivity
  let Wz : Set (ℝ × S) := {z | t_lim - δ < z.1 ∧ z.2 ∈ c.source ∧ c z.2 ∈ Metric.ball (c z₀.2) (r / 2)}
  have hWz_open : IsOpen Wz :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball).preimage continuous_snd)
  have hz₀_t' : z₀.1 = t_lim := by
    have hcl1 : ClusterPt z₀.1 (Filter.map (fun u : J => t_fn u.1) atTop) :=
      hz₀_cl.map continuous_fst.continuousAt tendsto_id
    by_contra hne
    obtain ⟨U₁, U₂, oU₁, oU₂, h1, h2, hdisj⟩ := t2_separation hne
    obtain ⟨x, hx1, hx2⟩ :=
      ((clusterPt_iff_frequently.1 hcl1 U₁ (oU₁.mem_nhds h1)).and_eventually
        (ht_tend.eventually (oU₂.mem_nhds h2))).exists
    exact Set.disjoint_left.1 hdisj hx1 hx2
  have hz₀_Wz : z₀ ∈ Wz := ⟨by linarith, hzc, Metric.mem_ball_self (half_pos hr_pos)⟩
  have hfreq : ∃ᶠ u : J in atTop, (γ u.1).val ∈ Wz :=
    (clusterPt_iff_frequently.1 hz₀_cl) Wz (hWz_open.mem_nhds hz₀_Wz)
  obtain ⟨u₁, hu₁⟩ := hfreq.exists
  have hstay (u : J) (hu : u₁.1 ≤ u.1) :
      (∀ w ∈ Icc u₁.1 u.1, s_fn w ∈ c.source ∧ c (s_fn w) ∈ Metric.ball (c z₀.2) r) ∧
      ‖c (s_fn u.1) - c (s_fn u₁.1)‖ ≤ M * (t_fn u.1 - t_fn u₁.1) := by
    by_cases heq : u₁.1 = u.1
    · rw [← heq]; exact ⟨fun w hw => by
        have : w = u₁.1 := le_antisymm hw.2 hw.1; rw [this]
        exact ⟨hu₁.2.1, Metric.ball_subset_ball (half_lt_self hr_pos).le hu₁.2.2⟩, by simp⟩
    let cs_fn : ℝ → Vec3 := fun v => c (s_fn v)
    have hok : ∀ v ∈ Icc u₁.1 u.1, s_fn v ∈ c.source ∧ c (s_fn v) ∈ Metric.ball (c z₀.2) r := by
      by_contra hno; push Not at hno
      obtain ⟨v₀, hv₀, hv₀_b⟩ := hno
      let bad : Set ℝ := {v ∈ Icc u₁.1 u.1 | ¬ (s_fn v ∈ c.source ∧ c (s_fn v) ∈ Metric.ball (c z₀.2) r)}
      have hbad_cpt : IsCompact bad := by
        have hcont_s : ContinuousOn s_fn (Icc u₁.1 u.1) :=
          fun v hv => (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v
            (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out u₁.2 u.2 hv))))).continuousAt.continuousWithinAt
        have hopen_good := c.continuousOn.isOpen_inter_preimage c.open_source (Metric.isOpen_ball (x := c z₀.2) (ε := r))
        have hcl : IsClosed bad :=
          hcont_s.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_compl_iff.2 hopen_good)
        exact isCompact_Icc.of_isClosed_subset hcl (fun _ h => h.1)
      obtain ⟨v₁, hv₁, hmin⟩ := hbad_cpt.exists_isMinOn ⟨v₀, hv₀, fun ⟨h1, h2⟩ => hv₀_b h1 h2⟩ continuous_id.continuousOn
      have hv₁_gt : u₁.1 < v₁ := by
        refine lt_of_le_of_ne hv₁.1.1 fun heq1 => hv₁.2 ?_
        rw [← heq1]
        exact ⟨hu₁.2.1, Metric.ball_subset_ball (half_lt_self hr_pos).le hu₁.2.2⟩
      have hsub_ok : ∀ v ∈ Ico u₁.1 v₁, s_fn v ∈ c.source ∧ c (s_fn v) ∈ Metric.ball (c z₀.2) r := by
        intro v hv; by_contra hno'
        exact not_le_of_gt hv.2 (hmin ⟨⟨hv.1, hv.2.le.trans hv₁.1.2⟩, hno'⟩)
      have hK_cpt : IsCompact (c.symm '' Metric.closedBall (c z₀.2) r) :=
        (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono fun _ hy => hcb hy)
      have hlim_s : Tendsto s_fn (𝓝[<] v₁) (𝓝 (s_fn v₁)) :=
        (contMDiffAt_prod_snd.comp v₁ (contMDiff_subtype_val.contMDiffAt.comp v₁
          (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out u₁.2 u.2 hv₁.1))))).continuousAt.continuousWithinAt
      have hv₁_src : s_fn v₁ ∈ c.source := by
        obtain ⟨y₁, hy₁, hy₁_eq⟩ := hK_cpt.isClosed.mem_of_tendsto hlim_s
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hv₁_gt) fun v hv =>
            ⟨cs_fn v, Metric.ball_subset_closedBall (hsub_ok v ⟨hv.1.le, hv.2⟩).2, c.left_inv (hsub_ok v ⟨hv.1.le, hv.2⟩).1⟩)
        exact hy₁_eq ▸ c.map_target (hcb hy₁)
      have hlim_t : Tendsto t_fn (𝓝[<] v₁) (𝓝 (t_fn v₁)) :=
        (contMDiffAt_prod_fst.comp v₁ (contMDiff_subtype_val.contMDiffAt.comp v₁
          (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out u₁.2 u.2 hv₁.1))))).continuousAt.continuousWithinAt
      have hv₁_lip : ‖cs_fn v₁ - cs_fn u₁.1‖ ≤ M * (t_fn v₁ - t_fn u₁.1) :=
        le_of_tendsto_of_tendsto
          ((((c.continuousOn.continuousAt (c.open_source.mem_nhds hv₁_src)).tendsto.comp hlim_s).sub tendsto_const_nhds).norm)
          ((hlim_t.sub tendsto_const_nhds).const_mul M)
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hv₁_gt) fun v hv =>
            hlip_in c hc hc₀_pos hc₀_bd u₁.2 (hJ_ord.out u₁.2 u.2 ⟨hv.1.le, hv.2.le.trans hv₁.1.2⟩) hv.1.le
              (fun w hw => hsub_ok w ⟨hw.1, lt_of_le_of_lt hw.2 hv.2⟩))
      have ht_le_lim : t_fn v₁ ≤ t_lim := by
        by_cases hge : u₀ ≤ v₁
        · exact le_csSup ht_bdd ⟨v₁, ⟨hJ_ord.out u₁.2 u.2 hv₁.1, hge⟩, rfl⟩
        · push Not at hge
          exact (hmono_all (hJ_ord.out u₁.2 u.2 hv₁.1) hu₀ hge).1.le.trans (le_csSup ht_bdd ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩)
      have hdt : t_fn v₁ - t_fn u₁.1 < δ := by linarith [hu₁.1, ht_le_lim]
      have hv₁_ball : c (s_fn v₁) ∈ Metric.ball (c z₀.2) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri := norm_sub_le_norm_sub_add_norm_sub (cs_fn v₁) (cs_fn u₁.1) (c z₀.2)
        have hu₁_d : ‖cs_fn u₁.1 - c z₀.2‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₁.2.2
        have hMd : M * δ = r / 4 := by dsimp only [δ]; have hMn : M ≠ 0 := hM_pos.ne'; field_simp
        nlinarith [htri, hv₁_lip, hu₁_d, hdt, hMd]
      exact hv₁.2 ⟨hv₁_src, hv₁_ball⟩
    exact ⟨hok, hlip_in c hc hc₀_pos hc₀_bd u₁.2 u.2 hu hok⟩
  -- By completeness of `Vec3`, `c (s_fn u)` converges as `u → atTop`, giving a limit of `γ` in `U`.
  have hcauchy_cs : Cauchy (Filter.map (fun u : J => c (s_fn u.1)) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε' hε' => ?_⟩
    obtain ⟨u₂, hu₂⟩ := ((tendsto_order.1 ht_tend).1 (t_lim - ε' / (2 * M)) (by linarith [div_pos hε' (by positivity : 0 < 2 * M)])).exists
    have hmaxJ : max u₁.1 u₂.1 ∈ J := by rcases le_total u₁.1 u₂.1 with h | h <;> simp [h, u₁.2, u₂.2]
    refine ⟨(fun u : J => c (s_fn u.1)) '' {u : J | max u₁.1 u₂.1 ≤ u.1},
      Filter.image_mem_map (Filter.eventually_ge_atTop (⟨max u₁.1 u₂.1, hmaxJ⟩ : J)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    have hvw_le (p q : J) (hp : max u₁.1 u₂.1 ≤ p.1) (hq : p.1 ≤ q.1) :
        dist (c (s_fn p.1)) (c (s_fn q.1)) < ε' := by
      rw [dist_comm, dist_eq_norm]
      have hok_q := (hstay q ((le_max_left _ _).trans (hp.trans hq))).1
      have hlip : ‖c (s_fn q.1) - c (s_fn p.1)‖ ≤ M * (t_fn q.1 - t_fn p.1) :=
        hlip_in c hc hc₀_pos hc₀_bd p.2 q.2 hq
          (fun r hr => hok_q r ⟨((le_max_left _ _).trans hp).trans hr.1, hr.2⟩)
      have hp_t : t_lim - ε' / (2 * M) < t_fn p.1 := by
        rcases eq_or_lt_of_le ((le_max_right _ _).trans hp) with heq | hlt
        · simpa [heq] using hu₂
        · exact hu₂.trans (hmono_all u₂.2 p.2 hlt).1
      have hq_t : t_fn q.1 ≤ t_lim := by
        by_cases hge : u₀ ≤ q.1
        · exact le_csSup ht_bdd ⟨q.1, ⟨q.2, hge⟩, rfl⟩
        · push Not at hge
          exact (hmono_all q.2 hu₀ hge).1.le.trans (le_csSup ht_bdd ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩)
      have hMε : M * (ε' / (2 * M)) = ε' / 2 := by have hMn : M ≠ 0 := hM_pos.ne'; field_simp
      nlinarith [hlip, hp_t, hq_t, hMε]
    rcases le_total v.1 w.1 with hle | hle
    · exact hvw_le v w hv hle
    · rw [dist_comm]; exact hvw_le w v hw hle
  obtain ⟨y₀, hy₀⟩ := cauchy_iff_exists_le_nhds.1 hcauchy_cs
  have hy₀_eq : y₀ = c z₀.2 := by
    have hcl_y : ClusterPt (c z₀.2) (Filter.map (fun u : J => c (s_fn u.1)) atTop) := by
      have := hz₀_cl.map (c.continuousOn.continuousAt (c.open_source.mem_nhds hzc) |>.comp continuous_snd.continuousAt) Filter.tendsto_map
      simpa [Filter.map_map, Function.comp_def, s_fn] using this
    by_contra hne
    obtain ⟨U₁, U₂, oU₁, oU₂, h1, h2, hdisj⟩ := t2_separation hne
    obtain ⟨x, hx1, hx2⟩ :=
      ((clusterPt_iff_frequently.1 hcl_y U₂ (oU₂.mem_nhds h2)).and_eventually
        (show ∀ᶠ x in Filter.map (fun u : J => c (s_fn u.1)) atTop, x ∈ U₁ from
          hy₀ (oU₁.mem_nhds h1))).exists
    exact Set.disjoint_left.1 hdisj hx2 hx1
  have hlim_γ : Tendsto (fun u : J => γ u.1) atTop (𝓝 ⟨z₀, hB₀_sub hz₀_B₀⟩) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds (hz₀_t'.symm ▸ ht_tend) ?_
    have hcs_tend : Tendsto (fun u : J => c (s_fn u.1)) atTop (𝓝 (c z₀.2)) := hy₀_eq ▸ hy₀
    have hsym := (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source hzc))).tendsto.comp hcs_tend
    rw [c.left_inv hzc] at hsym
    exact hsym.congr' (Filter.mem_of_superset (Filter.eventually_ge_atTop u₁) fun u hu =>
      c.left_inv ((hstay u hu).1 u.1 ⟨hu, le_rfl⟩).1)
  exact (hfree ⟨z₀, hB₀_sub hz₀_B₀⟩ (mem_univ _)).2 hlim_γ

/-- An inextendible future timelike curve in a spacelike-boundary slab cannot stay strictly in `{t > 0}`. -/
private theorem slab_no_pos_inext.{uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] [Nonempty S]
    {a : VacuumInitialData Vec3 S}
    (A' : WholeSliceRealization a) (K : CompactExhaustion S) (h : S → ℝ)
    (hh_sm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ h) (hh_pos : ∀ s, 0 < h s)
    (hh_prop : ∀ η, 0 < η → ∃ N, ∀ s, η ≤ h s → s ∈ K N)
    (hN_iff : ∀ z : ℝ × S, z ∈ A'.N ↔ |z.1| < h z.2)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : OrdConnected J)
    {γ : ℝ → A'.N} (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₄ ∞ γ J)
    (hfree : EndpointFreeOn γ J univ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ J)
    (hno : ∀ r ∈ J, (γ r).val.1 ≠ 0)
    (hpos : 0 < (γ u₀).val.1)
    (hmono_all : ∀ {u₁ u₂ : ℝ}, u₁ ∈ J → u₂ ∈ J → u₁ < u₂ →
      (γ u₁).val.1 < (γ u₂).val.1 ∧
      (γ u₁).val.1 + h (γ u₁).val.2 < (γ u₂).val.1 + h (γ u₂).val.2 ∧
      h (γ u₂).val.2 - (γ u₂).val.1 < h (γ u₁).val.2 - (γ u₁).val.1)
    (hlip_in : ∀ (c : OpenPartialHomeomorph S Vec3), c ∈ IsManifold.maximalAtlas I₃ ∞ S →
      ∀ {c₀ : ℝ}, 0 < c₀ → ∀ {r : ℝ} {x₀ : Vec3},
      (∀ s ∈ c.source, c s ∈ Metric.closedBall x₀ r → ∀ v : TangentSpace I₃ s,
        c₀ * ‖id (α := Vec3) (mfderiv I₃ I₃ c s v)‖ ^ 2 ≤ a.metric.form s v v) →
      ∀ {p q : ℝ}, p ∈ J → q ∈ J → p ≤ q →
      (∀ w ∈ Icc p q, (γ w).val.2 ∈ c.source ∧ c (γ w).val.2 ∈ Metric.ball x₀ r) →
      ‖c (γ q).val.2 - c (γ p).val.2‖ ≤ (2 / Real.sqrt c₀) * ((γ q).val.1 - (γ p).val.1)) :
    False := by
  let U : TopologicalSpace.Opens (ℝ × S) := A'.N
  have hmem_U (p : U) : |p.val.1| < h p.val.2 := (hN_iff p.val).1 p.property
  let t_fn : ℝ → ℝ := fun u => (γ u).val.1
  let s_fn : ℝ → S := fun u => (γ u).val.2
  have hall_pos : ∀ u ∈ J, 0 < t_fn u := fun u hu => by
    by_contra hle; push Not at hle
    have hcont : ContinuousOn t_fn (Icc u u₀) :=
      fun v hv => (contMDiffAt_prod_fst.comp v (contMDiff_subtype_val.contMDiffAt.comp v
        (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hu hu₀ hv))))).continuousAt.continuousWithinAt
    have hu_le : u ≤ u₀ := by
      by_contra hgt; push Not at hgt; linarith [(hmono_all hu₀ hu hgt).1]
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hu_le hcont ⟨hle, hpos.le⟩
    exact hno r (hJ_ord.out hu hu₀ hr) hr0
  let η : ℝ := h (s_fn u₀) - t_fn u₀
  have hη : 0 < η := by linarith only [(abs_lt.1 (hmem_U (γ u₀))).2]
  obtain ⟨N, hN⟩ := hh_prop η hη
  let B₀ : Set (ℝ × S) := {z | z.1 ∈ Icc 0 (t_fn u₀) ∧ z.2 ∈ K N ∧ η ≤ h z.2 - z.1}
  have hB₀_cpt : IsCompact B₀ :=
    (isCompact_Icc.prod (K.isCompact N)).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter
        (((K.isCompact N).isClosed.preimage continuous_snd).inter
          (isClosed_le continuous_const ((hh_sm.continuous.comp continuous_snd).sub continuous_fst))))
      (fun _ hz => ⟨hz.1, hz.2.1⟩)
  have hB₀_sub : B₀ ⊆ (U : Set (ℝ × S)) := fun z ⟨hz1, _, hz3⟩ =>
    (hN_iff z).2 (abs_lt.2 ⟨by linarith only [hh_pos z.2, hz1.1], by linarith only [hz3, hη]⟩)
  have ht_bdd : BddBelow (t_fn '' (J ∩ Iic u₀)) := ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (hall_pos u hu.1).le⟩
  let t_lim : ℝ := sInf (t_fn '' (J ∩ Iic u₀))
  have ht_tend : Tendsto (fun u : J => t_fn u.1) atBot (𝓝 t_lim) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Filter.Eventually.of_forall fun u => by
        by_cases hle : u.1 ≤ u₀
        · exact lt_of_lt_of_le ha (csInf_le ht_bdd ⟨u.1, ⟨u.2, hle⟩, rfl⟩)
        · push Not at hle
          exact lt_of_lt_of_le ha ((csInf_le ht_bdd ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩).trans (hmono_all hu₀ u.2 hle).1.le)
    · obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (⟨t_fn u₀, u₀, ⟨hu₀, le_rfl⟩, rfl⟩ : (t_fn '' (J ∩ Iic u₀)).Nonempty) hb
      filter_upwards [Filter.eventually_le_atBot (⟨u₁, hu₁.1⟩ : J)] with u hu
      rcases eq_or_lt_of_le (show u.1 ≤ u₁ from hu) with heq | hlt'
      · simpa [heq] using hlt
      · exact (hmono_all u.2 hu₁.1 hlt').1.trans hlt
  have hmem_B₀ : ∀ᶠ u : J in atBot, (γ u.1).val ∈ B₀ := by
    filter_upwards [Filter.eventually_le_atBot (⟨u₀, hu₀⟩ : J)] with u hu
    have hle_t : t_fn u.1 ≤ t_fn u₀ := by
      rcases eq_or_lt_of_le (show u.1 ≤ u₀ from hu) with heq | hlt
      · rw [heq]
      · exact (hmono_all u.2 hu₀ hlt).1.le
    have hge_η : η ≤ h (s_fn u.1) - t_fn u.1 := by
      rcases eq_or_lt_of_le (show u.1 ≤ u₀ from hu) with heq | hlt
      · rw [heq]
      · exact (hmono_all u.2 hu₀ hlt).2.2.le
    exact ⟨⟨(hall_pos u.1 u.2).le, hle_t⟩, hN _ (by linarith [(hall_pos u.1 u.2).le]), hge_η⟩
  have : Nonempty J := ⟨⟨u₀, hu₀⟩⟩
  have : NeBot (atBot : Filter J) := inferInstance
  obtain ⟨z₀, hz₀_B₀, hz₀_cl⟩ := hB₀_cpt.exists_clusterPt (show Filter.map (fun u : J => (γ u.1).val) atBot ≤ 𝓟 B₀ from
    Filter.le_principal_iff.2 hmem_B₀)
  let c := chartAt Vec3 z₀.2
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas z₀.2
  have hzc : z₀.2 ∈ c.source := mem_chart_source Vec3 z₀.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 c.open_target (c z₀.2) (c.map_source hzc)
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hcb : Metric.closedBall (c z₀.2) r ⊆ c.target := fun y hy =>
    hR_sub (by rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; dsimp only [r] at hy; linarith)
  obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ := exists_riemannian_lower_bound a.metric a.positive c hc hr_pos hcb
  let M : ℝ := 2 / Real.sqrt c₀
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := r / (4 * M)
  have hδ_pos : 0 < δ := by positivity
  let Wz : Set (ℝ × S) := {z | z.1 < t_lim + δ ∧ z.2 ∈ c.source ∧ c z.2 ∈ Metric.ball (c z₀.2) (r / 2)}
  have hWz_open : IsOpen Wz :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball).preimage continuous_snd)
  have hz₀_t' : z₀.1 = t_lim := by
    have hcl1 : ClusterPt z₀.1 (Filter.map (fun u : J => t_fn u.1) atBot) :=
      hz₀_cl.map continuous_fst.continuousAt tendsto_id
    by_contra hne
    obtain ⟨U₁, U₂, oU₁, oU₂, h1, h2, hdisj⟩ := t2_separation hne
    obtain ⟨x, hx1, hx2⟩ :=
      ((clusterPt_iff_frequently.1 hcl1 U₁ (oU₁.mem_nhds h1)).and_eventually
        (ht_tend.eventually (oU₂.mem_nhds h2))).exists
    exact Set.disjoint_left.1 hdisj hx1 hx2
  have hz₀_Wz : z₀ ∈ Wz := ⟨by linarith, hzc, Metric.mem_ball_self (half_pos hr_pos)⟩
  have hfreq : ∃ᶠ u : J in atBot, (γ u.1).val ∈ Wz :=
    (clusterPt_iff_frequently.1 hz₀_cl) Wz (hWz_open.mem_nhds hz₀_Wz)
  obtain ⟨u₁, hu₁⟩ := hfreq.exists
  have hstay (u : J) (hu : u.1 ≤ u₁.1) :
      (∀ w ∈ Icc u.1 u₁.1, s_fn w ∈ c.source ∧ c (s_fn w) ∈ Metric.ball (c z₀.2) r) ∧
      ‖c (s_fn u₁.1) - c (s_fn u.1)‖ ≤ M * (t_fn u₁.1 - t_fn u.1) := by
    by_cases heq : u.1 = u₁.1
    · rw [heq]; exact ⟨fun w hw => by
        have : w = u₁.1 := le_antisymm hw.2 hw.1; rw [this]
        exact ⟨hu₁.2.1, Metric.ball_subset_ball (half_lt_self hr_pos).le hu₁.2.2⟩, by simp⟩
    let cs_fn : ℝ → Vec3 := fun v => c (s_fn v)
    have hok : ∀ v ∈ Icc u.1 u₁.1, s_fn v ∈ c.source ∧ c (s_fn v) ∈ Metric.ball (c z₀.2) r := by
      by_contra hno; push Not at hno
      obtain ⟨v₀, hv₀, hv₀_b⟩ := hno
      let bad : Set ℝ := {v ∈ Icc u.1 u₁.1 | ¬ (s_fn v ∈ c.source ∧ c (s_fn v) ∈ Metric.ball (c z₀.2) r)}
      have hbad_cpt : IsCompact bad := by
        have hcont_s : ContinuousOn s_fn (Icc u.1 u₁.1) :=
          fun v hv => (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v
            (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out u.2 u₁.2 hv))))).continuousAt.continuousWithinAt
        have hopen_good := c.continuousOn.isOpen_inter_preimage c.open_source (Metric.isOpen_ball (x := c z₀.2) (ε := r))
        have hcl : IsClosed bad :=
          hcont_s.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_compl_iff.2 hopen_good)
        exact isCompact_Icc.of_isClosed_subset hcl (fun _ h => h.1)
      obtain ⟨v₁, hv₁, hmax⟩ := hbad_cpt.exists_isMaxOn ⟨v₀, hv₀, fun ⟨h1, h2⟩ => hv₀_b h1 h2⟩ continuous_id.continuousOn
      have hv₁_lt : v₁ < u₁.1 :=
        lt_of_le_of_ne hv₁.1.2 fun heq1 => hv₁.2 (by
          rw [heq1]; exact ⟨hu₁.2.1, Metric.ball_subset_ball (half_lt_self hr_pos).le hu₁.2.2⟩)
      have hsub_ok : ∀ v ∈ Ioc v₁ u₁.1, s_fn v ∈ c.source ∧ c (s_fn v) ∈ Metric.ball (c z₀.2) r := by
        intro v hv; by_contra hno'
        exact not_le_of_gt hv.1 (hmax ⟨⟨hv₁.1.1.trans hv.1.le, hv.2⟩, hno'⟩)
      have hK_cpt : IsCompact (c.symm '' Metric.closedBall (c z₀.2) r) :=
        (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono fun _ hy => hcb hy)
      have hlim_s : Tendsto s_fn (𝓝[>] v₁) (𝓝 (s_fn v₁)) :=
        (contMDiffAt_prod_snd.comp v₁ (contMDiff_subtype_val.contMDiffAt.comp v₁
          (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out u.2 u₁.2 hv₁.1))))).continuousAt.continuousWithinAt
      have hv₁_src : s_fn v₁ ∈ c.source := by
        obtain ⟨y₁, hy₁, hy₁_eq⟩ := hK_cpt.isClosed.mem_of_tendsto hlim_s
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hv₁_lt) fun v hv =>
            ⟨cs_fn v, Metric.ball_subset_closedBall (hsub_ok v ⟨hv.1, hv.2.le⟩).2, c.left_inv (hsub_ok v ⟨hv.1, hv.2.le⟩).1⟩)
        exact hy₁_eq ▸ c.map_target (hcb hy₁)
      have hlim_t : Tendsto t_fn (𝓝[>] v₁) (𝓝 (t_fn v₁)) :=
        (contMDiffAt_prod_fst.comp v₁ (contMDiff_subtype_val.contMDiffAt.comp v₁
          (hγ_sm.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out u.2 u₁.2 hv₁.1))))).continuousAt.continuousWithinAt
      have hv₁_lip : ‖cs_fn u₁.1 - cs_fn v₁‖ ≤ M * (t_fn u₁.1 - t_fn v₁) :=
        le_of_tendsto_of_tendsto
          ((tendsto_const_nhds.sub ((c.continuousOn.continuousAt (c.open_source.mem_nhds hv₁_src)).tendsto.comp hlim_s)).norm)
          ((tendsto_const_nhds.sub hlim_t).const_mul M)
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hv₁_lt) fun v hv =>
            hlip_in c hc hc₀_pos hc₀_bd (hJ_ord.out u.2 u₁.2 ⟨hv₁.1.1.trans hv.1.le, hv.2.le⟩) u₁.2 hv.2.le
              (fun w hw => hsub_ok w ⟨lt_of_lt_of_le hv.1 hw.1, hw.2⟩))
      have ht_ge_lim : t_lim ≤ t_fn v₁ := by
        by_cases hle : v₁ ≤ u₀
        · exact csInf_le ht_bdd ⟨v₁, ⟨hJ_ord.out u.2 u₁.2 hv₁.1, hle⟩, rfl⟩
        · push Not at hle
          exact (csInf_le ht_bdd ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩).trans (hmono_all hu₀ (hJ_ord.out u.2 u₁.2 hv₁.1) hle).1.le
      have hdt : t_fn u₁.1 - t_fn v₁ < δ := by linarith [hu₁.1, ht_ge_lim]
      have hv₁_ball : c (s_fn v₁) ∈ Metric.ball (c z₀.2) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri := norm_sub_le_norm_sub_add_norm_sub (cs_fn v₁) (cs_fn u₁.1) (c z₀.2)
        rw [norm_sub_rev (cs_fn v₁) (cs_fn u₁.1)] at htri
        have hu₁_d : ‖cs_fn u₁.1 - c z₀.2‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₁.2.2
        have hMd : M * δ = r / 4 := by dsimp only [δ]; have hMn : M ≠ 0 := hM_pos.ne'; field_simp
        nlinarith [htri, hv₁_lip, hu₁_d, hdt, hMd]
      exact hv₁.2 ⟨hv₁_src, hv₁_ball⟩
    exact ⟨hok, hlip_in c hc hc₀_pos hc₀_bd u.2 u₁.2 hu hok⟩
  have hcauchy_cs : Cauchy (Filter.map (fun u : J => c (s_fn u.1)) atBot) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε' hε' => ?_⟩
    obtain ⟨u₂, hu₂⟩ := ((tendsto_order.1 ht_tend).2 (t_lim + ε' / (2 * M)) (by linarith [div_pos hε' (by positivity : 0 < 2 * M)])).exists
    have hminJ : min u₁.1 u₂.1 ∈ J := by rcases le_total u₁.1 u₂.1 with h | h <;> simp [h, u₁.2, u₂.2]
    refine ⟨(fun u : J => c (s_fn u.1)) '' {u : J | u.1 ≤ min u₁.1 u₂.1},
      Filter.image_mem_map (Filter.eventually_le_atBot (⟨min u₁.1 u₂.1, hminJ⟩ : J)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    have hvw_le (p q : J) (hq : q.1 ≤ min u₁.1 u₂.1) (hp : p.1 ≤ q.1) :
        dist (c (s_fn p.1)) (c (s_fn q.1)) < ε' := by
      rw [dist_comm, dist_eq_norm]
      have hok_p := (hstay p ((hp.trans hq).trans (min_le_left _ _))).1
      have hlip : ‖c (s_fn q.1) - c (s_fn p.1)‖ ≤ M * (t_fn q.1 - t_fn p.1) :=
        hlip_in c hc hc₀_pos hc₀_bd p.2 q.2 hp
          (fun r hr => hok_p r ⟨hr.1, hr.2.trans (hq.trans (min_le_left _ _))⟩)
      have hq_t : t_fn q.1 < t_lim + ε' / (2 * M) := by
        rcases eq_or_lt_of_le (hq.trans (min_le_right _ _)) with heq | hlt
        · simpa [heq] using hu₂
        · exact (hmono_all q.2 u₂.2 hlt).1.trans hu₂
      have hp_t : t_lim ≤ t_fn p.1 := by
        by_cases hle : p.1 ≤ u₀
        · exact csInf_le ht_bdd ⟨p.1, ⟨p.2, hle⟩, rfl⟩
        · push Not at hle
          exact (csInf_le ht_bdd ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩).trans (hmono_all hu₀ p.2 hle).1.le
      have hMε : M * (ε' / (2 * M)) = ε' / 2 := by have hMn : M ≠ 0 := hM_pos.ne'; field_simp
      nlinarith [hlip, hq_t, hp_t, hMε]
    rcases le_total v.1 w.1 with hle | hle
    · exact hvw_le v w hw hle
    · rw [dist_comm]; exact hvw_le w v hv hle
  obtain ⟨y₀, hy₀⟩ := cauchy_iff_exists_le_nhds.1 hcauchy_cs
  have hy₀_eq : y₀ = c z₀.2 := by
    have hcl_y : ClusterPt (c z₀.2) (Filter.map (fun u : J => c (s_fn u.1)) atBot) := by
      have := hz₀_cl.map (c.continuousOn.continuousAt (c.open_source.mem_nhds hzc) |>.comp continuous_snd.continuousAt) Filter.tendsto_map
      simpa [Filter.map_map, Function.comp_def, s_fn] using this
    by_contra hne
    obtain ⟨U₁, U₂, oU₁, oU₂, h1, h2, hdisj⟩ := t2_separation hne
    obtain ⟨x, hx1, hx2⟩ :=
      ((clusterPt_iff_frequently.1 hcl_y U₂ (oU₂.mem_nhds h2)).and_eventually
        (show ∀ᶠ x in Filter.map (fun u : J => c (s_fn u.1)) atBot, x ∈ U₁ from
          hy₀ (oU₁.mem_nhds h1))).exists
    exact Set.disjoint_left.1 hdisj hx2 hx1
  have hlim_γ : Tendsto (fun u : J => γ u.1) atBot (𝓝 ⟨z₀, hB₀_sub hz₀_B₀⟩) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds (hz₀_t'.symm ▸ ht_tend) ?_
    have hcs_tend : Tendsto (fun u : J => c (s_fn u.1)) atBot (𝓝 (c z₀.2)) := hy₀_eq ▸ hy₀
    have hsym := (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source hzc))).tendsto.comp hcs_tend
    rw [c.left_inv hzc] at hsym
    exact hsym.congr' (Filter.mem_of_superset (Filter.eventually_le_atBot u₁) fun u hu =>
      c.left_inv ((hstay u hu).1 u.1 ⟨le_rfl, hu⟩).1)
  exact (hfree ⟨z₀, hB₀_sub hz₀_B₀⟩ (mem_univ _)).1 hlim_γ

/-- Build a genuine globally hyperbolic vacuum development on any open slab
`{|t| < h s}` whose boundary function satisfies the uniform gradient and spatial-metric bounds. -/
private theorem slab_is_ghDevelopment.{uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] [Nonempty S] [ConnectedSpace S]
    {a : VacuumInitialData Vec3 S}
    (A' : WholeSliceRealization a) (K : CompactExhaustion S) (h : S → ℝ)
    (hh_sm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ h) (hh_pos : ∀ s, 0 < h s)
    (hh_prop : ∀ η, 0 < η → ∃ N, ∀ s, η ≤ h s → s ∈ K N)
    (hN_iff : ∀ z : ℝ × S, z ∈ A'.N ↔ |z.1| < h z.2)
    (hh_quad_bd : ∀ {t : ℝ} {s : S}, |t| ≤ h s → ∀ v : TangentSpace I₃ s,
      (1 / 4 : ℝ) * a.metric.form s v v ≤ sliceQuad A' (t, s) v)
    (hh_grad_bd : ∀ s v, |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) h s v)| ≤
      (1 / 4 : ℝ) * Real.sqrt (a.metric.form s v v)) :
    Nonempty (GHDevelopment.{uS, 0, uS, 0} a Vec4) := by
  let U : TopologicalSpace.Opens (ℝ × S) := A'.N
  have hU_ne : Nonempty U := A'.nonempty
  have hmem_U (p : U) : |p.val.1| < h p.val.2 := (hN_iff p.val).1 p.property
  have isFutureCausal_of_tl {p q : U} {c : SmoothCurvePiece I₄ p q}
      (htl : ∀ t ∈ Icc c.start c.finish,
        A'.G.form (c.curve t) (curveVelocity (I := I₄) c.curve t) (curveVelocity (I := I₄) c.curve t) < 0 ∧
        A'.G.form (c.curve t) (A'.timeOrientation.field (c.curve t)) (curveVelocity (I := I₄) c.curve t) < 0) :
      c.IsFutureCausal A'.timeOrientation := fun t ht =>
    ⟨⟨(htl t ht).1.le, (htl t ht).2.le⟩, fun h0 => by
      have hh := (htl t ht).1; rw [h0, map_zero] at hh; exact lt_irrefl 0 hh⟩
  -- Fundamental causal monotonicity lemma on `U`.
  have hcausal_rates (p q : U) (c : SmoothCurvePiece I₄ p q) (hc : c.IsFutureCausal A'.timeOrientation)
      (u : ℝ) (hu : u ∈ Icc c.start c.finish) :
      let t_fn : ℝ → ℝ := fun r => (c.curve r).val.1
      let s_fn : ℝ → S := fun r => (c.curve r).val.2
      0 < deriv t_fn u ∧
      Real.sqrt (a.metric.form (s_fn u) (curveVelocity (I := I₃) s_fn u) (curveVelocity (I := I₃) s_fn u)) ≤
        2 * deriv t_fn u ∧
      (1 / 2 : ℝ) * deriv t_fn u ≤ deriv (fun r => t_fn r + h (s_fn r)) u ∧
      deriv (fun r => h (s_fn r) - t_fn r) u ≤ -(1 / 2 : ℝ) * deriv t_fn u := by
    intro t_fn s_fn
    have hcu := c.smooth u hu
    obtain ⟨i, hi_dom, hi_eq⟩ := A'.local_rep (c.curve u).val (c.curve u).property
    let P := A'.P i
    have hcs : s_fn u ∈ P.c.source := by
      have h1 := hi_dom.1; rw [productChart_source] at h1; exact h1
    have hC := A'.chart_mem i
    have huC : c.curve u ∈ (A'.chart i).source := A'.chart_source hi_dom
    have hvel_push :
        mfderiv I₄ I₄ (A'.chart i) (c.curve u) (curveVelocity (I := I₄) c.curve u) =
          splitChart.symm (deriv t_fn u, mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u)) := by
      have hcomp_c : ((A'.chart i : U → Vec4) ∘ c.curve) =
          fun r => splitChart.symm (t_fn r, P.c (s_fn r)) := rfl
      have h1 := mfderiv_comp_apply u
        ((contMDiffAt_of_mem_maximalAtlas hC huC).mdifferentiableAt (by simp))
        (hcu.mdifferentiableAt (by simp)) (1 : ℝ)
      have ht_d : DifferentiableAt ℝ t_fn u :=
        ((contMDiffAt_prod_fst.comp u (contMDiff_subtype_val.contMDiffAt.comp u hcu)).contDiffAt).differentiableAt (by simp)
      have hs_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ s_fn u :=
        (contMDiffAt_prod_snd.comp u (contMDiff_subtype_val.contMDiffAt.comp u hcu)).mdifferentiableAt (by simp)
      have hp_d : DifferentiableAt ℝ (P.c ∘ s_fn) u :=
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) P.atlas_mem) hcs).comp u
          (contMDiffAt_prod_snd.comp u (contMDiff_subtype_val.contMDiffAt.comp u hcu))).contDiffAt.differentiableAt (by simp)
      have hpc_eq : mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u) = deriv (P.c ∘ s_fn) u := by
        have := mfderiv_comp_apply u
          ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) P.atlas_mem) hcs).mdifferentiableAt (by simp))
          hs_md (1 : ℝ)
        exact this.symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
      have hd := (splitChart.symm.toContinuousLinearMap.hasFDerivAt).comp u (ht_d.hasDerivAt.prodMk hp_d.hasDerivAt).hasFDerivAt
      have hLHS : mfderiv 𝓘(ℝ, ℝ) I₄ (fun r => splitChart.symm (t_fn r, P.c (s_fn r))) u (1 : ℝ) =
          splitChart.symm (deriv t_fn u, deriv (P.c ∘ s_fn) u) := by
        rw [mfderiv_eq_fderiv]
        change (fderiv ℝ (fun r => splitChart.symm (t_fn r, P.c (s_fn r))) u) 1 = _
        rw [show (fun r => splitChart.symm (t_fn r, P.c (s_fn r))) =
              (⇑splitChart.symm.toContinuousLinearMap ∘ fun x => (t_fn x, (P.c ∘ s_fn) x)) from rfl,
            hd.fderiv]
        simp [ContinuousLinearMap.toSpanSingleton_apply]
      dsimp only [curveVelocity]
      rw [← h1, hcomp_c, hLHS]
      congr 1; exact Prod.ext rfl hpc_eq.symm
    have horth_split (dt : ℝ) (w : Vec3) :
        matrixPair4 (P.h (A'.chart i (c.curve u))) (splitChart.symm (dt, w)) (splitChart.symm (dt, w)) =
          -dt ^ 2 + matrixPair4 (P.h (A'.chart i (c.curve u))) (splitChart.symm (0, w)) (splitChart.symm (0, w)) ∧
        matrixPair4 (P.h (A'.chart i (c.curve u))) (basisVec4 0) (splitChart.symm (dt, w)) = -dt := by
      have hdecomp : splitChart.symm (dt, w) = dt • basisVec4 0 + splitChart.symm (0, w) := by
        apply splitChart.injective
        rw [splitChart.apply_symm_apply, map_add, map_smul, splitChart.apply_symm_apply,
            basisVec4, split_time_axis]
        simp
      have h00 : matrixPair4 (P.h (A'.chart i (c.curve u))) (basisVec4 0) (basisVec4 0) = -1 := by
        rw [matrixPair4_on_basis]; exact P.block.unit _ hi_dom.2
      have h0w : matrixPair4 (P.h (A'.chart i (c.curve u))) (basisVec4 0) (splitChart.symm (0, w)) = 0 := by
        rw [spatial_expansion]
        have hor (j : Fin 3) : P.h (A'.chart i (c.curve u)) 0 j.succ = 0 := P.block.orthogonal _ hi_dom.2 j
        simp [map_sum, map_smul, matrixPair4_on_basis, hor]
      have hw0 : matrixPair4 (P.h (A'.chart i (c.curve u))) (splitChart.symm (0, w)) (basisVec4 0) = 0 := by
        have hdom2 : splitChart (A'.chart i (c.curve u)) ∈ Ioo (-P.δ) P.δ ×ˢ P.W := hi_dom.2
        rw [matrixPair4_symm_of_vacuum P.vacuum hdom2]; exact h0w
      constructor
      · rw [hdecomp]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h00, h0w, hw0]; ring
      · rw [hdecomp]
        simp only [map_add, map_smul, smul_eq_mul, h00, h0w]; ring
    have htime_push :
        mfderiv I₄ I₄ (A'.chart i) (c.curve u) (A'.timeOrientation.field (c.curve u)) = basisVec4 0 := by
      have ht_eq := wholeTime_eq U hU_ne (c.curve u) P.c P.atlas_mem hcs
      change mfderiv I₄ I₄ (A'.chart i) (c.curve u) (wholeTime U (c.curve u)) = basisVec4 0
      rw [show wholeTime U (c.curve u) = AtlasChart.field (A'.chart i) (basisVec4 0) (c.curve u) from ht_eq,
          AtlasChart.push_field (A'.chart i) hC (basisVec4 0) huC]
    have hsq_eq :
        matrixPair4 (P.h (A'.chart i (c.curve u)))
          (splitChart.symm (0, mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u)))
          (splitChart.symm (0, mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u))) =
        sliceQuad A' (c.curve u).val (curveVelocity (I := I₃) s_fn u) := by
      exact (sliceQuad_in_patch A' i hi_dom hi_eq.self_of_nhds _).symm
    obtain ⟨⟨hvv_le0, htv_le0⟩, hv_ne⟩ := hc u hu
    obtain ⟨hor1, hor2⟩ := horth_split (deriv t_fn u) (mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u))
    have hvv_p : matrixPair4 (P.h (A'.chart i (c.curve u)))
        (splitChart.symm (deriv t_fn u, mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u)))
        (splitChart.symm (deriv t_fn u, mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u))) ≤ 0 := by
      rw [A'.pair i (c.curve u) hi_dom hi_eq, hvel_push] at hvv_le0
      exact hvv_le0
    have hvv_le : -deriv t_fn u ^ 2 + sliceQuad A' (c.curve u).val (curveVelocity (I := I₃) s_fn u) ≤ 0 := by
      linarith only [hvv_p, hor1, hsq_eq]
    have htv_p : matrixPair4 (P.h (A'.chart i (c.curve u))) (basisVec4 0)
        (splitChart.symm (deriv t_fn u, mfderiv I₃ I₃ P.c (s_fn u) (curveVelocity (I := I₃) s_fn u))) ≤ 0 := by
      rw [A'.pair i (c.curve u) hi_dom hi_eq, htime_push, hvel_push] at htv_le0
      exact htv_le0
    have htv_le : -deriv t_fn u ≤ 0 := by linarith only [htv_p, hor2]
    have hdt_nn : 0 ≤ deriv t_fn u := by linarith
    have hdt_pos : 0 < deriv t_fn u := by
      refine lt_of_le_of_ne hdt_nn fun h0 => hv_ne ?_
      have hdt0 : deriv t_fn u = 0 := h0.symm
      rw [hdt0] at hvv_le
      have hg_nn : 0 ≤ a.metric.form (s_fn u) (curveVelocity (I := I₃) s_fn u)
          (curveVelocity (I := I₃) s_fn u) := by
        by_cases hvs : curveVelocity (I := I₃) s_fn u = 0
        · simp [hvs]
        · exact (a.positive _ _ hvs).le
      have hg0 : a.metric.form (s_fn u) (curveVelocity (I := I₃) s_fn u)
          (curveVelocity (I := I₃) s_fn u) = 0 := by
        linarith [hh_quad_bd (hmem_U (c.curve u)).le (curveVelocity (I := I₃) s_fn u), hvv_le, hg_nn]
      have hvs0 : curveVelocity (I := I₃) s_fn u = 0 := by
        by_contra hne; linarith [a.positive _ _ hne, hg0]
      apply (AtlasChart.deriv_invertible (A'.chart i) hC huC).injective
      rw [hvel_push, hdt0, hvs0, map_zero, map_zero]
      exact map_zero splitChart.symm
    have hnorm_bd : Real.sqrt (a.metric.form (s_fn u) (curveVelocity (I := I₃) s_fn u)
        (curveVelocity (I := I₃) s_fn u)) ≤ 2 * deriv t_fn u := by
      have hg_nn : 0 ≤ a.metric.form (s_fn u) (curveVelocity (I := I₃) s_fn u)
          (curveVelocity (I := I₃) s_fn u) := by
        by_cases hvs : curveVelocity (I := I₃) s_fn u = 0; · simp [hvs]
        · exact (a.positive _ _ hvs).le
      have h1 : a.metric.form (s_fn u) (curveVelocity (I := I₃) s_fn u)
          (curveVelocity (I := I₃) s_fn u) ≤ (2 * deriv t_fn u) ^ 2 := by
        nlinarith [hh_quad_bd (hmem_U (c.curve u)).le (curveVelocity (I := I₃) s_fn u), hvv_le]
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, h1⟩
    have hdhs : deriv (fun r => h (s_fn r)) u = mfderiv I₃ 𝓘(ℝ, ℝ) h (s_fn u) (curveVelocity (I := I₃) s_fn u) := by
      have hs_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ s_fn u :=
        (contMDiffAt_prod_snd.comp u (contMDiff_subtype_val.contMDiffAt.comp u hcu)).mdifferentiableAt (by simp)
      have hh_md : MDifferentiableAt I₃ 𝓘(ℝ, ℝ) h (s_fn u) := (hh_sm (s_fn u)).mdifferentiableAt (by simp)
      have hch := mfderiv_comp_apply u hh_md hs_md (1 : ℝ)
      change deriv (h ∘ s_fn) u = _
      dsimp only [curveVelocity]
      rw [← hch, mfderiv_eq_fderiv]; rfl
    have hdh_bd : |deriv (fun r => h (s_fn r)) u| ≤ (1 / 2 : ℝ) * deriv t_fn u := by
      have hgrad := hh_grad_bd (s_fn u) (curveVelocity (I := I₃) s_fn u)
      have hgrad_eq : |deriv (fun r => h (s_fn r)) u| =
          |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) h (s_fn u) (curveVelocity (I := I₃) s_fn u))| :=
        congrArg (fun x : ℝ => |x|) hdhs
      rw [hgrad_eq]; linarith [hgrad, hnorm_bd]
    have ht_d : DifferentiableAt ℝ t_fn u :=
      ((contMDiffAt_prod_fst.comp u (contMDiff_subtype_val.contMDiffAt.comp u hcu)).contDiffAt).differentiableAt (by simp)
    have hh_d : DifferentiableAt ℝ (fun r => h (s_fn r)) u :=
      ((hh_sm (s_fn u)).comp u (contMDiffAt_prod_snd.comp u (contMDiff_subtype_val.contMDiffAt.comp u hcu))).contDiffAt.differentiableAt (by simp)
    refine ⟨hdt_pos, hnorm_bd, ?_, ?_⟩
    · change (1 / 2 : ℝ) * deriv t_fn u ≤ deriv (t_fn + fun r => h (s_fn r)) u
      rw [deriv_add ht_d hh_d]; linarith [(abs_le.1 hdh_bd).1]
    · change deriv ((fun r => h (s_fn r)) - t_fn) u ≤ -(1 / 2 : ℝ) * deriv t_fn u
      rw [deriv_sub hh_d ht_d]; linarith [(abs_le.1 hdh_bd).2]
  -- Monotonicity along piecewise smooth causal relations.
  have hcausal_mono {p q : U} (hpq : A'.timeOrientation.Causal p q) :
      p.val.1 ≤ q.val.1 ∧
      p.val.1 + h p.val.2 ≤ q.val.1 + h q.val.2 ∧
      h q.val.2 - q.val.1 ≤ h p.val.2 - p.val.1 := by
    induction hpq with
    | refl => exact ⟨le_rfl, le_rfl, le_rfl⟩
    | @tail b d _ hstep ih =>
      obtain ⟨c, hc⟩ := hstep
      have h1 : StrictMonoOn (fun r => (c.curve r).val.1) (Icc c.start c.finish) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun r hr => (contMDiffAt_prod_fst.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt.continuousWithinAt)
          (fun r hr => (hcausal_rates b d c hc r (interior_subset hr)).1)
      have h2 : StrictMonoOn (fun r => (c.curve r).val.1 + h (c.curve r).val.2) (Icc c.start c.finish) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun r hr => ((contMDiffAt_prod_fst.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt.add
            (hh_sm.continuous.continuousAt.comp (contMDiffAt_prod_snd.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt)).continuousWithinAt)
          (fun r hr => by
            obtain ⟨hdt, _, hadd, _⟩ := hcausal_rates b d c hc r (interior_subset hr)
            linarith)
      have h3 : StrictAntiOn (fun r => h (c.curve r).val.2 - (c.curve r).val.1) (Icc c.start c.finish) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun r hr => ((hh_sm.continuous.continuousAt.comp (contMDiffAt_prod_snd.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt).sub
            (contMDiffAt_prod_fst.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt).continuousWithinAt)
          (fun r hr => by
            obtain ⟨hdt, _, _, hsub⟩ := hcausal_rates b d c hc r (interior_subset hr)
            linarith)
      have hs1 := h1 ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
      have hs2 := h2 ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
      have hs3 := h3 ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
      dsimp only at hs1 hs2 hs3
      rw [c.start_eq, c.finish_eq] at hs1 hs2 hs3
      exact ⟨ih.1.trans hs1.le, ih.2.1.trans hs2.le, hs3.le.trans ih.2.2⟩
  -- Achronality of `{0} × S`.
  have hachronal : CauchySplitting.Achronal A'.timeOrientation (range A'.marking.map) := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hchron
    have hlt_gen : ∀ {x y : U}, A'.timeOrientation.Chronological x y → x.val.1 < y.val.1 := by
      intro x y hxy
      induction hxy with
      | single h =>
        obtain ⟨c, hc⟩ := h
        have h1 : StrictMonoOn (fun r => (c.curve r).val.1) (Icc c.start c.finish) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (fun r hr => (contMDiffAt_prod_fst.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt.continuousWithinAt)
            (fun r hr => (hcausal_rates _ _ c hc.isFutureCausal r (interior_subset hr)).1)
        have hs := h1 ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
        dsimp only at hs; rwa [c.start_eq, c.finish_eq] at hs
      | @tail b d _ hstep ih =>
        obtain ⟨c, hc⟩ := hstep
        have h1 : StrictMonoOn (fun r => (c.curve r).val.1) (Icc c.start c.finish) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (fun r hr => (contMDiffAt_prod_fst.comp r (contMDiff_subtype_val.contMDiffAt.comp r (c.smooth r hr))).continuousAt.continuousWithinAt)
            (fun r hr => (hcausal_rates _ _ c hc.isFutureCausal r (interior_subset hr)).1)
        have hs := h1 ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
        dsimp only at hs; rw [c.start_eq, c.finish_eq] at hs
        exact ih.trans hs
    have hlt := hlt_gen hchron
    change (0 : ℝ) < (0 : ℝ) at hlt
    exact lt_irrefl 0 hlt
  -- Strong causality via the strict global time coordinate `t`.
  have hstrong : A'.timeOrientation.StronglyCausal := by
    intro x W hW hxW
    obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.1 hW
    have hx₀ : x.val ∈ W₀ := by rw [← Set.mem_preimage, hW₀_eq]; exact hxW
    obtain ⟨Wt, Ws, hWt_open, hWs_open, hxt, hxs, hWprod⟩ := isOpen_prod_iff.1 hW₀_open x.val.1 x.val.2 hx₀
    obtain ⟨εt, hεt_pos, hεt_sub⟩ := Metric.isOpen_iff.1 hWt_open x.val.1 hxt
    let c := chartAt Vec3 x.val.2
    have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas x.val.2
    have hxc : x.val.2 ∈ c.source := mem_chart_source Vec3 x.val.2
    have hWs'_open : IsOpen (c.target ∩ c.symm ⁻¹' Ws) :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target hWs_open
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.1 hWs'_open (c x.val.2)
      ⟨c.map_source hxc, by show c.symm (c x.val.2) ∈ Ws; rw [c.left_inv hxc]; exact hxs⟩
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hcb : Metric.closedBall (c x.val.2) r ⊆ c.target := fun y hy =>
      (hR_sub (by rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; dsimp only [r] at hy; linarith)).1
    obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ := exists_riemannian_lower_bound a.metric a.positive c hc hr_pos hcb
    let M : ℝ := 2 / Real.sqrt c₀
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (εt / 2) (r / (4 * M))
    have hδ_pos : 0 < δ := lt_min (half_pos hεt_pos) (by positivity)
    let V : Set U := {z : U | |z.val.1 - x.val.1| < δ ∧ z.val.2 ∈ c.source ∧ c z.val.2 ∈ Metric.ball (c x.val.2) (r / 2)}
    have hV_open : IsOpen V :=
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs continuous_const).inter
        ((c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball).preimage
          (continuous_snd.comp continuous_subtype_val))
    have hxV : x ∈ V := ⟨by simp [hδ_pos], hxc, Metric.mem_ball_self (half_pos hr_pos)⟩
    have hV_W : V ⊆ W := fun z hz => by
      rw [← hW₀_eq]; refine hWprod ⟨hεt_sub ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        exact lt_of_lt_of_le hz.1 ((min_le_left _ _).trans (by linarith))
      · have hmem : c z.val.2 ∈ c.target ∩ c.symm ⁻¹' Ws :=
          hR_sub (by
            have hz2 := hz.2.2; rw [Metric.mem_ball] at hz2
            rw [Metric.mem_ball]; dsimp only [r] at hz2; linarith)
        have hmem2 : c.symm (c z.val.2) ∈ Ws := hmem.2
        rwa [c.left_inv hz.2.1] at hmem2
    -- Any causal chain starting and ending in `V` stays inside `V'` (same time interval, ball of radius `r`), hence inside `W`.
    have hstay_chart {p q : U} (P : A'.timeOrientation.CausalChainWithin univ p q)
        (hp_t : |p.val.1 - x.val.1| < δ) (hq_t : |q.val.1 - x.val.1| < δ)
        (hp_s : p.val.2 ∈ c.source ∧ c p.val.2 ∈ Metric.ball (c x.val.2) (r / 2)) :
        ∀ z ∈ P.image, |z.val.1 - x.val.1| < δ ∧ z.val.2 ∈ c.source ∧ c z.val.2 ∈ Metric.ball (c x.val.2) r := by
      -- Prove the stronger inductive bound: `‖c z.2 - c p.2‖ ≤ M * (z.1 - p.1)`.
      suffices hlip : ∀ {a₁ b₁ : U} (Q : A'.timeOrientation.CausalChainWithin univ a₁ b₁),
          a₁.val.2 ∈ c.source → ‖c a₁.val.2 - c x.val.2‖ < r / 2 →
          |a₁.val.1 - x.val.1| < δ → |b₁.val.1 - x.val.1| < δ →
          ∀ z ∈ Q.image, |z.val.1 - x.val.1| < δ ∧ z.val.2 ∈ c.source ∧
            ‖c z.val.2 - c a₁.val.2‖ ≤ M * (z.val.1 - a₁.val.1) by
        intro z hz
        obtain ⟨hzt, hzs, hzd⟩ := hlip P hp_s.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hp_s.2) hp_t hq_t z hz
        refine ⟨hzt, hzs, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdt : z.val.1 - p.val.1 < 2 * δ := by linarith [(abs_lt.1 hzt).2, (abs_lt.1 hp_t).1]
        have hMdt : M * (z.val.1 - p.val.1) < r / 2 := by
          have hδr : δ ≤ r / (4 * M) := min_le_right _ _
          have h2 : 2 * M * δ ≤ r / 2 := by
            calc 2 * M * δ ≤ 2 * M * (r / (4 * M)) := by nlinarith
              _ = r / 2 := by have hMn : M ≠ 0 := hM_pos.ne'; field_simp; ring
          nlinarith
        have htri := norm_sub_le_norm_sub_add_norm_sub (c z.val.2) (c p.val.2) (c x.val.2)
        have hps : ‖c p.val.2 - c x.val.2‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp_s.2
        linarith
      intro a₁ b₁ Q ha_src ha_d ha_t hb_t
      induction Q with
      | nil _ =>
        intro z hz
        have : z = a₁ := by simpa [TimeOrientation.CausalChainWithin.image] using hz
        subst this
        exact ⟨ha_t, ha_src, by simp⟩
      | @snoc m₁ m₂ prev cp hcp _ ih =>
        have hm₁_t : |m₁.val.1 - x.val.1| < δ := by
          have h1 := (hcausal_mono prev.ambient_causal).1
          have h2 := (hcausal_mono (Relation.ReflTransGen.single ⟨cp, hcp⟩)).1
          exact abs_lt.2 ⟨by linarith [(abs_lt.1 ha_t).1], by linarith [(abs_lt.1 hb_t).2]⟩
        have ih' := ih hm₁_t
        obtain ⟨_, hm₁_src, hm₁_lip⟩ := ih' m₁ prev.finish_mem
        have hm₁_d : ‖c m₁.val.2 - c x.val.2‖ < r := by
          have hdt : m₁.val.1 - a₁.val.1 < 2 * δ := by linarith [(abs_lt.1 hm₁_t).2, (abs_lt.1 ha_t).1]
          have hMdt : M * (m₁.val.1 - a₁.val.1) < r / 2 := by
            have : δ ≤ r / (4 * M) := min_le_right _ _
            nlinarith [show 2 * M * δ ≤ r / 2 by calc 2 * M * δ ≤ 2 * M * (r / (4 * M)) := by nlinarith
              _ = r / 2 := by have hMn : M ≠ 0 := hM_pos.ne'; field_simp; norm_num]
          linarith [norm_sub_le_norm_sub_add_norm_sub (c m₁.val.2) (c a₁.val.2) (c x.val.2)]
        have hpiece (u : ℝ) (hu : u ∈ Icc cp.start cp.finish) :
            (cp.curve u).val.2 ∈ c.source ∧
            ‖c (cp.curve u).val.2 - c a₁.val.2‖ ≤ M * ((cp.curve u).val.1 - a₁.val.1) := by
          let bad : Set ℝ := {v ∈ Icc cp.start u |
            ¬ ((cp.curve v).val.2 ∈ c.source ∧ c (cp.curve v).val.2 ∈ Metric.ball (c x.val.2) r)}
          have hstay_all : ∀ v ∈ Icc cp.start u,
              (cp.curve v).val.2 ∈ c.source ∧ c (cp.curve v).val.2 ∈ Metric.ball (c x.val.2) r := by
            by_contra hnot; push Not at hnot
            obtain ⟨v₀, hv₀, hv₀_bad⟩ := hnot
            have hbad_cl : IsClosed bad := by
              have hcont_c : ContinuousOn (fun v => (cp.curve v).val.2) (Icc cp.start u) :=
                fun v hv => (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v
                  (cp.smooth v ⟨hv.1, hv.2.trans hu.2⟩))).continuousAt.continuousWithinAt
              have hopen_good : IsOpen (c.source ∩ c ⁻¹' Metric.ball (c x.val.2) r) :=
                c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
              exact hcont_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_compl_iff.2 hopen_good)
            have hbad_cpt : IsCompact bad := isCompact_Icc.of_isClosed_subset hbad_cl (fun _ h => h.1)
            obtain ⟨v₁, hv₁, hmin⟩ := hbad_cpt.exists_isMinOn ⟨v₀, hv₀, fun ⟨h1, h2⟩ => hv₀_bad h1 h2⟩ continuous_id.continuousOn
            have hv₁_gt : cp.start < v₁ := by
              refine lt_of_le_of_ne hv₁.1.1 fun heq => hv₁.2 ?_
              rw [← heq, cp.start_eq]; exact ⟨hm₁_src, by simpa [Metric.mem_ball, dist_eq_norm] using hm₁_d⟩
            have hsub_ok : ∀ v ∈ Ico cp.start v₁,
                (cp.curve v).val.2 ∈ c.source ∧ c (cp.curve v).val.2 ∈ Metric.ball (c x.val.2) r := by
              intro v hv; by_contra hno
              exact not_le_of_gt hv.2 (hmin ⟨⟨hv.1, hv.2.le.trans hv₁.1.2⟩, hno⟩)
            -- On `[cp.start, v₁]`, by continuity `c (cp.curve v₁)` is in `closedBall`, hence `‖c v₁ - c m₁‖ ≤ M * (t v₁ - t m₁)`.
            let cs_fn : ℝ → Vec3 := fun v => c (cp.curve v).val.2
            let t_fn : ℝ → ℝ := fun v => (cp.curve v).val.1
            have hball_deriv (v : ℝ) (hv : v ∈ Ico cp.start v₁) :
                ‖deriv cs_fn v‖ ≤ M * deriv t_fn v := by
              obtain ⟨hv_src, hv_ball⟩ := hsub_ok v hv
              have hv_Icc : v ∈ Icc cp.start cp.finish := ⟨hv.1, hv.2.le.trans (hv₁.1.2.trans hu.2)⟩
              have hnorm := (hcausal_rates _ _ cp hcp v hv_Icc).2.1
              have hlb := hc₀_bd (cp.curve v).val.2 hv_src (Metric.ball_subset_closedBall hv_ball)
                (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)
              have hmf : mfderiv I₃ I₃ c (cp.curve v).val.2 (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v) =
                  deriv cs_fn v := by
                have hs_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ (fun w => (cp.curve w).val.2) v :=
                  (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v (cp.smooth v hv_Icc))).mdifferentiableAt (by simp)
                have := mfderiv_comp_apply v
                  ((contMDiffAt_of_mem_maximalAtlas hc hv_src).mdifferentiableAt (by simp)) hs_md (1 : ℝ)
                exact this.symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
              rw [hmf] at hlb
              have h1 : Real.sqrt c₀ * ‖deriv cs_fn v‖ ≤
                  Real.sqrt (a.metric.form (cp.curve v).val.2 (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)
                    (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)) := by
                rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hc₀_pos.le]
                exact Real.sqrt_le_sqrt hlb
              have h2 : Real.sqrt c₀ * ‖deriv cs_fn v‖ ≤ 2 * deriv t_fn v := h1.trans hnorm
              dsimp only [M]; rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc₀_pos)]
              linarith
            have hlip_seg (v : ℝ) (hv : v ∈ Ico cp.start v₁) :
                ‖cs_fn v - cs_fn cp.start‖ ≤ M * (t_fn v - t_fn cp.start) :=
              chart_lip_of_deriv_bd hv.1
                (fun w hw => ((contMDiffAt_of_mem_maximalAtlas hc (hsub_ok w ⟨hw.1, lt_of_le_of_lt hw.2 hv.2⟩).1).comp w
                  (contMDiffAt_prod_snd.comp w (contMDiff_subtype_val.contMDiffAt.comp w
                    (cp.smooth w ⟨hw.1, hw.2.trans (hv.2.le.trans (hv₁.1.2.trans hu.2))⟩)))).contDiffAt)
                (fun w hw => (contMDiffAt_prod_fst.comp w (contMDiff_subtype_val.contMDiffAt.comp w
                  (cp.smooth w ⟨hw.1, hw.2.trans (hv.2.le.trans (hv₁.1.2.trans hu.2))⟩))).contDiffAt)
                (fun w hw => hball_deriv w ⟨hw.1, lt_of_le_of_lt hw.2 hv.2⟩)
            have h_lim : Tendsto (fun v => (cp.curve v).val.2) (𝓝[<] v₁) (𝓝 (cp.curve v₁).val.2) :=
              (contMDiffAt_prod_snd.comp v₁ (contMDiff_subtype_val.contMDiffAt.comp v₁
                (cp.smooth v₁ ⟨hv₁.1.1, hv₁.1.2.trans hu.2⟩))).continuousAt.continuousWithinAt
            have h_mem_cb : ∀ᶠ v in 𝓝[<] v₁, cs_fn v ∈ Metric.closedBall (c x.val.2) r := by
              filter_upwards [Ioo_mem_nhdsLT hv₁_gt] with v hv
              exact Metric.ball_subset_closedBall (hsub_ok v ⟨hv.1.le, hv.2⟩).2
            have hcs_bd : ∀ᶠ v in 𝓝[<] v₁, ‖cs_fn v - c a₁.val.2‖ ≤ M * (t_fn v - a₁.val.1) := by
              filter_upwards [Ioo_mem_nhdsLT hv₁_gt] with v hv
              have h1 := hlip_seg v ⟨hv.1.le, hv.2⟩
              rw [show cs_fn cp.start = c m₁.val.2 by simp [cs_fn, cp.start_eq],
                  show t_fn cp.start = m₁.val.1 by simp [t_fn, cp.start_eq]] at h1
              linarith [norm_sub_le_norm_sub_add_norm_sub (cs_fn v) (c m₁.val.2) (c a₁.val.2), hm₁_lip]
            have hcs_v1 : (cp.curve v₁).val.2 ∈ c.source ∧
                ‖c (cp.curve v₁).val.2 - c a₁.val.2‖ ≤ M * (t_fn v₁ - a₁.val.1) := by
              have hK_cpt : IsCompact (c.symm '' Metric.closedBall (c x.val.2) r) :=
                (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono fun _ hy => hcb hy)
              have hK_ev : ∀ᶠ v in 𝓝[<] v₁, (cp.curve v).val.2 ∈ c.symm '' Metric.closedBall (c x.val.2) r := by
                filter_upwards [Ioo_mem_nhdsLT hv₁_gt] with v hv
                have ⟨hs, hb⟩ := hsub_ok v ⟨hv.1.le, hv.2⟩
                exact ⟨cs_fn v, Metric.ball_subset_closedBall hb, c.left_inv hs⟩
              have hv₁_K : (cp.curve v₁).val.2 ∈ c.symm '' Metric.closedBall (c x.val.2) r :=
                hK_cpt.isClosed.mem_of_tendsto h_lim hK_ev
              obtain ⟨y₁, hy₁_cb, hy₁_eq⟩ := hv₁_K
              have hv₁_src : (cp.curve v₁).val.2 ∈ c.source := hy₁_eq ▸ c.map_target (hcb hy₁_cb)
              refine ⟨hv₁_src, ?_⟩
              have hct_cs : Tendsto (fun v => ‖cs_fn v - c a₁.val.2‖) (𝓝[<] v₁)
                  (𝓝 ‖c (cp.curve v₁).val.2 - c a₁.val.2‖) :=
                ((((c.continuousOn.continuousAt (c.open_source.mem_nhds hv₁_src)).tendsto.comp h_lim).sub tendsto_const_nhds).norm)
              have hct_t : Tendsto (fun v => M * (t_fn v - a₁.val.1)) (𝓝[<] v₁)
                  (𝓝 (M * (t_fn v₁ - a₁.val.1))) :=
                (((contMDiffAt_prod_fst.comp v₁ (contMDiff_subtype_val.contMDiffAt.comp v₁
                  (cp.smooth v₁ ⟨hv₁.1.1, hv₁.1.2.trans hu.2⟩))).continuousAt.continuousWithinAt.sub tendsto_const_nhds).const_mul M)
              exact le_of_tendsto_of_tendsto hct_cs hct_t hcs_bd
            have hv₁_t : |t_fn v₁ - x.val.1| < δ := by
              have h1 : m₁.val.1 ≤ t_fn v₁ :=
                (hcausal_mono (cp.causal_between hcp ⟨hv₁.1.1, hv₁.1.2.trans hu.2⟩).1).1
              have h2 : t_fn v₁ ≤ m₂.val.1 :=
                (hcausal_mono (cp.causal_between hcp ⟨hv₁.1.1, hv₁.1.2.trans hu.2⟩).2).1
              exact abs_lt.2 ⟨by linarith [(abs_lt.1 hm₁_t).1], by linarith [(abs_lt.1 hb_t).2]⟩
            have hdt : t_fn v₁ - a₁.val.1 < 2 * δ := by linarith [(abs_lt.1 hv₁_t).2, (abs_lt.1 ha_t).1]
            have hMdt : M * (t_fn v₁ - a₁.val.1) < r / 2 := by
              have : δ ≤ r / (4 * M) := min_le_right _ _
              nlinarith [show 2 * M * δ ≤ r / 2 by calc 2 * M * δ ≤ 2 * M * (r / (4 * M)) := by nlinarith
                _ = r / 2 := by have hMn : M ≠ 0 := hM_pos.ne'; field_simp; norm_num]
            have hv₁_lt : c (cp.curve v₁).val.2 ∈ Metric.ball (c x.val.2) r := by
              rw [Metric.mem_ball, dist_eq_norm]
              linarith [norm_sub_le_norm_sub_add_norm_sub (c (cp.curve v₁).val.2) (c a₁.val.2) (c x.val.2), hcs_v1.2]
            exact hv₁.2 ⟨hcs_v1.1, hv₁_lt⟩
          have hok_u := fun v hv => hstay_all v hv
          refine ⟨(hok_u u ⟨hu.1, le_rfl⟩).1, ?_⟩
          -- Integrate `‖deriv cs_fn‖ ≤ M * deriv t_fn` on `[cp.start, u]`.
          let cs_fn : ℝ → Vec3 := fun v => c (cp.curve v).val.2
          let t_fn : ℝ → ℝ := fun v => (cp.curve v).val.1
          have hbound_int : ‖cs_fn u - cs_fn cp.start‖ ≤ M * (t_fn u - t_fn cp.start) :=
            chart_lip_of_deriv_bd hu.1
              (fun v hv => ((contMDiffAt_of_mem_maximalAtlas hc (hok_u v hv).1).comp v
                (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v
                  (cp.smooth v ⟨hv.1, hv.2.trans hu.2⟩)))).contDiffAt)
              (fun v hv => (contMDiffAt_prod_fst.comp v (contMDiff_subtype_val.contMDiffAt.comp v
                (cp.smooth v ⟨hv.1, hv.2.trans hu.2⟩))).contDiffAt)
              (fun v hv => by
                obtain ⟨hv_src, hv_ball⟩ := hok_u v hv
                have hvI : v ∈ Icc cp.start cp.finish := ⟨hv.1, hv.2.trans hu.2⟩
                have hnorm := (hcausal_rates _ _ cp hcp v hvI).2.1
                have hlb := hc₀_bd (cp.curve v).val.2 hv_src (Metric.ball_subset_closedBall hv_ball)
                  (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)
                have hmf : id (α := Vec3) (mfderiv I₃ I₃ c (cp.curve v).val.2 (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)) =
                    deriv cs_fn v := by
                  have hs_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ (fun w => (cp.curve w).val.2) v :=
                    (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v (cp.smooth v hvI))).mdifferentiableAt (by simp)
                  exact (mfderiv_comp_apply v
                    ((contMDiffAt_of_mem_maximalAtlas hc hv_src).mdifferentiableAt (by simp)) hs_md (1 : ℝ)).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
                rw [hmf] at hlb
                have h1' : Real.sqrt c₀ * ‖deriv cs_fn v‖ ≤
                    Real.sqrt (a.metric.form (cp.curve v).val.2 (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)
                      (curveVelocity (I := I₃) (fun w => (cp.curve w).val.2) v)) := by
                  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hc₀_pos.le]
                  exact Real.sqrt_le_sqrt hlb
                dsimp only [M]; rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc₀_pos)]
                linarith [h1', hnorm])
          rw [show cs_fn cp.start = c m₁.val.2 by simp [cs_fn, cp.start_eq],
              show t_fn cp.start = m₁.val.1 by simp [t_fn, cp.start_eq]] at hbound_int
          linarith [norm_sub_le_norm_sub_add_norm_sub (cs_fn u) (c m₁.val.2) (c a₁.val.2), hm₁_lip]
        intro z hz
        rcases (by simpa [TimeOrientation.CausalChainWithin.image] using hz) with hz | ⟨u, hu, rfl⟩
        · exact ih' z hz
        · have hzt : |(cp.curve u).val.1 - x.val.1| < δ := by
            have h1 : m₁.val.1 ≤ (cp.curve u).val.1 := (hcausal_mono (cp.causal_between hcp hu).1).1
            have h2 : (cp.curve u).val.1 ≤ m₂.val.1 := (hcausal_mono (cp.causal_between hcp hu).2).1
            exact abs_lt.2 ⟨by linarith [(abs_lt.1 hm₁_t).1], by linarith [(abs_lt.1 hb_t).2]⟩
          exact ⟨hzt, (hpiece u hu).1, (hpiece u hu).2⟩
    refine ⟨V, hV_open, hxV, hV_W, fun {p q} hp hq P z hz => ?_⟩
    obtain ⟨hzt, hzs, hzb⟩ := hstay_chart P hp.1 hq.1 hp.2 z hz
    rw [← hW₀_eq]; refine hWprod ⟨hεt_sub ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hzt ((min_le_left _ _).trans (by linarith))
    · have hmem : c z.val.2 ∈ c.target ∩ c.symm ⁻¹' Ws :=
        hR_sub (by rw [Metric.mem_ball] at hzb; rw [Metric.mem_ball]; dsimp only [r] at hzb; linarith)
      have hmem2 : c.symm (c z.val.2) ∈ Ws := hmem.2
      rwa [c.left_inv hzs] at hmem2
  -- Compactness of causal diamonds via `exists_compact_weight_graph`.
  have hcomp_diam (p q : U) : IsCompact (A'.timeOrientation.causalDiamond p q) := by
    let η₁ : ℝ := p.val.1 + h p.val.2
    let η₂ : ℝ := h q.val.2 - q.val.1
    have hη₁ : 0 < η₁ := by linarith only [(abs_lt.1 (hmem_U p)).1]
    have hη₂ : 0 < η₂ := by linarith only [(abs_lt.1 (hmem_U q)).2]
    let η : ℝ := min η₁ η₂ / 2
    have hη_pos : 0 < η := half_pos (lt_min hη₁ hη₂)
    obtain ⟨N, hN⟩ := hh_prop η hη_pos
    let B₀ : Set (ℝ × S) :=
      {z : ℝ × S | z.1 ∈ Icc p.val.1 q.val.1 ∧ z.2 ∈ K N ∧ η₁ ≤ z.1 + h z.2 ∧ η₂ ≤ h z.2 - z.1}
    have hB₀_cpt : IsCompact B₀ :=
      (isCompact_Icc.prod (K.isCompact N)).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_fst).inter
          (((K.isCompact N).isClosed.preimage continuous_snd).inter
            ((isClosed_le continuous_const (continuous_fst.add (hh_sm.continuous.comp continuous_snd))).inter
             (isClosed_le continuous_const ((hh_sm.continuous.comp continuous_snd).sub continuous_fst)))))
        (fun _ hz => ⟨hz.1, hz.2.1⟩)
    have hB₀_sub : B₀ ⊆ (U : Set (ℝ × S)) := fun z ⟨_, _, h1, h2⟩ =>
      (hN_iff z).2 (abs_lt.2 ⟨by linarith only [h1, hη₁], by linarith only [h2, hη₂]⟩)
    let B : Set U := Subtype.val ⁻¹' B₀
    have hB_cpt : IsCompact B := by
      have : Subtype.val '' B = B₀ := image_preimage_eq_of_subset (by simpa [Subtype.range_coe] using hB₀_sub)
      exact (Topology.IsInducing.subtypeVal.isCompact_iff).2 (this.symm ▸ hB₀_cpt)
    have hdiam_sub : A'.timeOrientation.causalDiamond p q ⊆ B := fun r ⟨hpr, hrq⟩ => by
      have m1 := hcausal_mono hpr
      have m2 := hcausal_mono hrq
      have hhr : η ≤ h r.val.2 := by
        have hsum : η₁ + η₂ ≤ 2 * h r.val.2 := by linarith [m1.2.1, m2.2.2]
        dsimp only [η]; linarith [min_le_left η₁ η₂, min_le_right η₁ η₂]
      exact ⟨⟨m1.1, m2.1⟩, hN r.val.2 hhr, m1.2.1, m2.2.2⟩
    obtain ⟨D, hmet, htor, hreg, _⟩ := A'.vacuum
    obtain ⟨V, hV_cpt, hV_real, hV_dom⟩ :=
      GeodesicExponential.exists_compact_weight_graph hstrong hreg hmet htor hB_cpt
    let R : Set (U × U) := (fun e : U × U × ℝ => (e.1, e.2.1)) '' V
    have hR_cl : IsClosed R := (hV_cpt.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
    have hdiam_eq : A'.timeOrientation.causalDiamond p q = {r : U | (p, r) ∈ R ∧ (r, q) ∈ R} := by
      ext r; constructor
      · intro hr
        obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
          ((TimeOrientation.causalWithin_univ_iff A'.timeOrientation).2 hr.1)
        obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
          ((TimeOrientation.causalWithin_univ_iff A'.timeOrientation).2 hr.2)
        have hP_sub : P.image ⊆ B := fun x hx =>
          hdiam_sub ⟨(P.image_subset_causalDiamond hx).1, (P.image_subset_causalDiamond hx).2.trans hr.2⟩
        have hQ_sub : Q.image ⊆ B := fun x hx =>
          hdiam_sub ⟨hr.1.trans (Q.image_subset_causalDiamond hx).1, (Q.image_subset_causalDiamond hx).2⟩
        obtain ⟨w₁, hw₁, _⟩ := hV_dom P hP_sub
        obtain ⟨w₂, hw₂, _⟩ := hV_dom Q hQ_sub
        exact ⟨⟨(p, r, w₁), hw₁, rfl⟩, ⟨(r, q, w₂), hw₂, rfl⟩⟩
      · rintro ⟨⟨⟨a₁, b₁, w₁⟩, hw₁, h1⟩, ⟨⟨a₂, b₂, w₂⟩, hw₂, h2⟩⟩
        have h1' : a₁ = p ∧ b₁ = r := Prod.mk.inj h1
        have h2' : a₂ = r ∧ b₂ = q := Prod.mk.inj h2
        obtain ⟨P, _, _⟩ := hV_real _ hw₁
        obtain ⟨Q, _, _⟩ := hV_real _ hw₂
        exact ⟨h1'.1 ▸ h1'.2 ▸ P.ambient_causal, h2'.1 ▸ h2'.2 ▸ Q.ambient_causal⟩
    have hdiam_cl : IsClosed (A'.timeOrientation.causalDiamond p q) := by
      rw [hdiam_eq]
      exact (hR_cl.preimage (continuous_const.prodMk continuous_id)).inter
        (hR_cl.preimage (continuous_id.prodMk continuous_const))
    exact hB_cpt.of_isClosed_subset hdiam_cl hdiam_sub
  -- Cauchy property of `{0} × S` on `U`.
  have hcauchy : A'.timeOrientation.IsCauchyOn (range A'.marking.map) univ := by
    refine ⟨subset_univ _, fun J hJ_ne hJ_open hJ_ord γ hγ _ hfree => ?_⟩
    let t_fn : ℝ → ℝ := fun u => (γ u).val.1
    let s_fn : ℝ → S := fun u => (γ u).val.2
    have hmono_all {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ J) (hu₂ : u₂ ∈ J) (hlt : u₁ < u₂) :
        t_fn u₁ < t_fn u₂ ∧
        t_fn u₁ + h (s_fn u₁) < t_fn u₂ + h (s_fn u₂) ∧
        h (s_fn u₂) - t_fn u₂ < h (s_fn u₁) - t_fn u₁ := by
      let c : SmoothCurvePiece I₄ (γ u₁) (γ u₂) :=
        ⟨u₁, u₂, hlt, γ, rfl, rfl, fun v hv => (hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hu₁ hu₂ hv)))⟩
      have hc : c.IsFutureTimelike A'.timeOrientation :=
        hγ.mono (fun v hv => hJ_ord.out hu₁ hu₂ hv)
      have h1 : StrictMonoOn t_fn (Icc u₁ u₂) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun v hv => (contMDiffAt_prod_fst.comp v (contMDiff_subtype_val.contMDiffAt.comp v (c.smooth v hv))).continuousAt.continuousWithinAt)
          (fun v hv => (hcausal_rates _ _ c hc.isFutureCausal v (interior_subset hv)).1)
      have h2 : StrictMonoOn (fun v => t_fn v + h (s_fn v)) (Icc u₁ u₂) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun v hv => ((contMDiffAt_prod_fst.comp v (contMDiff_subtype_val.contMDiffAt.comp v (c.smooth v hv))).continuousAt.add
            (hh_sm.continuous.continuousAt.comp (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v (c.smooth v hv))).continuousAt)).continuousWithinAt)
          (fun v hv => by
            obtain ⟨hdt, _, hadd, _⟩ := hcausal_rates _ _ c hc.isFutureCausal v (interior_subset hv)
            linarith)
      have h3 : StrictAntiOn (fun v => h (s_fn v) - t_fn v) (Icc u₁ u₂) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun v hv => ((hh_sm.continuous.continuousAt.comp (contMDiffAt_prod_snd.comp v (contMDiff_subtype_val.contMDiffAt.comp v (c.smooth v hv))).continuousAt).sub
            (contMDiffAt_prod_fst.comp v (contMDiff_subtype_val.contMDiffAt.comp v (c.smooth v hv))).continuousAt).continuousWithinAt)
          (fun v hv => by
            obtain ⟨hdt, _, _, hsub⟩ := hcausal_rates _ _ c hc.isFutureCausal v (interior_subset hv)
            linarith)
      exact ⟨h1 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt,
             h2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt,
             h3 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt⟩
    have hlip_in (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
        {c₀ : ℝ} (hc₀_pos : 0 < c₀) {r : ℝ} {x₀ : Vec3}
        (hc₀_bd : ∀ s ∈ c.source, c s ∈ Metric.closedBall x₀ r → ∀ v : TangentSpace I₃ s,
          c₀ * ‖id (α := Vec3) (mfderiv I₃ I₃ c s v)‖ ^ 2 ≤ a.metric.form s v v)
        {p q : ℝ} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≤ q)
        (hok : ∀ w ∈ Icc p q, s_fn w ∈ c.source ∧ c (s_fn w) ∈ Metric.ball x₀ r) :
        ‖c (s_fn q) - c (s_fn p)‖ ≤ (2 / Real.sqrt c₀) * (t_fn q - t_fn p) := by
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · simp
      · exact @chart_lip_of_deriv_bd p q (2 / Real.sqrt c₀) hpq (fun w => c (s_fn w)) t_fn
          (fun w hw => ((contMDiffAt_of_mem_maximalAtlas hc (hok w hw).1).comp w
            (contMDiffAt_prod_snd.comp w (contMDiff_subtype_val.contMDiffAt.comp w
              (hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hp hq hw)))))).contDiffAt)
          (fun w hw => (contMDiffAt_prod_fst.comp w (contMDiff_subtype_val.contMDiffAt.comp w
            (hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hp hq hw))))).contDiffAt)
          (fun w hw => by
            let cp : SmoothCurvePiece I₄ (γ p) (γ q) :=
              ⟨p, q, hlt, γ, rfl, rfl, fun z hz => hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hp hq hz))⟩
            have hnorm := (hcausal_rates _ _ cp (isFutureCausal_of_tl (hγ.mono fun z hz => hJ_ord.out hp hq hz).2) w hw).2.1
            have hlb := hc₀_bd (s_fn w) (hok w hw).1 (Metric.ball_subset_closedBall (hok w hw).2) (curveVelocity (I := I₃) s_fn w)
            have hmf : id (α := Vec3) (mfderiv I₃ I₃ c (s_fn w) (curveVelocity (I := I₃) s_fn w)) = deriv (fun z => c (s_fn z)) w := by
              have hs_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ s_fn w :=
                (contMDiffAt_prod_snd.comp w (contMDiff_subtype_val.contMDiffAt.comp w
                  (hγ.1.contMDiffAt (hJ_open.mem_nhds (hJ_ord.out hp hq hw))))).mdifferentiableAt (by simp)
              exact (mfderiv_comp_apply w ((contMDiffAt_of_mem_maximalAtlas hc (hok w hw).1).mdifferentiableAt (by simp)) hs_md (1 : ℝ)).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
            rw [hmf] at hlb
            have h1' : Real.sqrt c₀ * ‖deriv (fun z => c (s_fn z)) w‖ ≤
                Real.sqrt (a.metric.form (s_fn w) (curveVelocity (I := I₃) s_fn w) (curveVelocity (I := I₃) s_fn w)) := by
              rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hc₀_pos.le]; exact Real.sqrt_le_sqrt hlb
            rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc₀_pos)]; linarith)
    have hex : ∃ r ∈ J, t_fn r = 0 := by
      by_contra hno; push Not at hno
      obtain ⟨u₀, hu₀⟩ := hJ_ne
      rcases lt_or_gt_of_ne (hno u₀ hu₀) with hneg | hpos
      · exact slab_no_neg_inext A' K h hh_sm hh_pos hh_prop hN_iff hJ_open hJ_ord hγ.1 hfree hu₀ hno hneg hmono_all hlip_in
      · exact slab_no_pos_inext A' K h hh_sm hh_pos hh_prop hN_iff hJ_open hJ_ord hγ.1 hfree hu₀ hno hpos hmono_all hlip_in
    obtain ⟨r, hrJ, hr0⟩ := hex
    refine ⟨r, ⟨hrJ, s_fn r, Subtype.ext (Prod.ext hr0.symm rfl)⟩, ?_⟩
    rintro r' ⟨hr'J, s', hs'⟩
    have hr'0 : t_fn r' = 0 := by
      have h := congrArg (fun z : U => z.val.1) hs'.symm
      exact h.trans rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(hmono_all hr'J hrJ hlt).1, hr0, hr'0]
    · linarith [(hmono_all hrJ hr'J hgt).1, hr0, hr'0]
  have hU_conn : ConnectedSpace U := by
    let S₀ : Set U := range (wholeSlice U A'.covers)
    have hS₀_conn : IsConnected S₀ :=
      isConnected_range (wholeSlice_embedded U A'.covers).contMDiff.continuous
    let clamp (τ : ℝ) : ℝ := min 1 (max 0 τ)
    have hclamp_0 (τ : ℝ) : 0 ≤ clamp τ := le_min zero_le_one (le_max_left _ _)
    have hclamp_1 (τ : ℝ) : clamp τ ≤ 1 := min_le_left _ _
    let f (p : U) (τ : ℝ) : U := ⟨(clamp τ * p.val.1, p.val.2), (hN_iff _).2 (by
      calc |clamp τ * p.val.1| = clamp τ * |p.val.1| := by rw [abs_mul, abs_of_nonneg (hclamp_0 τ)]
        _ ≤ 1 * |p.val.1| := mul_le_mul_of_nonneg_right (hclamp_1 τ) (abs_nonneg _)
        _ = |p.val.1| := one_mul _
        _ < h p.val.2 := hmem_U p)⟩
    have hseg_conn (p : U) : IsConnected (f p '' Icc 0 1) :=
      (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image (f p)
        (Continuous.subtype_mk
          (((continuous_const.min (continuous_const.max continuous_id)).mul continuous_const).prodMk
            continuous_const) _).continuousOn
    let s₀ : S := Classical.choice inferInstance
    let p₀ : U := wholeSlice U A'.covers s₀
    have hpc (p : U) : IsPreconnected (S₀ ∪ f p '' Icc 0 1) :=
      (hS₀_conn.union (by
        refine ⟨wholeSlice U A'.covers p.val.2, ⟨p.val.2, rfl⟩,
          ⟨0, ⟨le_rfl, zero_le_one⟩, Subtype.ext (Prod.ext (by simp [f, clamp, wholeSlice]) rfl)⟩⟩)
        (hseg_conn p)).isPreconnected
    exact {
      isPreconnected_univ := by
        intro u v hu hv hsub ⟨x, _, hxu⟩ ⟨y, _, hyv⟩
        rcases hsub (mem_univ p₀) with hp0u | hp0v
        · obtain ⟨z, _, hz⟩ := hpc y u v hu hv (fun w _ => hsub (mem_univ w))
            ⟨p₀, Or.inl ⟨s₀, rfl⟩, hp0u⟩
            ⟨y, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, Subtype.ext (Prod.ext (by simp [f, clamp]) rfl)⟩, hyv⟩
          exact ⟨z, mem_univ z, hz⟩
        · obtain ⟨z, _, hz⟩ := hpc x u v hu hv (fun w _ => hsub (mem_univ w))
            ⟨x, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, Subtype.ext (Prod.ext (by simp [f, clamp]) rfl)⟩, hxu⟩
            ⟨p₀, Or.inl ⟨s₀, rfl⟩, hp0v⟩
          exact ⟨z, mem_univ z, hz⟩
      toNonempty := hU_ne
    }
  refine ⟨{
    M := U
    metric := A'.G
    vacuum := A'.vacuum
    orient := A'.timeOrientation
    marking := A'.marking
    future_normal := A'.oriented
    first_form := A'.first_form
    second_form := A'.second_form
    achronal := hachronal
    cauchy := hcauchy
    stronglyCausal := hstrong
    compactDiamonds := hcomp_diam
  }⟩

/-- Construct a globally hyperbolic vacuum development on a spacelike-boundary slab
around the initial hypersurface `{0} × S`. -/
theorem exists_ghDevelopment_of_vacuumInitialData.{uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] [Nonempty S] [ConnectedSpace S]
    (a : VacuumInitialData Vec3 S) :
    Nonempty (GHDevelopment.{uS, 0, uS, 0} a Vec4) := by
  classical
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace Vec3 S
  obtain ⟨A⟩ := exists_wholeSliceRealization a
  let K : CompactExhaustion S := CompactExhaustion.choice S
  obtain ⟨f, hf_sm, hf_nn, hf_prop⟩ := exists_smooth_exhaustion_fn K
  -- Per-shell time half-widths (nonincreasing) and gradient bounds (nondecreasing).
  have hε_raw (n : ℕ) := exists_time_width_on_compact A (K.isCompact (n + 1))
  choose εr hεr_pos hεr_N hεr_bd using hε_raw
  have hL_raw (n : ℕ) :=
    exists_gradient_bound_on_compact a.metric a.positive hf_sm (K.isCompact (n + 1))
  choose Lr hLr_ge hLr_bd using hL_raw
  let ε : ℕ → ℝ := fun n => Nat.rec (min (εr 0) 1) (fun k prev => min prev (min (εr (k + 1)) (1 / ((k : ℝ) + 2)))) n
  let L : ℕ → ℝ := fun n => Nat.rec (Lr 0) (fun k prev => max prev (Lr (k + 1))) n
  have hε_pos (n : ℕ) : 0 < ε n := by
    induction n with
    | zero => exact lt_min (hεr_pos 0) one_pos
    | succ k ih => exact lt_min ih (lt_min (hεr_pos (k + 1)) (by positivity))
  have hε_le_r (n : ℕ) : ε n ≤ εr n := by
    cases n with
    | zero => exact min_le_left _ _
    | succ k => exact (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_inv (n : ℕ) : ε n ≤ 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero =>
      dsimp only [ε]
      norm_num
    | succ k =>
      calc ε (k + 1) ≤ 1 / ((k : ℝ) + 2) := (min_le_right _ _).trans (min_le_right _ _)
        _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
  have hε_anti {m n : ℕ} (h : m ≤ n) : ε n ≤ ε m := by
    induction h with
    | refl => exact le_rfl
    | @step k _ ih => exact (min_le_left _ _).trans ih
  have hL_ge_1 (n : ℕ) : 1 ≤ L n := by
    cases n with
    | zero => exact hLr_ge 0
    | succ k => exact (hLr_ge (k + 1)).trans (le_max_right _ _)
  have hL_ge_r (n : ℕ) : Lr n ≤ L n := by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  -- Uniform bound on `|deriv Real.smoothTransition|`.
  have hC₀_ex : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ r : ℝ, |deriv Real.smoothTransition r| ≤ C₀ := by
    have hcont : Continuous (fun r => |deriv Real.smoothTransition r|) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).abs
    obtain ⟨r_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
    refine ⟨max 1 |deriv Real.smoothTransition r_max|, le_max_left _ _, fun r => ?_⟩
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · exact (hmax hr).trans (le_max_right _ _)
    · have h0 : deriv Real.smoothTransition r = 0 := by
        have hlt_gt : r < 0 ∨ 1 < r := by
          by_contra h; push Not at h; exact hr ⟨h.1, h.2⟩
        rcases hlt_gt with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
          rw [hev.deriv_eq, deriv_const]
        · have hev : Real.smoothTransition =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
            Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs => Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact (zero_le_one).trans (le_max_left _ _)
  obtain ⟨C₀, hC₀_ge, hC₀_bd⟩ := hC₀_ex
  let coeff (n : ℕ) : ℝ := min (ε n / (2 : ℝ) ^ (n + 2)) (1 / (8 * C₀ * L n))
  have hcoeff_pos (n : ℕ) : 0 < coeff n :=
    lt_min (div_pos (hε_pos n) (by positivity)) (div_pos one_pos (by nlinarith [hC₀_ge, hL_ge_1 n]))
  have hcoeff_summable : Summable coeff :=
    Summable.of_nonneg_of_le (fun n => (hcoeff_pos n).le)
      (fun n => (min_le_left _ _).trans
        (div_le_div_of_nonneg_right (hε_anti (Nat.zero_le n)) (by positivity)))
      (((summable_geometric_two.mul_left (ε 0 / 4))).congr fun n => by
        have : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
        rw [this]; field_simp; rw [mul_assoc, ← mul_pow]; norm_num)
  let term (n : ℕ) (r : ℝ) : ℝ := coeff n * (1 - Real.smoothTransition (2 * (r - n) - 1))
  let ψ (r : ℝ) : ℝ := ∑' n : ℕ, term n r
  have hterm_zero (n : ℕ) {r : ℝ} (hr : (n : ℝ) + 1 ≤ r) : term n r = 0 := by
    dsimp only [term]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]
  have hterm_const (n : ℕ) {r : ℝ} (hr : r ≤ (n : ℝ) + 1 / 2) : term n r = coeff n := by
    dsimp only [term]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]
  have hψ_local (N : ℕ) {r : ℝ} (hr : r < (N : ℝ) + 1 / 2) :
      ψ r = (∑ n ∈ Finset.range N, term n r) + ∑' k : ℕ, coeff (k + N) := by
    have hsplit : ψ r = (∑ n ∈ Finset.range N, term n r) + ∑' k : ℕ, term (k + N) r :=
      (Summable.sum_add_tsum_nat_add N
        (Summable.of_nonneg_of_le
          (fun n => mul_nonneg (hcoeff_pos n).le (sub_nonneg.2 (Real.smoothTransition.le_one _)))
          (fun n => mul_le_of_le_one_right (hcoeff_pos n).le (by linarith [Real.smoothTransition.nonneg (2 * (r - n) - 1)]))
          hcoeff_summable)).symm
    rw [hsplit]; congr 1
    refine tsum_congr fun k => hterm_const (k + N) ?_
    have : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun r => by
    let N : ℕ := Nat.floor (max 0 r) + 1
    have hrN : r < (N : ℝ) + 1 / 2 := by
      have h1 : r ≤ max 0 r := le_max_right _ _
      have h2 : max 0 r < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (max 0 r)
      linarith
    have hev : ψ =ᶠ[𝓝 r] fun q => (∑ n ∈ Finset.range N, term n q) + ∑' k : ℕ, coeff (k + N) :=
      Filter.mem_of_superset (Iio_mem_nhds hrN) fun q hq => hψ_local N hq
    have hfin : ContDiff ℝ ∞ (fun q => (∑ n ∈ Finset.range N, term n q) + ∑' k : ℕ, coeff (k + N)) :=
      (ContDiff.sum fun n _ =>
        contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)))).add contDiff_const
    exact hfin.contDiffAt.congr_of_eventuallyEq hev
  have hψ_pos (r : ℝ) : 0 < ψ r := by
    let N : ℕ := Nat.floor (max 0 r) + 1
    have hrN : r < (N : ℝ) + 1 / 2 := by
      have h1 : r ≤ max 0 r := le_max_right _ _
      have h2 : max 0 r < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (max 0 r)
      linarith
    rw [hψ_local N hrN]
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, term n r :=
      Finset.sum_nonneg fun n _ =>
        mul_nonneg (hcoeff_pos n).le (sub_nonneg.2 (Real.smoothTransition.le_one _))
    have htail_ge : coeff N ≤ ∑' k : ℕ, coeff (k + N) := by
      have hs : Summable fun k : ℕ => coeff (k + N) := (summable_nat_add_iff N).2 hcoeff_summable
      have h0 : coeff N = (fun k : ℕ => coeff (k + N)) 0 := by simp
      rw [h0]
      exact hs.le_tsum 0 fun k _ => (hcoeff_pos (k + N)).le
    linarith [hsum_nn, htail_ge, hcoeff_pos N]
  have hψ_le_ε (N : ℕ) {r : ℝ} (hr : (N : ℝ) ≤ r) : ψ r ≤ ε N := by
    have hs_t : Summable fun n => term n r :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hcoeff_pos n).le (sub_nonneg.2 (Real.smoothTransition.le_one _)))
        (fun n => mul_le_of_le_one_right (hcoeff_pos n).le (by linarith [Real.smoothTransition.nonneg (2 * (r - n) - 1)]))
        hcoeff_summable
    have hsplit : ψ r = (∑ n ∈ Finset.range N, term n r) + ∑' k : ℕ, term (k + N) r :=
      (Summable.sum_add_tsum_nat_add N hs_t).symm
    have hpref : ∑ n ∈ Finset.range N, term n r = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hlt : n + 1 ≤ N := Finset.mem_range.1 hn
        exact hterm_zero n (le_trans (by exact_mod_cast hlt) hr)
    have htail_le : ∑' k : ℕ, term (k + N) r ≤ ε N := by
      have hbd (k : ℕ) : term (k + N) r ≤ (ε N / 4) * ((1 / 2 : ℝ) ^ k) := by
        have h1 : term (k + N) r ≤ coeff (k + N) :=
          mul_le_of_le_one_right (hcoeff_pos _).le (by linarith [Real.smoothTransition.nonneg (2 * (r - (k + N : ℕ)) - 1)])
        have h2 : coeff (k + N) ≤ ε (k + N) / (2 : ℝ) ^ (k + N + 2) := min_le_left _ _
        have h3 : ε (k + N) ≤ ε N := hε_anti (Nat.le_add_left N k)
        have h4 : (2 : ℝ) ^ k * 4 ≤ (2 : ℝ) ^ (k + N + 2) := by
          have : k + 2 ≤ k + N + 2 := by omega
          calc (2 : ℝ) ^ k * 4 = (2 : ℝ) ^ (k + 2) := by ring
            _ ≤ (2 : ℝ) ^ (k + N + 2) := pow_le_pow_right₀ (by norm_num) this
        calc term (k + N) r ≤ ε N / (2 : ℝ) ^ (k + N + 2) :=
              h1.trans (h2.trans (div_le_div_of_nonneg_right h3 (by positivity)))
          _ ≤ ε N / ((2 : ℝ) ^ k * 4) := div_le_div_of_nonneg_left (hε_pos N).le (by positivity) h4
          _ = (ε N / 4) * ((1 / 2 : ℝ) ^ k) := by rw [one_div, inv_pow]; ring
      have hs_tail : Summable fun k : ℕ => term (k + N) r :=
        hs_t.comp_injective (add_left_injective N)
      have hle := hs_tail.tsum_le_tsum hbd (summable_geometric_two.mul_left (ε N / 4))
      rw [tsum_mul_left, tsum_geometric_two] at hle
      linarith [hε_pos N]
    rw [hsplit, hpref, zero_add]; exact htail_le
  have hψ_deriv_bd (n : ℕ) {r : ℝ} (hr : r ∈ Ico (n : ℝ) ((n : ℝ) + 1)) :
      |deriv ψ r| ≤ 1 / (4 * L n) := by
    let N : ℕ := n + 1
    have hrN : r < (N : ℝ) + 1 / 2 := by push_cast [N]; linarith [hr.2]
    have hev : ψ =ᶠ[𝓝 r] fun q => (∑ k ∈ Finset.range N, term k q) + ∑' k : ℕ, coeff (k + N) :=
      Filter.mem_of_superset (Iio_mem_nhds hrN) fun q hq => hψ_local N hq
    have hderiv_eq : deriv ψ r = deriv (term n) r := by
      rw [hev.deriv_eq]
      have hterm_diff (k : ℕ) : Differentiable ℝ (term k) :=
        (contDiff_const.mul (contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)))).differentiable (by simp)
      have hfin_d : deriv (fun q => (∑ k ∈ Finset.range N, term k q) + ∑' k : ℕ, coeff (k + N)) r =
          ∑ k ∈ Finset.range N, deriv (term k) r := by
        rw [deriv_add_const]
        exact deriv_fun_sum fun k _ => hterm_diff k r
      rw [hfin_d]
      refine Finset.sum_eq_single n (fun k hk hne => ?_) (fun hnot => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) hnot)
      have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hne
      have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      by_cases hgt : (k : ℝ) + 1 < r
      · have hevk : term k =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (Ioi_mem_nhds hgt) fun q hq => hterm_zero k hq.le
        rw [hevk.deriv_eq, deriv_const]
      · have hr_eq : r = (k : ℝ) + 1 := le_antisymm (not_lt.1 hgt) (by linarith [hr.1])
        have harg : 2 * (r - k) - 1 = 1 := by linarith
        have hst0 : deriv Real.smoothTransition 1 = 0 := by
          have hd := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (1 : ℝ)).hasDerivAt
          have hdr : HasDerivWithinAt Real.smoothTransition 0 (Ici 1) 1 :=
            (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
              (fun q hq => Real.smoothTransition.one_of_one_le hq) (Real.smoothTransition.one_of_one_le le_rfl)
          have h1 : derivWithin Real.smoothTransition (Ici 1) 1 = 0 := hdr.derivWithin (uniqueDiffWithinAt_Ici 1)
          have h2 : derivWithin Real.smoothTransition (Ici 1) 1 = deriv Real.smoothTransition 1 :=
            hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)
          exact h2.symm.trans h1
        have hterm_d : HasDerivAt (fun q => coeff k * (1 - Real.smoothTransition (2 * (q - k) - 1)))
            (coeff k * (0 - deriv Real.smoothTransition (2 * (r - k) - 1) * (2 * 1))) r :=
          ((hasDerivAt_const r (1 : ℝ)).sub
            (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r
              (((hasDerivAt_id r |>.sub_const (k : ℝ)).const_mul 2).sub_const 1))).const_mul (coeff k)
        change deriv (fun q => coeff k * (1 - Real.smoothTransition (2 * (q - k) - 1))) r = 0
        rw [hterm_d.deriv, harg, hst0]
        simp
    rw [hderiv_eq]
    have hch : HasDerivAt (fun q => coeff n * (1 - Real.smoothTransition (2 * (q - n) - 1)))
        (coeff n * (0 - deriv Real.smoothTransition (2 * (r - n) - 1) * (2 * 1))) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub
        (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r
          (((hasDerivAt_id r |>.sub_const (n : ℝ)).const_mul 2).sub_const 1))).const_mul (coeff n)
    change |deriv (fun q => coeff n * (1 - Real.smoothTransition (2 * (q - n) - 1))) r| ≤ _
    rw [hch.deriv]
    have hbd_c : coeff n ≤ 1 / (8 * C₀ * L n) := min_le_right _ _
    have hst_bd := hC₀_bd (2 * (r - n) - 1)
    calc |coeff n * (0 - deriv Real.smoothTransition (2 * (r - n) - 1) * (2 * 1))|
        = 2 * coeff n * |deriv Real.smoothTransition (2 * (r - n) - 1)| := by
          simp only [zero_sub, mul_one, mul_neg, abs_neg, abs_mul, abs_of_pos (hcoeff_pos n),
                     abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ 2 * (1 / (8 * C₀ * L n)) * C₀ := by
          nlinarith [hcoeff_pos n, hbd_c, hst_bd, abs_nonneg (deriv Real.smoothTransition (2 * (r - n) - 1)), hC₀_ge, hL_ge_1 n]
      _ = 1 / (4 * L n) := by field_simp; ring
  let h : S → ℝ := fun s => ψ (f s)
  have hh_sm : ContMDiff I₃ 𝓘(ℝ, ℝ) ∞ h := hψ_sm.contMDiff.comp hf_sm
  have hh_pos (s : S) : 0 < h s := hψ_pos (f s)
  have hh_prop (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ s : S, η ≤ h s → s ∈ K N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun s hs => ?_⟩
    by_contra hnot
    have hf_ge : (N : ℝ) ≤ f s := by
      cases N with
      | zero => simpa using hf_nn s
      | succ k =>
        by_contra hlt; push Not at hlt
        exact hnot (hf_prop k s (by push_cast at hlt; exact hlt))
    have hle_ε : h s ≤ ε N := hψ_le_ε N hf_ge
    have hε_lt : ε N < η := by
      calc ε N ≤ 1 / ((N : ℝ) + 1) := hε_le_inv N
        _ < η := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < η * (N : ℝ) := by
            have := (div_lt_iff₀ hη).1 hN; linarith
          linarith
    linarith
  have hh_in_N {t : ℝ} {s : S} (ht : |t| ≤ h s) : (t, s) ∈ (A.N : Set (ℝ × S)) := by
    have hex : ∃ m : ℕ, s ∈ K (m + 1) := ⟨Nat.floor (f s), hf_prop _ s (Nat.lt_floor_add_one (f s))⟩
    let n : ℕ := Nat.find hex
    have hs_in : s ∈ K (n + 1) := Nat.find_spec hex
    have hle_ε : h s ≤ ε n := by
      cases hn : n with
      | zero => exact hψ_le_ε 0 (by simpa using hf_nn s)
      | succ k =>
        have hnot : s ∉ K (k + 1) := Nat.find_min hex (by omega)
        have hf_ge : (k : ℝ) + 1 ≤ f s := by
          by_contra hlt; push Not at hlt; exact hnot (hf_prop k s hlt)
        exact hψ_le_ε (k + 1) (by push_cast; exact hf_ge)
    have ht_Icc : t ∈ Icc (-(εr n)) (εr n) := abs_le.1 (ht.trans (hle_ε.trans (hε_le_r n)))
    exact hεr_N n ⟨ht_Icc, hs_in⟩
  have hh_quad_bd {t : ℝ} {s : S} (ht : |t| ≤ h s) (v : TangentSpace I₃ s) :
      (1 / 4 : ℝ) * a.metric.form s v v ≤ sliceQuad A (t, s) v := by
    have hex : ∃ m : ℕ, s ∈ K (m + 1) := ⟨Nat.floor (f s), hf_prop _ s (Nat.lt_floor_add_one (f s))⟩
    let n : ℕ := Nat.find hex
    have hs_in : s ∈ K (n + 1) := Nat.find_spec hex
    have hle_ε : h s ≤ ε n := by
      cases hn : n with
      | zero => exact hψ_le_ε 0 (by simpa using hf_nn s)
      | succ k =>
        have hnot : s ∉ K (k + 1) := Nat.find_min hex (by omega)
        have hf_ge : (k : ℝ) + 1 ≤ f s := by
          by_contra hlt; push Not at hlt; exact hnot (hf_prop k s hlt)
        exact hψ_le_ε (k + 1) (by push_cast; exact hf_ge)
    have ht_Icc : t ∈ Icc (-(εr n)) (εr n) := abs_le.1 (ht.trans (hle_ε.trans (hε_le_r n)))
    exact hεr_bd n t ht_Icc s hs_in v
  have hh_grad_bd (s : S) (v : TangentSpace I₃ s) :
      |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) h s v)| ≤ (1 / 4 : ℝ) * Real.sqrt (a.metric.form s v v) := by
    let n : ℕ := Nat.floor (f s)
    have hf_mem : f s ∈ Ico (n : ℝ) ((n : ℝ) + 1) :=
      ⟨Nat.floor_le (hf_nn s), Nat.lt_floor_add_one (f s)⟩
    have hs_in : s ∈ K (n + 1) := hf_prop n s hf_mem.2
    have hch := mfderiv_comp_apply s (hψ_sm.differentiable (by simp) (f s)).mdifferentiableAt
      ((hf_sm s).mdifferentiableAt (by simp)) v
    change |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) (ψ ∘ f) s v)| ≤ _
    have hfd : id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) (ψ ∘ f) s v) =
        deriv ψ (f s) * id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v) := by
      rw [hch, mfderiv_eq_fderiv]
      have h1 : fderiv ℝ ψ (f s) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv ψ (f s)) :=
        (hψ_sm.differentiable (by simp) (f s)).hasDerivAt.hasFDerivAt.fderiv
      change (fderiv ℝ ψ (f s)) (id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)) = _
      rw [h1, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, mul_comm]
    rw [hfd, abs_mul]
    have hd1 : |deriv ψ (f s)| ≤ 1 / (4 * L n) := hψ_deriv_bd n hf_mem
    have hg_nn : 0 ≤ a.metric.form s v v := by
      by_cases hv : v = 0; · simp [hv]
      · exact (a.positive s v hv).le
    have hd2 : |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)| ≤ L n * Real.sqrt (a.metric.form s v v) := by
      have hsq : (id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)) ^ 2 ≤ (L n) ^ 2 * a.metric.form s v v :=
        (hLr_bd n s hs_in v).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hLr_ge n]) (hL_ge_r n) 2) hg_nn)
      have hsq2 : |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)| ^ 2 ≤ (L n * Real.sqrt (a.metric.form s v v)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hg_nn]; exact hsq
      exact le_of_sq_le_sq hsq2 (mul_nonneg (by linarith [hL_ge_1 n]) (Real.sqrt_nonneg _))
    have hLp : 0 < L n := by linarith [hL_ge_1 n]
    calc |deriv ψ (f s)| * |id (α := ℝ) (mfderiv I₃ 𝓘(ℝ, ℝ) f s v)|
        ≤ (1 / (4 * L n)) * (L n * Real.sqrt (a.metric.form s v v)) :=
          mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
      _ = (1 / 4 : ℝ) * Real.sqrt (a.metric.form s v v) := by
          have hLn : L n ≠ 0 := hLp.ne'
          field_simp
  let U : TopologicalSpace.Opens (ℝ × S) :=
    ⟨{z : ℝ × S | |z.1| < h z.2},
     isOpen_lt continuous_fst.abs (hh_sm.continuous.comp continuous_snd)⟩
  have hU_sub : (U : Set (ℝ × S)) ⊆ (A.N : Set (ℝ × S)) := fun _ hz => hh_in_N hz.le
  have hU_covers : ∀ s : S, ((0 : ℝ), s) ∈ U := fun s => by simpa [U] using hh_pos s
  have hU_ne : Nonempty U := ⟨⟨(0, Classical.choice inferInstance), hU_covers _⟩⟩
  have hU_loc : ∀ z ∈ U, ∃ i, z ∈ (A.P i).domain ∧ A.B =ᶠ[𝓝 z] (A.P i).form :=
    fun z hz => A.local_rep z (hU_sub hz)
  obtain ⟨G', hG'_eq, hG'_vac⟩ := realize_glued_vacuum A.P U hU_ne A.B hU_loc
  let A' : WholeSliceRealization a := ⟨A.P, U, hU_covers, A.B, hU_loc, G', hG'_eq, hG'_vac⟩
  exact slab_is_ghDevelopment A' K h hh_sm hh_pos hh_prop
    (fun _ => Iff.rfl) (fun ht v => hh_quad_bd ht v) hh_grad_bd

/-! ## 4. Unconditional 4D Choquet-Bruhat--Geroch MGHD Theorem -/

/-- **Existence of a 4D Maximal Globally Hyperbolic Vacuum Development**
(Choquet-Bruhat--Geroch 1969): every smooth, connected, Hausdorff,
second-countable, nonempty 3-manifold with constrained vacuum initial data
admits a maximal globally hyperbolic vacuum Einstein development. -/
theorem choquet_bruhat_geroch_mghd_exists.{uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] [Nonempty S] [ConnectedSpace S]
    (a : VacuumInitialData Vec3 S) :
    ∃ D_max : GHDevelopment.{0, 0, uS, 0} a Vec4,
      IsMaximalDevelopment.{0, uS, 0, 0, 0} D_max := by
  obtain ⟨D₀⟩ := exists_ghDevelopment_of_vacuumInitialData a
  obtain ⟨D_max, _, _, hmax⟩ := mghd_exists splitChart.symm.toLinearEquiv.finrank_eq D₀
  exact ⟨D_max, hmax⟩

/-- **Uniqueness of the 4D Maximal Globally Hyperbolic Vacuum Development**
(Choquet-Bruhat--Geroch 1969): any two maximal globally hyperbolic vacuum
developments of the same initial data are related by a unique Cauchy-fixing
time-oriented global isometry. -/
theorem choquet_bruhat_geroch_mghd_unique.{uM₁, uM₂, uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [Nonempty S] {a : VacuumInitialData Vec3 S}
    {D₁ : GHDevelopment.{uM₁, 0, uS, 0} a Vec4}
    {D₂ : GHDevelopment.{uM₂, 0, uS, 0} a Vec4}
    (hmax₁ : IsMaximalDevelopment.{0, uS, 0, 0, uM₁} D₁)
    (hmax₂ : IsMaximalDevelopment.{0, uS, 0, 0, uM₂} D₂) :
    ∃! ι : D₁.M → D₂.M, IsCauchyFixingIsometry D₁ D₂ ι :=
  mghd_unique harmonicVacuumWaveSystem4.{0} splitChart.symm.toLinearEquiv.finrank_eq
    hmax₁ hmax₂ (commonSubdev_of_ghDevelopments D₁ D₂)

/-- **Choquet-Bruhat--Geroch Maximal Globally Hyperbolic Development Theorem**
(1969): unconditional existence and uniqueness up to unique Cauchy-fixing
time-oriented global isometry for smooth 4D vacuum Einstein initial data. -/
theorem choquet_bruhat_geroch_mghd.{uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] [Nonempty S] [ConnectedSpace S]
    (a : VacuumInitialData Vec3 S) :
    ∃ D_max : GHDevelopment.{0, 0, uS, 0} a Vec4,
      IsMaximalDevelopment.{0, uS, 0, 0, 0} D_max ∧
      ∀ D' : GHDevelopment.{0, 0, uS, 0} a Vec4,
        IsMaximalDevelopment.{0, uS, 0, 0, 0} D' →
        ∃! ι : D_max.M → D'.M, IsCauchyFixingIsometry D_max D' ι := by
  obtain ⟨D_max, hmax⟩ := choquet_bruhat_geroch_mghd_exists a
  exact ⟨D_max, hmax, fun _ hmax' => choquet_bruhat_geroch_mghd_unique hmax hmax'⟩

/-- **Universal extension property of the 4D MGHD** (Sbierski 2016, Theorem 2.8):
every globally hyperbolic vacuum development `D'` of the same initial data
embeds into any maximal globally hyperbolic development `D_max` via a **unique**
Cauchy-fixing time-oriented isometric open embedding. -/
theorem choquet_bruhat_geroch_mghd_extends.{uM₁, uM₂, uS}
    {S : Type uS} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    [Nonempty S] {a : VacuumInitialData Vec3 S}
    {D_max : GHDevelopment.{uM₁, 0, uS, 0} a Vec4}
    (hmax : IsMaximalDevelopment.{0, uS, 0, 0, uM₁} D_max)
    (D' : GHDevelopment.{uM₂, 0, uS, 0} a Vec4) :
    ∃! ι : D'.M → D_max.M, IsCauchyFixingEmbedding D' D_max ι := by
  have hdim : Module.finrank ℝ (ℝ × Vec3) = Module.finrank ℝ Vec4 :=
    splitChart.symm.toLinearEquiv.finrank_eq
  obtain ⟨D_max', ι₁, hι₁, hmax'⟩ := mghd_exists hdim D'
  obtain ⟨ι₂, hι₂, _⟩ := choquet_bruhat_geroch_mghd_unique hmax' hmax
  exact ⟨ι₂ ∘ ι₁, hι₁.comp hι₂.1, fun ι' hι' =>
    IsCauchyFixingEmbedding.unique hdim hι' (hι₁.comp hι₂.1)⟩

end
end TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment
