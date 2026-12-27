module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.MisnerCore

/-!
# Decoupled 3D Pure-Vacuum ODE Interface and Top-Level Claim Assembly

Defines the decoupled interface connecting the three independent 3D Riemannian / initial-data
modules to the already-proved 4D spacetime theorems (`MGHDBridge.lean` and `MisnerCore.lean`):

1. `PuncturedBridgePackage3` (produced by `S1S2BridgeODE.lean`): punctured smooth 3-manifold
   `S ≅ (S¹ × S²) \ {p_*}` with circle retraction `π_S1`, solid-torus flat-Misner chart `c_tor`,
   disjoint punctured flat-Kasner collar chart `c_punc` onto `{0 < ‖X‖ < 7}`, and smooth interior
   bridge data `D_bridge`.
2. `ExteriorFamilyPackage3` (produced by `ExteriorPolynomialODE.lean`): one-ended asymptotically
   flat structure `E` (`E.numEnds = 1`), base exterior data `D₀`, and for every compact `C ⊇ K₀`
   the continuum family `family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E` inside
   `protectedFiber3 E C D₀` with strictly monotone exterior scalar-curvature decay exponents.
3. `ScalarCurvaturePowerNonIsometry3` (proved by `NonIsometricFamily.lean`): distinct positive
   exterior scalar-curvature decay exponents on a one-ended AF 3-manifold preclude global smooth
   Riemannian isometry (`¬ AreRiemannianIsometric3`).
4. `claim_of_packages`: kernel-checked top-level assembly proving
   `Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon` directly from (1)–(3).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle Finset
open scoped Manifold ContDiff Real BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Constant flat-Kasner extrinsic-curvature bilinear form `diag(-2, -2, +1)` on `Vec3 = ℝ³`,
satisfying `tr_δ K = -3` and `|K|_δ² = (-2)² + (-2)² + 1² = 9 = (tr_δ K)²`. -/
def flatKasnerBilin3 : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  -(2 : ℝ) • ((EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.proj (0 : Fin 3)) +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.proj (1 : Fin 3))) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.proj (2 : Fin 3))

@[simp]
lemma flatKasnerBilin3_apply (u v : Vec3) :
    flatKasnerBilin3 u v = -2 * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2 := by
  simp [flatKasnerBilin3, EuclideanSpace.proj]
  ring

lemma flatKasnerBilin3_symm (u v : Vec3) :
    flatKasnerBilin3 u v = flatKasnerBilin3 v u := by
  simp only [flatKasnerBilin3_apply]
  ring

/-- Pointwise exterior power-law enclosure `c_lo ‖y‖^{-p} ≤ R_g(e⁻¹ y) ≤ c_hi ‖y‖^{-p}` of the
intrinsic 3D scalar curvature on `E.endChart 0`, expressed via the algebraic Hamiltonian-constraint
quantity `|K(s)|_{g(s)}² - (tr_g K(s))²` in a `g(s)`-orthonormal tangent basis `b`. -/
def HasVacuumScalarCurvatureBoundsOnEnd3
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (D : AsymptoticallyFlatVacuumData3 E)
    (p R_start c_lo c_hi : ℝ) : Prop :=
  0 < p ∧ E.R₀ + 1 ≤ R_start ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧
    ∀ y : Vec3, R_start ≤ ‖y‖ →
      let s := (E.endChart ⟨0, E.one_le_numEnds⟩).symm y
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ s))) ℝ (TangentSpace I₃ s),
        (∀ i j, D.toVacuumInitialData.metric.form s (b i) (b j) = if i = j then 1 else 0) ∧
        c_lo * ‖y‖ ^ (-p) ≤
          (∑ i, ∑ j, (D.toVacuumInitialData.second s (b i) (b j)) ^ 2) -
            (D.toVacuumInitialData.metric.meanCurvature D.toVacuumInitialData.second s) ^ 2 ∧
        (∑ i, ∑ j, (D.toVacuumInitialData.second s (b i) (b j)) ^ 2) -
          (D.toVacuumInitialData.metric.meanCurvature D.toVacuumInitialData.second s) ^ 2 ≤
          c_hi * ‖y‖ ^ (-p)

/-- Target proposition proved by `NonIsometricFamily.lean`: on any one-ended (`E.numEnds = 1`)
asymptotically flat 3-manifold `(S, E)`, two vacuum initial data sets whose exterior scalar
curvatures decay at distinct positive power rates `p₁ ≠ p₂` cannot be globally Riemannian
isometric. -/
def ScalarCurvaturePowerNonIsometry3 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [Nonempty S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S),
    E.numEnds = 1 →
    ∀ (D₁ D₂ : AsymptoticallyFlatVacuumData3 E)
      (p₁ p₂ R₁ c₁ C₁ R₂ c₂ C₂ : ℝ),
      HasVacuumScalarCurvatureBoundsOnEnd3 E D₁ p₁ R₁ c₁ C₁ →
      HasVacuumScalarCurvatureBoundsOnEnd3 E D₂ p₂ R₂ c₂ C₂ →
      p₁ ≠ p₂ →
      ¬ AreRiemannianIsometric3
          D₁.toVacuumInitialData.metric D₂.toVacuumInitialData.metric

/-- Smooth connected Hausdorff second-countable 3-manifold carrier for `PuncturedBridgePackage3`. -/
structure PuncturedBridgeSpace3 where
  S : Type
  [ts : TopologicalSpace S]
  [t2 : T2Space S]
  [sc : SecondCountableTopology S]
  [conn : ConnectedSpace S]
  [ne : Nonempty S]
  [cs : ChartedSpace Vec3 S]
  [man : IsManifold I₃ ∞ S]

attribute [instance] PuncturedBridgeSpace3.ts PuncturedBridgeSpace3.t2
  PuncturedBridgeSpace3.sc PuncturedBridgeSpace3.conn PuncturedBridgeSpace3.ne
  PuncturedBridgeSpace3.cs PuncturedBridgeSpace3.man

/-- Target package constructed by `S1S2BridgeODE.lean`: punctured smooth 3-manifold
`S ≅ (S¹ × S²) \ {p_*}` bridging the solid-torus flat-Misner core `(misner3MetricBilin,
misner3SecondBilin)` to a punctured flat-Kasner ball `(euclidBilin3, flatKasnerBilin3)` on
`{X ∈ Vec3 | 0 < ‖X‖ < 7}` via elementary 1D vacuum ODEs. -/
structure PuncturedBridgePackage3 where
  space : PuncturedBridgeSpace3
  π_S1 : space.S → Circle
  hπ_cont : Continuous π_S1
  c_tor : OpenPartialHomeomorph space.S Vec3
  hc_tor_atlas : c_tor ∈ IsManifold.maximalAtlas I₃ ∞ space.S
  hc_tor_tgt : c_tor.target = torusBaseSet3
  hπ_ring : ∀ θ : ℝ,
    π_S1 (c_tor.symm (mkVec3 (10 * Real.cos θ) (10 * Real.sin θ) 0)) = Circle.exp θ
  K₀ : Set space.S
  hK₀_compact : IsCompact K₀
  hU_sub_K₀ : c_tor.source ⊆ K₀
  c_punc : OpenPartialHomeomorph space.S Vec3
  hc_punc_atlas : c_punc ∈ IsManifold.maximalAtlas I₃ ∞ space.S
  hc_punc_tgt : c_punc.target = {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ < 7}
  hK₀_disj_punc : Disjoint K₀ c_punc.source
  isCompact_compl_puncBall : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 7 →
    IsCompact (Set.univ \ (c_punc.symm '' {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ < r₁}))
  isClosed_puncClosedBall : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 7 →
    IsClosed (c_punc.symm '' {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ ≤ r₁})
  D_bridge : VacuumInitialData Vec3 space.S
  hD_tor_met : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
    D_bridge.metric.form s v₁ v₂ =
      misner3MetricBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)
  hD_tor_sec : ∀ s ∈ c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
    D_bridge.second s v₁ v₂ =
      misner3SecondBilin (c_tor s) (mfderiv I₃ I₃ c_tor s v₁) (mfderiv I₃ I₃ c_tor s v₂)
  hD_punc_met : ∀ X : Vec3, 0 < ‖X‖ → ‖X‖ < 7 →
    chartBilin3 c_punc D_bridge.metric.form X = euclidBilin3
  hD_punc_sec : ∀ X : Vec3, 0 < ‖X‖ → ‖X‖ < 7 →
    chartBilin3 c_punc D_bridge.second X = flatKasnerBilin3

/-- Properness at the puncture `0 ∈ Vec3`: any compact subset `K ⊆ B.space.S` is disjoint from a
sufficiently small punctured ball `B.c_punc.symm '' {0 < ‖X‖ ≤ δ}`, so `B.c_punc.symm` sends
`𝓝[≠] 0` to `cocompact B.space.S`. -/
lemma PuncturedBridgePackage3.tendsto_punc_symm_cocompact (B : PuncturedBridgePackage3) :
    Tendsto B.c_punc.symm (𝓝[≠] (0 : Vec3)) (cocompact B.space.S) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  let r_n : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n : ℕ, 0 < r_n n := fun n => by dsimp [r_n]; positivity
  have hr_lt7 : ∀ n : ℕ, r_n n < 7 := fun n => by
    dsimp [r_n]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  let O : ℕ → Set B.space.S := fun n =>
    (B.c_punc.symm '' {X : Vec3 | 0 < ‖X‖ ∧ ‖X‖ ≤ r_n n})ᶜ
  have hO_open : ∀ n : ℕ, IsOpen (O n) := fun n =>
    (B.isClosed_puncClosedBall (r_n n) (hr_pos n) (hr_lt7 n)).isOpen_compl
  have hO_mono : Monotone O := by
    intro m n hmn s hs hmem
    apply hs
    rcases hmem with ⟨X, ⟨hX0, hXn⟩, rfl⟩
    refine ⟨X, ⟨hX0, hXn.trans ?_⟩, rfl⟩
    dsimp [r_n]
    gcongr
  have hcover : K ⊆ ⋃ n : ℕ, O n := by
    intro s _
    rw [mem_iUnion]
    by_cases hs : s ∈ B.c_punc.source
    · have hXt : B.c_punc s ∈ B.c_punc.target := B.c_punc.map_source hs
      rw [B.hc_punc_tgt] at hXt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖B.c_punc s‖)
      refine ⟨N, ?_⟩
      intro hmem
      rcases hmem with ⟨X, ⟨hX0, hXN⟩, hsymm⟩
      have hX_tgt : X ∈ B.c_punc.target := by
        rw [B.hc_punc_tgt]
        exact ⟨hX0, lt_of_le_of_lt hXN (hr_lt7 N)⟩
      have hX_eq : X = B.c_punc s := by
        rw [← hsymm, B.c_punc.right_inv hX_tgt]
      rw [hX_eq] at hXN
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hgt : 1 / ((N : ℝ) + 1) < ‖B.c_punc s‖ := by
        rw [div_lt_iff₀ hposN]
        have h1 : 1 < (N : ℝ) * ‖B.c_punc s‖ := (div_lt_iff₀ hXt.1).mp hN
        linarith [hXt.1]
      linarith
    · refine ⟨0, ?_⟩
      intro hmem
      rcases hmem with ⟨X, ⟨hX0, hX0_le⟩, rfl⟩
      apply hs
      apply B.c_punc.map_target
      rw [B.hc_punc_tgt]
      exact ⟨hX0, lt_of_le_of_lt hX0_le (hr_lt7 0)⟩
  obtain ⟨N, hK_sub⟩ := hK.elim_directed_cover O hO_open hcover hO_mono.directed_le
  have hmem_nhds : {X : Vec3 | ‖X‖ < r_n N} ∩ {(0 : Vec3)}ᶜ ∈ 𝓝[≠] (0 : Vec3) := by
    rw [mem_nhdsWithin]
    refine ⟨Metric.ball (0 : Vec3) (r_n N), Metric.isOpen_ball, Metric.mem_ball_self (hr_pos N), ?_⟩
    intro X ⟨hXb, hX0⟩
    refine ⟨?_, hX0⟩
    simpa [Metric.mem_ball, dist_zero_right] using hXb
  filter_upwards [hmem_nhds] with X ⟨hXlt, hXne⟩
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hXne)
  intro hmemK
  apply hK_sub hmemK
  exact ⟨X, ⟨hXpos, hXlt.le⟩, rfl⟩

/-- Target package constructed by `ExteriorPolynomialODE.lean` for any `B : PuncturedBridgePackage3`. -/
structure ExteriorFamilyPackage3 (B : PuncturedBridgePackage3) where
  E : AsymptoticallyFlatStructure3 B.space.S
  hEnds : E.numEnds = 1
  D₀ : AsymptoticallyFlatVacuumData3 E
  hD₀_on_K₀_met : ∀ s ∈ B.K₀,
    D₀.toVacuumInitialData.metric.form s = B.D_bridge.metric.form s
  hD₀_on_K₀_sec : ∀ s ∈ B.K₀,
    D₀.toVacuumInitialData.second s = B.D_bridge.second s
  familyOfCompact : ∀ (C : Set B.space.S), IsCompact C → B.K₀ ⊆ C →
    ∃ (family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E)
      (expFn R_fn cLoFn cHiFn : Set.Icc (0 : ℝ) 1 → ℝ),
      StrictMono expFn ∧
      (∀ α : Set.Icc (0 : ℝ) 1, family α ∈ protectedFiber3 E C D₀) ∧
      (∀ α : Set.Icc (0 : ℝ) 1,
        HasVacuumScalarCurvatureBoundsOnEnd3 E (family α)
          (expFn α) (R_fn α) (cLoFn α) (cHiFn α))

/-- **Top-Level Assembly Theorem**: combines `PuncturedBridgePackage3` (`S1S2BridgeODE.lean`),
`ExteriorFamilyPackage3` (`ExteriorPolynomialODE.lean`), and `ScalarCurvaturePowerNonIsometry3`
(`NonIsometricFamily.lean`) with `exists_maximalGloballyHyperbolicVacuumDevelopment4`
(`MGHDBridge.lean`) and `misnerCore_horizon_extensions_of_chart` (`MisnerCore.lean`) to establish
`Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon`. -/
public theorem claim_of_packages
    (B : PuncturedBridgePackage3)
    (F : ExteriorFamilyPackage3 B)
    (H_noniso : ScalarCurvaturePowerNonIsometry3) :
    Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon := by
  refine ⟨B.space.S, B.space.ts, B.space.t2, B.space.sc, B.space.conn,
    B.space.cs, B.space.man, F.E, F.D₀, B.K₀, F.hEnds, B.hK₀_compact, ?_⟩
  intro C hC_comp hK₀_sub_C
  have hD₀_mem : F.D₀ ∈ protectedFiber3 F.E C F.D₀ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨family, expFn, R_fn, cLoFn, cHiFn, hmono, hfam_mem, hfam_curv⟩ :=
    F.familyOfCompact C hC_comp hK₀_sub_C
  refine ⟨hD₀_mem, ⟨family, hfam_mem, ?_⟩, ?_⟩
  · intro α β hab
    exact H_noniso F.E F.hEnds (family α) (family β)
      (expFn α) (expFn β) (R_fn α) (cLoFn α) (cHiFn α) (R_fn β) (cLoFn β) (cHiFn β)
      (hfam_curv α) (hfam_curv β) (hmono.injective.ne hab)
  · intro D hD_mem
    refine ⟨exists_maximalGloballyHyperbolicVacuumDevelopment4 D.toVacuumInitialData, ?_⟩
    intro M tsM t2M scM connM csM manM g T m hmax
    let : TopologicalSpace M := tsM
    let : ChartedSpace Vec4 M := csM
    have hD_met : ∀ s ∈ B.c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
        D.toVacuumInitialData.metric.form s v₁ v₂ =
          misner3MetricBilin (B.c_tor s)
            (mfderiv I₃ I₃ B.c_tor s v₁) (mfderiv I₃ I₃ B.c_tor s v₂) := by
      intro s hs v₁ v₂
      have hsK₀ : s ∈ B.K₀ := B.hU_sub_K₀ hs
      have hsC : s ∈ C := hK₀_sub_C hsK₀
      rw [hD_mem.1 s hsC, F.hD₀_on_K₀_met s hsK₀]
      exact B.hD_tor_met s hs v₁ v₂
    have hD_sec : ∀ s ∈ B.c_tor.source, ∀ v₁ v₂ : TangentSpace I₃ s,
        D.toVacuumInitialData.second s v₁ v₂ =
          misner3SecondBilin (B.c_tor s)
            (mfderiv I₃ I₃ B.c_tor s v₁) (mfderiv I₃ I₃ B.c_tor s v₂) := by
      intro s hs v₁ v₂
      have hsK₀ : s ∈ B.K₀ := B.hU_sub_K₀ hs
      have hsC : s ∈ C := hK₀_sub_C hsK₀
      rw [hD_mem.2 s hsC, F.hD₀_on_K₀_sec s hsK₀]
      exact B.hD_tor_sec s hs v₁ v₂
    exact misnerCore_horizon_extensions_of_chart
      B.π_S1 B.hπ_cont B.c_tor B.hc_tor_atlas B.hc_tor_tgt B.hπ_ring
      B.K₀ B.hU_sub_K₀ D.toVacuumInitialData hD_met hD_sec hmax

end TruthMines.Results.CompactPastVacuumCauchyHorizon
