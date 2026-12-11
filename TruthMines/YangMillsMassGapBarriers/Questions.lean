import TruthMines.Frontier
import TruthMines.YangMillsMassGapBarriers.AsymptoticFreedomScalingLaw
import TruthMines.YangMillsMassGapBarriers.AxialGaugeBianchiObstruction
import TruthMines.YangMillsMassGapBarriers.MayerPolymerPhaseBarrier
import TruthMines.YangMillsMassGapBarriers.OsterwalderSchraderContinuumReduction

/-!
# Frontier Registry: Four-Dimensional Yang–Mills Mass Gap Scaling Laws, Reductions, and Barriers

Registers four settled pure-kernel theorem packages for `yang-mills-mass-gap`:
1. `YangMillsAsymptoticFreedomScalingAndSubcriticalCollapse`
2. `YangMillsAxialGaugeBianchiHypersurfaceAndTorusKernelObstruction`
3. `YangMillsMinimaxMayerActivityAndSUNUniformPlaquetteBarrier`
4. `YangMillsOsterwalderSchraderTransferReductionAndUVDecouplingBarrier`
-/

namespace TruthMines.YangMillsMassGapBarriers

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

/-- Universal `51 / 121` two-loop pure Yang–Mills exponent identity, unit physical mass of the
Wilson `β = 2 N / g₀²` two-loop lattice spacing `a(β) ∝ β^(+51/121) exp(-β / (4 N b₀))`
(Berg and Clarke, Eq. (34)), non-weakening renormalization-group scaling equivalence, sub-critical /
single-plaquette Bessel gap divergence (`α < 1 / (4 N b₀)`, with separated two-point correlation
collapse under `|S2c(β)| ≤ M * exp(-m_phys(β) * r)` at fixed `r > 0` for `β`-independent `M`), and
super-critical exponential gapless collapse (`α > 1 / (4 N b₀)`). -/
@[open_question, search_keys "Yang-Mills mass gap asymptotic freedom scaling" "single-plaquette continuum triviality"]
def YangMillsAsymptoticFreedomScalingAndSubcriticalCollapse : Prop :=
  (∀ N : ℝ, N ≠ 0 → ymTwoLoopExponent N = 51 / 121) ∧
  (∀ (LambdaL N b0 gamma beta : ℝ),
      0 < LambdaL → 0 < N → 0 < b0 → 0 < beta →
      physicalMassAtCoupling (asymptoticFreedomSpacing LambdaL N b0 gamma)
        LambdaL N b0 gamma beta = 1) ∧
  (∀ (DeltaLat : ℝ → ℝ) (LambdaL N b0 gamma mPhys : ℝ),
      0 < LambdaL → 0 < N → 0 < b0 →
      (Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL N b0 gamma)
          Filter.atTop (nhds mPhys) ↔
        Filter.Tendsto
          (fun beta => beta ^ (-gamma) * Real.exp (beta / (4 * N * b0)) * DeltaLat beta)
          Filter.atTop (nhds (mPhys / (LambdaL * (2 * N * b0) ^ gamma))))) ∧
  (∀ (DeltaLat S2c : ℝ → ℝ) (LambdaL N b0 gamma C k alpha M r : ℝ),
      0 < LambdaL → 0 < N → 0 < b0 → 0 < C → alpha < 1 / (4 * N * b0) → 0 < r →
      (∀ᶠ beta in Filter.atTop, C * beta ^ (-k) * Real.exp (-alpha * beta) ≤ DeltaLat beta) →
      (∀ᶠ beta in Filter.atTop,
        |S2c beta| ≤ M * Real.exp (-physicalMassAtCoupling DeltaLat LambdaL N b0 gamma beta * r)) →
      Filter.Tendsto S2c Filter.atTop (nhds 0)) ∧
  (∀ (DeltaLat : ℝ → ℝ) (LambdaL N b0 gamma C k alpha : ℝ),
      0 < LambdaL → 0 < N → 0 < b0 → 0 < C → 1 / (4 * N * b0) < alpha →
      (∀ᶠ beta in Filter.atTop, 0 ≤ DeltaLat beta) →
      (∀ᶠ beta in Filter.atTop, DeltaLat beta ≤ C * beta ^ k * Real.exp (-alpha * beta)) →
      Filter.Tendsto (physicalMassAtCoupling DeltaLat LambdaL N b0 gamma)
        Filter.atTop (nhds 0))

theorem yangMillsAsymptoticFreedomScalingAndSubcriticalCollapse_proved :
    YangMillsAsymptoticFreedomScalingAndSubcriticalCollapse :=
  ⟨fun _ hne => ymTwoLoopExponent_eq_universal hne,
   fun _ _ _ _ _ hL hN hb0 hb => physicalMassAtCoupling_self_eq_one hL hN hb0 hb,
   fun DeltaLat _ _ _ _ _ hL hN hb0 =>
     continuum_mass_gap_iff_rg_envelope_limit DeltaLat hL hN hb0,
   fun DeltaLat S2c _ _ _ _ _ _ _ _ _ hL hN hb0 hC ha hr hgap hcorr =>
     subcritical_lattice_gap_collapses_separated_correlator
       DeltaLat S2c hL hN hb0 hC ha hr hgap hcorr,
   fun DeltaLat _ _ _ _ _ _ _ hL hN hb0 hC ha hnn hup =>
     supercritical_lattice_gap_forces_zero_physical_mass DeltaLat hL hN hb0 hC ha hnn hup⟩

/-- Two-dimensional vs. four-dimensional hypercubic spanning-tree plaquette surplus
(`3 L⁴ + 4 L³` in 4D vs. `0` in 2D), exact non-abelian 3-cube single-constraint Bianchi locus
characterization (`Set.range ∂₁ = {W ∈ G⁶ | W₆ W₅ W₄ W₃ W₂ W₁ = 1}`, parametrized by `G⁵`—one
`G`-valued constraint in `G⁶`, of real codimension `dim G`, e.g. `3` for `SU(2)`—a proper subset of
`G⁶` for every nontrivial group and of cardinality `|Im(∂₁)| = |G|⁵ < |G|⁶` for every finite
nontrivial group), and failure of both infinite-distance clustering and `SO(4)` rotational
invariance for factorized periodic 4D torus cosine two-point kernels (`10.5281/zenodo.24991058`). -/
@[open_question, search_keys "Yang-Mills lattice Bianchi identity axial gauge" "4D torus two-point clustering SO4"]
def YangMillsAxialGaugeBianchiHypersurfaceAndTorusKernelObstruction : Prop :=
  (∀ L : ℕ, hypercubicPlaquettesZ 2 L - hypercubicCycleRankZ 2 L = 0 ∧
      hypercubicPlaquettesZ 4 L - hypercubicCycleRankZ 4 L = 3 * (L : ℤ) ^ 4 + 4 * (L : ℤ) ^ 3) ∧
  (∀ (G : Type) [Group G],
      Set.range (cubeFaceHolonomies (G := G)) =
        {W : G × G × G × G × G × G |
          W.2.2.2.2.2 * W.2.2.2.2.1 * W.2.2.2.1 * W.2.2.1 * W.2.1 * W.1 = 1}) ∧
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (Finset.univ.image (cubeFaceHolonomies (G := G))).card = Fintype.card G ^ 5) ∧
  (∀ beta : ℝ, beta ≠ 0 →
      (¬ ∃ L : ℝ, Filter.Tendsto
          (fun t : ℝ => factorizedCosineTwoPoint4 beta (timeAxisVec4 t) 0)
          Filter.atTop (nhds L)) ∧
      (∑ μ : Fin 4, (vec4 (5 * Real.pi / 3) 0 0 0 μ) ^ 2 =
          ∑ μ : Fin 4, (vec4 Real.pi (4 * Real.pi / 3) 0 0 μ) ^ 2 ∧
        factorizedCosineTwoPoint4 beta (vec4 (5 * Real.pi / 3) 0 0 0) 0 ≠
          factorizedCosineTwoPoint4 beta (vec4 Real.pi (4 * Real.pi / 3) 0 0) 0))

theorem yangMillsAxialGaugeBianchiHypersurfaceAndTorusKernelObstruction_proved :
    YangMillsAxialGaugeBianchiHypersurfaceAndTorusKernelObstruction :=
  ⟨fun L => ⟨(planar_plaquettes_eq_cycle_rank L).2.2, (four_dim_bianchi_surplus_eq L).2.2⟩,
   fun G _ => range_cubeFaceHolonomies_eq_bianchi_hypersurface G,
   fun G _ _ _ => card_range_cubeFaceHolonomies G,
   fun _ hbeta =>
     ⟨factorizedCosineTwoPoint4_no_cluster_limit hbeta,
      ⟨(factorizedCosineTwoPoint4_breaks_SO4_rotation_invariance hbeta).1,
       (factorizedCosineTwoPoint4_breaks_SO4_rotation_invariance hbeta).2.2.2⟩⟩⟩

/-- Universal minimax single-plaquette Mayer activity identity
`min_{Z > 0} max_{x ∈ [c₀, 1]} |exp(β x)/Z - 1| = (exp((1 - c₀) β) - 1) / (exp((1 - c₀) β) + 1)`,
exact uniform single-plaquette bound equivalence `β < log((M + 1)/(M - 1)) / (1 - c₀)`, and
explicit `SU(N)` center-element violation of the uniform single-plaquette bound
`M |exp(β Re Tr(U)/N)/Z - 1| < 1` above `β_max(N, M)` for all `N ≥ 2`. -/
@[open_question, search_keys "Yang-Mills uniform single-plaquette Mayer activity bound" "SU(N) center Mayer activity"]
def YangMillsMinimaxMayerActivityAndSUNUniformPlaquetteBarrier : Prop :=
  (∀ c0 beta Z : ℝ, c0 < 1 → 0 < beta → 0 < Z →
      minimaxMayerActivity c0 beta ≤ mayerEndpointActivity c0 beta Z) ∧
  (∀ c0 M beta : ℝ, c0 < 1 → 1 < M → 0 < beta →
      ((∃ Z : ℝ, 0 < Z ∧ M * mayerEndpointActivity c0 beta Z < 1) ↔
        beta < uniformActivityThresholdBeta c0 M)) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ M beta Z : ℝ, 1 < M → 0 < Z →
      uniformActivityThresholdBeta (Real.cos (2 * Real.pi / (N : ℝ))) M ≤ beta →
      ∃ U : Matrix (Fin N) (Fin N) ℂ,
        U * U.conjTranspose = 1 ∧
          U.det = 1 ∧
          1 ≤ M * |Real.exp (beta * ((U.trace).re / (N : ℝ))) / Z - 1|)

theorem yangMillsMinimaxMayerActivityAndSUNUniformPlaquetteBarrier_proved :
    YangMillsMinimaxMayerActivityAndSUNUniformPlaquetteBarrier :=
  ⟨fun _ _ _ hc0 hb hZ => minimaxMayerActivity_le_mayerEndpointActivity hc0 hb hZ,
   fun _ _ _ hc0 hM hb => uniform_single_plaquette_bound_iff_beta_lt_threshold hc0 hM hb,
   fun _ hN _ _ _ hM hZ hbeta =>
     suN_uniform_single_plaquette_bound_fails_at_finite_coupling hN hM hZ hbeta⟩

/-- Non-weakening equivalence between reflection-positive transfer-matrix contraction on `Ω⊥` and
variance-normalized connected exponential clustering, nonvanishing (`S2c t₀ ≠ 0`) and exponential
decay (`|S2c t| ≤ vMax * exp(-m₀ * t)`) of a selected limiting continuum two-point correlator for a
given observable sequence `A k` across scale-varying lattice transfer systems (bounding the selected
correlator channel rather than unseen states of a full continuum Hamiltonian spectrum), 1D
Ornstein–Uhlenbeck satisfaction of `UVUncoupledContinuumPredicate`, and exact equivalence
`HasYangMillsUVScaling N Q ↔ IsNonTrivialSeparatedQFT Q` (`N ≥ 2`) for the cited 4D Wightman
specification in `ClayStatement.lean` (`10.5281/zenodo.24907764`). -/
@[open_question, search_keys "Osterwalder-Schrader transfer matrix mass gap" "Yang-Mills UV scaling correlation convergence"]
def YangMillsOsterwalderSchraderTransferReductionAndUVDecouplingBarrier : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (S : ReflectionPositiveTransferSystem H) (r : ℝ), 0 ≤ r →
      ((∀ ψ : H, ⟪ψ, S.vacuum⟫ = 0 → ‖S.T ψ‖ ≤ r * ‖ψ‖) ↔
        (∀ (x y : H) (n : ℕ),
          |S.connectedCorrelator x y n| ≤ r ^ n * ‖S.fluctuate x‖ * ‖S.fluctuate y‖))) ∧
  (∀ (H : ℕ → Type) [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
      (S : ∀ k, ReflectionPositiveTransferSystem (H k))
      (A : ∀ k, H k) (a Delta : ℕ → ℝ) (S2c : ℝ → ℝ) (m0 vMin vMax t0 : ℝ),
      (∀ k, 0 < a k) → (∀ k, 0 ≤ Delta k) →
      Filter.Tendsto Delta Filter.atTop (nhds 0) → 0 < m0 → (∀ k, m0 ≤ Delta k / a k) →
      (∀ k (ψ : H k), ⟪ψ, (S k).vacuum⟫ = 0 →
        ‖(S k).T ψ‖ ≤ Real.exp (-Delta k) * ‖ψ‖) →
      (∀ k, ‖(S k).fluctuate (A k)‖ ^ 2 ≤ vMax) → 0 < vMin → 0 < t0 →
      (∀ᶠ k in Filter.atTop,
        vMin ≤ |(S k).connectedCorrelator (A k) (A k) ⌊t0 / a k⌋₊|) →
      (∀ t : ℝ, 0 < t →
        Filter.Tendsto (fun k => (S k).connectedCorrelator (A k) (A k) ⌊t / a k⌋₊)
          Filter.atTop (nhds (S2c t))) →
      S2c t0 ≠ 0 ∧ ∀ t : ℝ, 0 < t → |S2c t| ≤ vMax * Real.exp (-m0 * t)) ∧
  (∀ TargetGroup : Type, UVUncoupledContinuumPredicate TargetGroup) ∧
  (∀ (N : ℕ) (Q : WightmanQFT4D),
      2 ≤ N → (HasYangMillsUVScaling N Q ↔ IsNonTrivialSeparatedQFT Q))

theorem yangMillsOsterwalderSchraderTransferReductionAndUVDecouplingBarrier_proved :
    YangMillsOsterwalderSchraderTransferReductionAndUVDecouplingBarrier :=
  ⟨fun _ _ _ S _ hr => S.vacuumOrthogContraction_iff_connected_clustering hr,
   fun H _ _ S A a Delta S2c _ _ _ _ ha hDnn hDz hm0 hpg hcon hvar hvMin ht0 hsep hconv =>
     let h := continuum_mass_gap_of_lattice_transfer_convergence
       H S A a Delta S2c ha hDnn hDz hm0 hpg hcon hvar hvMin ht0 hsep hconv
     ⟨h.2.2.1, h.2.2.2⟩,
   uvUncoupledContinuumPredicate_holds_for_every_group,
   fun _ Q hN => hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT hN Q⟩

end TruthMines.YangMillsMassGapBarriers
