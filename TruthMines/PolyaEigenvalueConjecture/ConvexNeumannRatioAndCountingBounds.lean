import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TruthMines.PolyaEigenvalueConjecture.NearestNeighborForestLadder
import TruthMines.PolyaEigenvalueConjecture.BesselZeroAndWeylConstants
import TruthMines.PolyaEigenvalueConjecture.SpectralCountingAndReductions

/-!
# Sharpened `O(d²)` Convex Neumann Eigenvalue Ratios and the `ζ(3)` Multi-Scale Counting Bound

This module combines the All-Scale Nearest-Neighbor Forest Convex Separation Ladder
(`NearestNeighborForestLadder`), the universal discrete ladder inequality and Szegő–Weinberger
threshold bounds (`BesselZeroAndWeylConstants`), and Euclidean Lebesgue ball-packing / Voronoi
dimension bounds to prove two strict improvements for Neumann eigenvalues
`0 = μ_1 < μ_2 ≤ μ_3 ≤ ⋯` (`0 = eig 0 < eig 1 ≤ eig 2 ≤ ⋯`) on every nonempty bounded convex open
domain `Ω ⊂ ℝ^d` (`d ≥ 2`):

* **Sharpened Two-Sided `O(d²)` Convex Neumann Eigenvalue Ratio Bounds**:
  for all `2 ≤ l ≤ k` (`1 ≤ l - 1 ≤ k - 1` in `0`-based indexing),
  * `(π / (16 j_d))² * (k / l)^{2 / d} * μ_l ≤ μ_k`,
  * `μ_k ≤ (4 j_d / π)² * (1 + ⌈(k - l) / ⌈l / 2⌉⌉)² * μ_l ≤ (8 j_d / π)² * (k / l)² * μ_l`,
  * `μ_{l + ⌈l / 2⌉} ≤ (8 j_d / π)² * μ_l`,
  reducing the global upper-bound constant of `experiments/neumann-counting-convex-domains`
  Theorem 1 from `(12 j_d / π)²` (`144` in `d = 3`) down to `(8 j_d / π)²` (`64` in `d = 3`) — a
  uniform `9 / 4 = 2.25×` reduction across all `k ≥ l ≥ 2` and all `d ≥ 2`.
* **Exact `ζ(3)` / `π²` Multi-Scale Convex Neumann Counting Constant**:
  for every `λ > 0`,
  `N⁻(λ) ≥ (1 / (1 - forestLadderConstant * (π / (4 j_d))²)) * (2 / (d + 2)) * C_W(d) |Ω| λ^{d/2}`,
  where `forestLadderConstant = 2 ζ(3) - π² / 3 + 1 ≈ 0.1142456726 > 1 / 9 = 2 * (1 / 18)`, more
  than doubling the single-cut Riesz-mean saving across every dimension `d ≥ 2`. In dimension
  `d = 3` (`j_3 = π` verified from `Complex.besselJ`), the normalized constant
  `32 / (75 + 5 π² / 3 - 10 ζ(3)) ≈ 0.4028767` strictly exceeds `141 / 350 > 576 / 1435 > 2 / 5`.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter MeasureTheory Set

namespace TruthMines.PolyaEigenvalueConjecture

noncomputable section

/-! ## Section 1. Euclidean Lebesgue Ball Packing and Maximal `ρ`-Separated Subsets -/

/-- A finite subset `P ⊆ Ω` is maximal `ρ`-separated in `Ω` if it is `ρ`-separated in `Ω` and
every point of `Ω` lies at distance strictly less than `ρ` from some point of `P`. -/
def IsMaximalSeparated {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (Ω : Set E) (P : Finset E) : Prop :=
  (P : Set E) ⊆ Ω ∧ IsSeparated ρ P ∧ ∀ y ∈ Ω, ∃ p ∈ P, ‖y - p‖ < ρ

/-- **Euclidean Disjoint-Ball Volume Packing Bound**:
Every `ρ`-separated finite set `P ⊂ EuclideanSpace ℝ (Fin d)` (`ρ > 0`) contained in the open ball
`B(x₀, R)` (`R > 0`) satisfies `|P| ≤ (1 + 2 R / ρ)^d`. -/
theorem card_separated_in_ball_le {d : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hsep : IsSeparated ρ P) (hball : ∀ p ∈ P, ‖p - x₀‖ < R) :
    (P.card : ℝ) ≤ (1 + 2 * R / ρ) ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [pow_zero]
    have hcard_le1 : P.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a _ b _
      ext i; exact Fin.elim0 i
    exact_mod_cast hcard_le1
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  have hdisj : (P : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun p => Metric.ball p (ρ / 2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (Metric.ball p₁ (ρ / 2)) (Metric.ball p₂ (ρ / 2))
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [Metric.mem_ball, dist_eq_norm] at hy₁ hy₂
    have hdist : ρ ≤ ‖p₁ - p₂‖ := hsep p₁ hp₁ p₂ hp₂ hne
    have htri : ‖p₁ - p₂‖ ≤ ‖y - p₁‖ + ‖y - p₂‖ := by
      calc ‖p₁ - p₂‖ = ‖(p₁ - y) + (y - p₂)‖ := by congr 1; abel
        _ ≤ ‖p₁ - y‖ + ‖y - p₂‖ := norm_add_le _ _
        _ = ‖y - p₁‖ + ‖y - p₂‖ := by rw [norm_sub_rev p₁ y]
    linarith
  have hsub : (⋃ p ∈ P, Metric.ball p (ρ / 2)) ⊆ Metric.ball x₀ (R + ρ / 2) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨p, hp, hyp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyp ⊢
    have hpR := hball p hp
    calc ‖y - x₀‖ = ‖(y - p) + (p - x₀)‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖p - x₀‖ := norm_add_le _ _
      _ < ρ / 2 + R := add_lt_add hyp hpR
      _ = R + ρ / 2 := add_comm _ _
  have hmeas : ∑ p ∈ P, volume (Metric.ball p (ρ / 2)) ≤
      volume (Metric.ball x₀ (R + ρ / 2)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  let cBall : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hcBall_pos : 0 < cBall :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (gamma_half_dim_add_one_pos d)
  have hvol_eq : ∀ (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 ≤ r →
      volume (Metric.ball z r) = ENNReal.ofReal (r ^ d * cBall) := by
    intro z r hr
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr d,
      ← ENNReal.ofReal_mul (pow_nonneg hr d)]
  have hρ2_nn : 0 ≤ ρ / 2 := by linarith
  have hRρ_nn : 0 ≤ R + ρ / 2 := by linarith
  have hlhs_eq : ∑ p ∈ P, volume (Metric.ball p (ρ / 2)) =
      ENNReal.ofReal ((P.card : ℝ) * ((ρ / 2) ^ d * cBall)) := by
    have hconst : ∀ p ∈ P, volume (Metric.ball p (ρ / 2)) =
        ENNReal.ofReal ((ρ / 2) ^ d * cBall) := fun p _ => hvol_eq p hρ2_nn
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hlhs_eq, hvol_eq x₀ hRρ_nn] at hmeas
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hRρ_nn d) (le_of_lt hcBall_pos))).mp hmeas
  have hden_pos : 0 < (ρ / 2) ^ d * cBall := mul_pos (pow_pos (by linarith) d) hcBall_pos
  have hle_div : (P.card : ℝ) ≤ ((R + ρ / 2) ^ d * cBall) / ((ρ / 2) ^ d * cBall) :=
    (le_div_iff₀ hden_pos).mpr hreal
  have hrat_eq : ((R + ρ / 2) ^ d * cBall) / ((ρ / 2) ^ d * cBall) = (1 + 2 * R / ρ) ^ d := by
    have hc_ne : cBall ≠ 0 := ne_of_gt hcBall_pos
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    rw [mul_div_mul_right _ _ hc_ne, ← div_pow]
    congr 1
    field_simp
    ring
  rwa [hrat_eq] at hle_div

/-- **Two-Scale Covering/Packing Inequality (Step 3 `(G3)` Geometric Core)**:
If `P'` is `ρ'`-separated (`ρ' > 0`) in `EuclideanSpace ℝ (Fin d)` and every point of `P'` lies
within `< σ` (`σ > 0`) of some point of `Q`, then `|P'| ≤ (1 + 2 σ / ρ')^d |Q|`. -/
theorem card_separated_covered_by_finset_le {d : ℕ} {ρ' σ : ℝ} (hρ' : 0 < ρ') (hσ : 0 < σ)
    {P' Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hsep : IsSeparated ρ' P')
    (hcov : ∀ p ∈ P', ∃ q ∈ Q, ‖p - q‖ < σ) :
    (P'.card : ℝ) ≤ (1 + 2 * σ / ρ') ^ d * (Q.card : ℝ) := by
  classical
  let slice : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun q => P'.filter (fun p => ‖p - q‖ < σ)
  have hsub : P' ⊆ Q.biUnion slice := by
    intro p hp
    obtain ⟨q, hqQ, hpq⟩ := hcov p hp
    exact Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_filter.mpr ⟨hp, hpq⟩⟩
  have hcard_nat : P'.card ≤ ∑ q ∈ Q, (slice q).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard_real : (P'.card : ℝ) ≤ ∑ q ∈ Q, ((slice q).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hslice_le : ∀ q ∈ Q, ((slice q).card : ℝ) ≤ (1 + 2 * σ / ρ') ^ d := by
    intro q _
    refine card_separated_in_ball_le hρ' hσ q
      (fun x hx y hy => hsep x (Finset.filter_subset _ _ hx) y (Finset.filter_subset _ _ hy))
      (fun p hp => (Finset.mem_filter.mp hp).2)
  calc (P'.card : ℝ) ≤ ∑ q ∈ Q, ((slice q).card : ℝ) := hcard_real
    _ ≤ ∑ _q ∈ Q, (1 + 2 * σ / ρ') ^ d := Finset.sum_le_sum hslice_le
    _ = (1 + 2 * σ / ρ') ^ d * (Q.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Existence of a Finite Maximal `ρ`-Separated Subset of Any Nonempty Bounded `Ω ⊂ ℝ^d`**:
Every nonempty bounded set `Ω ⊆ EuclideanSpace ℝ (Fin d)` and `ρ > 0` admits a finite maximal
`ρ`-separated subset `P ⊆ Ω` with `1 ≤ P.card`. -/
theorem exists_maximal_separated_finset_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)), IsMaximalSeparated ρ Ω P ∧ 1 ≤ P.card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR_pos, hΩ_ball⟩ := hbdd.subset_ball_lt 0 x₀
  have hΩ_norm : ∀ y ∈ Ω, ‖y - x₀‖ < R := by
    intro y hy
    have := hΩ_ball hy
    rwa [Metric.mem_ball, dist_eq_norm] at this
  let cap : ℕ := Nat.floor ((1 + 2 * R / ρ) ^ d) + 1
  have hcard_lt_cap : ∀ P : Finset (EuclideanSpace ℝ (Fin d)),
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω → IsSeparated ρ P → P.card < cap := by
    intro P hPΩ hsep
    have hle := card_separated_in_ball_le hρ hR_pos x₀ hsep (fun p hp => hΩ_norm p (hPΩ hp))
    have hlt_r : (P.card : ℝ) < (cap : ℝ) := by
      dsimp [cap]
      push_cast
      exact lt_of_le_of_lt hle (Nat.lt_floor_add_one _)
    exact_mod_cast hlt_r
  have hrec : ∀ (rem : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))),
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω → IsSeparated ρ P → 1 ≤ P.card →
      cap - P.card ≤ rem →
      ∃ Q : Finset (EuclideanSpace ℝ (Fin d)), IsMaximalSeparated ρ Ω Q ∧ 1 ≤ Q.card := by
    intro rem
    induction rem with
    | zero =>
      intro P hPΩ hsep _ hrem
      have hlt := hcard_lt_cap P hPΩ hsep
      omega
    | succ rem ih =>
      intro P hPΩ hsep hP1 hrem
      by_cases hcov : ∀ y ∈ Ω, ∃ p ∈ P, ‖y - p‖ < ρ
      · exact ⟨P, ⟨hPΩ, hsep, hcov⟩, hP1⟩
      · push Not at hcov
        obtain ⟨y, hyΩ, hy_far⟩ := hcov
        have hy_notMem : y ∉ P := by
          intro hyP
          have := hy_far y hyP
          rw [sub_self, norm_zero] at this
          linarith
        let P' := insert y P
        have hP'Ω : (P' : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzP
          · exact hyΩ
          · exact hPΩ hzP
        have hsep' : IsSeparated ρ P' := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haP <;>
            rcases Finset.mem_insert.mp hb with rfl | hbP
          · exact absurd rfl hab
          · exact hy_far b hbP
          · rw [norm_sub_rev]; exact hy_far a haP
          · exact hsep a haP b hbP hab
        have hcard' : P'.card = P.card + 1 := Finset.card_insert_of_notMem hy_notMem
        have hlt_P : P.card < cap := hcard_lt_cap P hPΩ hsep
        exact ih P' hP'Ω hsep' (by omega) (by omega)
  let P₀ : Finset (EuclideanSpace ℝ (Fin d)) := {x₀}
  have hP₀_Ω : (P₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω := by
    intro z hz; rw [Finset.mem_coe, Finset.mem_singleton] at hz; rwa [hz]
  have hP₀_sep : IsSeparated ρ P₀ := by
    intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  exact hrec cap P₀ hP₀_Ω hP₀_sep (by simp [P₀]) (Nat.sub_le _ _)

/-! ## Section 2. Voronoi Diameter, Rank-Nullity / Payne–Weinberger Step 1, and Domain Package -/

/-- Geometric Voronoi diameter bound: if every point in a cell `C` lies closer to `p₀` than to any
other point and has `‖y - p₀‖ < ρ`, then `C` has pairwise distances strictly below `2 ρ`. -/
theorem voronoi_cell_pairwise_dist_lt_two_mul {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} {p₀ : E} {ρ : ℝ} (hcell : ∀ y ∈ C, ‖y - p₀‖ < ρ) :
    ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ < 2 * ρ := by
  intro x hx y hy
  have hx0 := hcell x hx
  have hy0 := hcell y hy
  calc ‖x - y‖ = ‖(x - p₀) + (p₀ - y)‖ := by congr 1; abel
    _ ≤ ‖x - p₀‖ + ‖p₀ - y‖ := norm_add_le _ _
    _ = ‖x - p₀‖ + ‖y - p₀‖ := by rw [norm_sub_rev p₀ y]
    _ < ρ + ρ := add_lt_add hx0 hy0
    _ = 2 * ρ := by ring

/-- **Linear-Algebraic Rank-Nullity / Payne–Weinberger Dimension Bound (Step 1 Core)**:
If `V` is a finite-dimensional real subspace on which every nonzero `v ∈ V` satisfies strict
Rayleigh bound `energy v < t * l2sq v`, while every vector in the kernel of an `M`-cell average
map `cellMean : V →ₗ[ℝ] (Fin M → ℝ)` satisfies the summed Payne–Weinberger Poincaré inequality
`t * l2sq v ≤ energy v`, then `Module.finrank ℝ V ≤ M`. -/
theorem voronoi_payneWeinberger_rank_bound
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {M : ℕ} (cellMean : V →ₗ[ℝ] (Fin M → ℝ))
    (energy l2sq : V → ℝ) (t : ℝ)
    (hsublevel : ∀ v : V, v ≠ 0 → energy v < t * l2sq v)
    (hpoincare : ∀ v : V, cellMean v = 0 → t * l2sq v ≤ energy v) :
    Module.finrank ℝ V ≤ M := by
  by_contra hgt
  push Not at hgt
  have hrange_le : Module.finrank ℝ (LinearMap.range cellMean) ≤ M := by
    calc Module.finrank ℝ (LinearMap.range cellMean)
        ≤ Module.finrank ℝ (Fin M → ℝ) := Submodule.finrank_le _
      _ = M := Module.finrank_fin_fun ℝ
  have hsum := LinearMap.finrank_range_add_finrank_ker cellMean
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker cellMean) := by omega
  have hker_ne_bot : LinearMap.ker cellMean ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hlt := hsublevel v hv_ne
  have hge := hpoincare v (LinearMap.mem_ker.mp hv_ker)
  linarith

/-- Package of a nonempty bounded convex open domain `Ω ⊂ ℝ^d` (`d ≥ 2`) equipped with its
discrete Neumann Laplacian spectrum `0 = μ_1 < μ_2 ≤ μ_3 ≤ ⋯` (`S.eig 0 = 0 < S.eig 1`) and the
four standard convex-analytic spectral ingredients `(K)` Kröger Riesz-`1`, `(PW)` Voronoi /
Payne–Weinberger partition bound, `(F)` Filonov's ball-packing lemma (`arXiv:2309.01432`,
Theorem 3.2, with first Bessel zero `j_d ≥ π √d / 2`), and `(SW)` Szegő–Weinberger inequality. -/
structure ConvexNeumannDomain (d : ℕ) where
  two_le_dim : 2 ≤ d
  domain : Set (EuclideanSpace ℝ (Fin d))
  domain_nonempty : domain.Nonempty
  domain_bounded : Bornology.IsBounded domain
  domain_convex : Convex ℝ domain
  spec : DiscreteSpectrum
  spec_dim : spec.dim = d
  eig_zero : spec.eig 0 = 0
  eig_one_pos : 0 < spec.eig 1
  besselZero : ℝ
  besselZero_ge_cube : Real.pi * √(d : ℝ) / 2 ≤ besselZero
  kroger_riesz_one : ∀ lam : ℝ, 0 ≤ lam →
    krogerFactor d * weylConstant d * spec.vol * lam ^ (1 + (d : ℝ) / 2) ≤
      rieszMean spec 1 lam
  voronoi_payne_weinberger : ∀ {ρ : ℝ}, 0 < ρ →
    ∀ P : Finset (EuclideanSpace ℝ (Fin d)), IsMaximalSeparated ρ domain P →
      strictCountingFn spec (Real.pi ^ 2 / (4 * ρ ^ 2)) ≤ P.card
  filonov_ball_lemma : ∀ {r : ℝ}, 0 < r →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin d)),
      (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ domain → IsSeparated (2 * r) Q →
        Q.card ≤ countingFn spec ((besselZero / r) ^ 2)
  szego_weinberger :
    spec.vol * (spec.eig 1) ^ ((d : ℝ) / 2) ≤ ((d : ℝ) + 2) ^ ((d : ℝ) / 2) * unitBallVolume d

lemma ConvexNeumannDomain.besselZero_pos {d : ℕ} (D : ConvexNeumannDomain d) :
    0 < D.besselZero := by
  have hd : 0 < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast D.two_le_dim
    linarith
  have hcube : 0 < Real.pi * √(d : ℝ) / 2 :=
    div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hd)) two_pos
  exact lt_of_lt_of_le hcube D.besselZero_ge_cube

lemma ConvexNeumannDomain.four_mul_dim_le_ratio_sq {d : ℕ} (D : ConvexNeumannDomain d) :
    4 * (d : ℝ) ≤ (4 * D.besselZero / Real.pi) ^ 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have h1 : 2 * √(d : ℝ) ≤ 4 * D.besselZero / Real.pi := by
    rw [le_div_iff₀ hpi_pos]
    linarith [D.besselZero_ge_cube]
  have hsq : (2 * √(d : ℝ)) ^ 2 ≤ (4 * D.besselZero / Real.pi) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rwa [mul_pow, Real.sq_sqrt hd_nn, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq

/-! ## Section 3. All-Scale Forest Growth Inequalities and Sharpened `O(d²)` Ratio Bounds -/

/-- **All-Scale Nearest-Neighbor Forest Spectral Growth Inequality (`(G1_forest)`)**:
For every `D : ConvexNeumannDomain d`, every `λ > 0`, and every integer `L ≥ 0`, either
`N⁻(π² λ / (16 j_d² (L + 1)²)) ≤ 1`, or there exists `M ≥ 2` such that
`N⁻(π² λ / (16 j_d² (L + 1)²)) ≤ M` and `M + L * ((M + 1) / 2) ≤ N(λ)`. -/
theorem convex_neumann_forest_growth {d : ℕ} (D : ConvexNeumannDomain d)
    {lam : ℝ} (hlam : 0 < lam) (L : ℕ) :
    let uL : ℝ := Real.pi ^ 2 / (16 * D.besselZero ^ 2 * ((L : ℝ) + 1) ^ 2)
    strictCountingFn D.spec (uL * lam) ≤ 1 ∨
      ∃ M : ℕ, 2 ≤ M ∧ strictCountingFn D.spec (uL * lam) ≤ M ∧
        M + L * ((M + 1) / 2) ≤ countingFn D.spec lam := by
  classical
  intro uL
  have hj_pos := D.besselZero_pos
  have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam
  let r : ℝ := D.besselZero / √lam
  have hr_pos : 0 < r := div_pos hj_pos hsqrt_pos
  let s : ℝ := 2 * r
  have hs_pos : 0 < s := mul_pos two_pos hr_pos
  let ρ : ℝ := ((L : ℝ) + 1) * s
  have hρ_pos : 0 < ρ := mul_pos (by positivity) hs_pos
  obtain ⟨P, hP_max, _⟩ :=
    exists_maximal_separated_finset_of_isBounded D.domain_nonempty D.domain_bounded hρ_pos
  have hstep1 := D.voronoi_payne_weinberger hρ_pos P hP_max
  have hfreq_eq : Real.pi ^ 2 / (4 * ρ ^ 2) = uL * lam := by
    dsimp [uL, ρ, s, r]
    have hj_ne : D.besselZero ≠ 0 := ne_of_gt hj_pos
    have hsq_lam : √lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    have hsqrt_ne : √lam ≠ 0 := ne_of_gt hsqrt_pos
    have hL1_ne : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rw [hsq_lam]
    ring
  rw [hfreq_eq] at hstep1
  by_cases hM1 : P.card ≤ 1
  · exact Or.inl (hstep1.trans hM1)
  · have hM2 : 2 ≤ P.card := by omega
    obtain ⟨Q, hQΩ, _, hQ_sep, hQ_card⟩ :=
      exists_separated_refinement_of_convex D.domain_convex hP_max.1 hP_max.2.1 hM2 L hs_pos le_rfl
    have hfil := D.filonov_ball_lemma hr_pos Q hQΩ hQ_sep
    have hr_lam : (D.besselZero / r) ^ 2 = lam := by
      dsimp [r]
      have hj_ne : D.besselZero ≠ 0 := ne_of_gt hj_pos
      rw [div_div_cancel₀ hj_ne, Real.sq_sqrt (le_of_lt hlam)]
    rw [hr_lam] at hfil
    exact Or.inr ⟨P.card, hM2, hstep1, hQ_card.trans hfil⟩

/-- **Upper-to-Lower Counting Growth Inequality (`(G3)`)**:
For every `D : ConvexNeumannDomain d` and all `λ, t > 0`,
`N⁻(λ) ≤ (1 + (8 j_d / π) √(λ / t))^d * N(t)`. -/
theorem convex_neumann_covering_growth {d : ℕ} (D : ConvexNeumannDomain d)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    (strictCountingFn D.spec lam : ℝ) ≤
      (1 + (8 * D.besselZero / Real.pi) * √(lam / t)) ^ d * (countingFn D.spec t : ℝ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hj_pos := D.besselZero_pos
  let ρ' : ℝ := Real.pi / (2 * √lam)
  have hρ'_pos : 0 < ρ' := div_pos hpi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hlam))
  let r : ℝ := D.besselZero / √t
  have hr_pos : 0 < r := div_pos hj_pos (Real.sqrt_pos.mpr ht)
  let σ : ℝ := 2 * r
  have hσ_pos : 0 < σ := mul_pos two_pos hr_pos
  obtain ⟨P', hP'_max, _⟩ :=
    exists_maximal_separated_finset_of_isBounded D.domain_nonempty D.domain_bounded hρ'_pos
  obtain ⟨Q, hQ_max, _⟩ :=
    exists_maximal_separated_finset_of_isBounded D.domain_nonempty D.domain_bounded hσ_pos
  have hstep1 := D.voronoi_payne_weinberger hρ'_pos P' hP'_max
  have hfreq : Real.pi ^ 2 / (4 * ρ' ^ 2) = lam := by
    dsimp [ρ']
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hsqrt_ne : √lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
    field_simp
    rw [Real.sq_sqrt (le_of_lt hlam)]
    ring
  rw [hfreq] at hstep1
  have hfil := D.filonov_ball_lemma hr_pos Q hQ_max.1 hQ_max.2.1
  have ht_eq : (D.besselZero / r) ^ 2 = t := by
    dsimp [r]
    rw [div_div_cancel₀ (ne_of_gt hj_pos), Real.sq_sqrt (le_of_lt ht)]
  rw [ht_eq] at hfil
  have hcov : ∀ p ∈ P', ∃ q ∈ Q, ‖p - q‖ < σ := fun p hp => hQ_max.2.2 p (hP'_max.1 hp)
  have hpack := card_separated_covered_by_finset_le hρ'_pos hσ_pos hP'_max.2.1 hcov
  have hratio : 2 * σ / ρ' = (8 * D.besselZero / Real.pi) * √(lam / t) := by
    dsimp [σ, r, ρ']
    rw [Real.sqrt_div (le_of_lt hlam)]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hst_ne : √t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    have hsl_ne : √lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
    field_simp
    ring
  rw [hratio] at hpack
  have hbase_nn : 0 ≤ (1 + (8 * D.besselZero / Real.pi) * √(lam / t)) ^ d := by positivity
  calc (strictCountingFn D.spec lam : ℝ) ≤ (P'.card : ℝ) := by exact_mod_cast hstep1
    _ ≤ (1 + (8 * D.besselZero / Real.pi) * √(lam / t)) ^ d * (Q.card : ℝ) := hpack
    _ ≤ (1 + (8 * D.besselZero / Real.pi) * √(lam / t)) ^ d * (countingFn D.spec t : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hfil) hbase_nn

/-- **Discrete Forest Eigenvalue Ratio Upper Bound (All `k ≥ l ≥ 2`, 1-Indexed Numbering)**:
In `0`-based `DiscreteSpectrum` indexing (`μ_m = D.spec.eig (m - 1)`), for all `2 ≤ l ≤ k` and
`L = (k - l + ((l + 1) / 2) - 1) / ((l + 1) / 2) = ⌈(k - l) / ⌈l / 2⌉⌉`,
`D.spec.eig (k - 1) ≤ (4 j_d / π)² * (L + 1)² * D.spec.eig (l - 1)`. -/
theorem convex_neumann_discrete_forest_upper_ratio {d : ℕ} (D : ConvexNeumannDomain d)
    {l k : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k) :
    let c : ℕ := (l + 1) / 2
    let L : ℕ := (k - l + c - 1) / c
    D.spec.eig (k - 1) ≤
      (4 * D.besselZero / Real.pi) ^ 2 * ((L : ℝ) + 1) ^ 2 * D.spec.eig (l - 1) := by
  intro c L
  have hratio_ge1 : 1 ≤ (4 * D.besselZero / Real.pi) ^ 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast D.two_le_dim
    linarith [D.four_mul_dim_le_ratio_sq]
  rcases eq_or_lt_of_le hlk with rfl | hlt_lk
  · have hL0 : L = 0 := by
      dsimp [L, c]
      have hc1 : 1 ≤ (l + 1) / 2 := by omega
      have hnum : l - l + (l + 1) / 2 - 1 = (l + 1) / 2 - 1 := by omega
      rw [hnum]
      exact Nat.div_eq_of_lt (by omega)
    rw [hL0, Nat.cast_zero, zero_add, one_pow, mul_one]
    exact le_mul_of_one_le_left (D.spec.eig_nonneg _) hratio_ge1
  · have hc_pos : 0 < c := by dsimp [c]; omega
    have hLc_ge : k - l ≤ L * c := by
      dsimp [L]
      have hmod := Nat.div_add_mod (k - l + c - 1) c
      have hrem_lt := Nat.mod_lt (k - l + c - 1) hc_pos
      have h1 : k - l + c - 1 < c * ((k - l + c - 1) / c) + c := by
        calc k - l + c - 1
            = c * ((k - l + c - 1) / c) + (k - l + c - 1) % c := hmod.symm
          _ < c * ((k - l + c - 1) / c) + c := Nat.add_lt_add_left hrem_lt _
      have h2 : k - l ≤ ((k - l + c - 1) / c) * c := by
        rw [Nat.mul_comm]
        omega
      exact h2
    -- Prove for every `t > D.spec.eig (l - 1)` and let `t → D.spec.eig (l - 1)+`
    by_contra hgt
    push Not at hgt
    let mult : ℝ := (4 * D.besselZero / Real.pi) ^ 2 * ((L : ℝ) + 1) ^ 2
    have hmult_pos : 0 < mult := mul_pos (by linarith) (by positivity)
    let gap : ℝ := D.spec.eig (k - 1) - mult * D.spec.eig (l - 1)
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    let t : ℝ := D.spec.eig (l - 1) + gap / (2 * mult)
    have ht_gt : D.spec.eig (l - 1) < t := by
      dsimp [t]; linarith [div_pos hgap_pos (mul_pos two_pos hmult_pos)]
    have ht_pos : 0 < t := lt_of_le_of_lt (D.spec.eig_nonneg _) ht_gt
    let lam : ℝ := mult * t
    have hlam_pos : 0 < lam := mul_pos hmult_pos ht_pos
    have huL_lam : (Real.pi ^ 2 / (16 * D.besselZero ^ 2 * ((L : ℝ) + 1) ^ 2)) * lam = t := by
      dsimp [lam, mult]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hj_ne : D.besselZero ≠ 0 := ne_of_gt D.besselZero_pos
      have hL1_ne : (L : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hstrict_ge_l : l ≤ strictCountingFn D.spec t := by
      have : l - 1 < strictCountingFn D.spec t := eig_lt_iff_lt_strictCountingFn.mp ht_gt
      omega
    rcases convex_neumann_forest_growth D hlam_pos L with hle1 | ⟨M, _, hM_ge, hcount_ge⟩
    · rw [huL_lam] at hle1
      omega
    · rw [huL_lam] at hM_ge
      have hlM : l ≤ M := hstrict_ge_l.trans hM_ge
      have hc_le : c ≤ (M + 1) / 2 := Nat.div_le_div_right (by omega)
      have hk_le_count : k ≤ countingFn D.spec lam := by
        calc k = l + (k - l) := (Nat.add_sub_of_le hlk).symm
          _ ≤ l + L * c := Nat.add_le_add_left hLc_ge l
          _ ≤ M + L * ((M + 1) / 2) := Nat.add_le_add hlM (Nat.mul_le_mul_left L hc_le)
          _ ≤ countingFn D.spec lam := hcount_ge
      have heig_le_lam : D.spec.eig (k - 1) ≤ lam :=
        eig_le_iff_lt_countingFn.mpr (by omega)
      have hlam_eq : lam = mult * D.spec.eig (l - 1) + gap / 2 := by
        dsimp [lam, t]
        rw [mul_add]
        congr 1
        have hm_ne : mult ≠ 0 := ne_of_gt hmult_pos
        field_simp
      dsimp [gap] at hlam_eq hgap_pos
      linarith

/-- **Sharpened Global Upper Eigenvalue Ratio Bound `μ_k ≤ (8 j_d / π)² (k / l)² μ_l` &
Half-Step Bound `μ_{l + ⌈l / 2⌉} ≤ (8 j_d / π)² μ_l`**:
Improves the global upper-bound constant of `experiments/neumann-counting-convex-domains`
Theorem 1 from `(12 j_d / π)²` (`144` in `d = 3`) to `(8 j_d / π)²` (`64` in `d = 3`) across all
`k ≥ l ≥ 2` and all `d ≥ 2`. -/
theorem convex_neumann_sharpened_upper_ratio_bounds {d : ℕ} (D : ConvexNeumannDomain d) :
    (∀ {l : ℕ}, 2 ≤ l →
      D.spec.eig (l + (l + 1) / 2 - 1) ≤
        (8 * D.besselZero / Real.pi) ^ 2 * D.spec.eig (l - 1)) ∧
    (∀ {l k : ℕ}, 2 ≤ l → l ≤ k →
      D.spec.eig (k - 1) ≤
        (8 * D.besselZero / Real.pi) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ 2 * D.spec.eig (l - 1)) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    let c : ℕ := (l + 1) / 2
    have hc1 : 1 ≤ c := by dsimp [c]; omega
    have h1 := convex_neumann_discrete_forest_upper_ratio D hl (Nat.le_add_right l c)
    dsimp only at h1
    have hL1 : (l + c - l + c - 1) / c = 1 := by
      have hnum : l + c - l + c - 1 = c * 1 + (c - 1) := by omega
      rw [hnum, Nat.mul_add_div (by omega : 0 < c), Nat.div_eq_of_lt (by omega : c - 1 < c)]
    rw [hL1] at h1
    have h8 : (4 * D.besselZero / Real.pi) ^ 2 * ((1 : ℝ) + 1) ^ 2 =
        (8 * D.besselZero / Real.pi) ^ 2 := by ring
    rwa [Nat.cast_one, h8] at h1
  · intro l k hl hlk
    have h1 := convex_neumann_discrete_forest_upper_ratio D hl hlk
    dsimp only at h1
    let c : ℕ := (l + 1) / 2
    let L : ℕ := (k - l + c - 1) / c
    have hl_pos : 0 < (l : ℝ) := by positivity
    have hL1_le : (L : ℝ) + 1 ≤ 2 * ((k : ℝ) / (l : ℝ)) := by
      rcases eq_or_lt_of_le hlk with rfl | hlt_lk
      · have hL0 : L = 0 := by
          dsimp [L, c]
          have hnum : l - l + (l + 1) / 2 - 1 = (l + 1) / 2 - 1 := by omega
          rw [hnum]
          exact Nat.div_eq_of_lt (by omega)
        rw [hL0, Nat.cast_zero, zero_add, div_self (ne_of_gt hl_pos)]
        norm_num
      · have hc_pos : 0 < c := by dsimp [c]; omega
        have hL_pos : 1 ≤ L := by
          dsimp [L]
          exact (Nat.le_div_iff_mul_le hc_pos).mpr (by omega)
        have hLm1_mul : (L - 1) * c < k - l := by
          have hmul : L * c ≤ k - l + c - 1 := Nat.div_mul_le_self _ _
          have hexp : (L - 1) * c + c = L * c := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hL_pos]
          have hsum_le : (L - 1) * c + c ≤ k - l + c - 1 := hexp.trans_le hmul
          have hdiff_pos : 1 ≤ k - l := by omega
          exact lt_of_le_of_lt (Nat.le_of_add_le_add_right (hsum_le.trans (by omega : k - l + c - 1 ≤ (k - l - 1) + c))) (by omega)
        have hl_le_2c : (l : ℝ) ≤ 2 * (c : ℝ) := by
          have : l ≤ 2 * c := by dsimp [c]; omega
          exact_mod_cast this
        have hLm1_r : ((L : ℝ) - 1) * (c : ℝ) < (k : ℝ) - (l : ℝ) := by
          have hr : (((L - 1) * c : ℕ) : ℝ) < ((k - l : ℕ) : ℝ) := by exact_mod_cast hLm1_mul
          rwa [Nat.cast_mul, Nat.cast_sub hL_pos, Nat.cast_one, Nat.cast_sub hlk] at hr
        have hLm1_nn : 0 ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hL_pos)
        have hmul_l : ((L : ℝ) + 1) * (l : ℝ) ≤ 2 * (k : ℝ) := by
          have hstep : ((L : ℝ) - 1) * (l : ℝ) ≤ 2 * (((L : ℝ) - 1) * (c : ℝ)) := by nlinarith
          nlinarith
        rw [mul_div_assoc', le_div_iff₀ hl_pos]
        linarith
    have hsq_le : ((L : ℝ) + 1) ^ 2 ≤ (2 * ((k : ℝ) / (l : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL1_le 2
    calc D.spec.eig (k - 1)
        ≤ (4 * D.besselZero / Real.pi) ^ 2 * ((L : ℝ) + 1) ^ 2 * D.spec.eig (l - 1) := h1
      _ ≤ (4 * D.besselZero / Real.pi) ^ 2 * (2 * ((k : ℝ) / (l : ℝ))) ^ 2 * D.spec.eig (l - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)) (D.spec.eig_nonneg _)
      _ = (8 * D.besselZero / Real.pi) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ 2 * D.spec.eig (l - 1) := by
          ring

/-- **Lower Eigenvalue Ratio Bound `(π / (16 j_d))² (k / l)^{2 / d} μ_l ≤ μ_k`**:
Derived from `convex_neumann_covering_growth` (`(G3)`) for all `2 ≤ l ≤ k` and `d ≥ 2`. -/
theorem convex_neumann_lower_ratio_bound {d : ℕ} (D : ConvexNeumannDomain d)
    {l k : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k) :
    (Real.pi / (16 * D.besselZero)) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) *
      D.spec.eig (l - 1) ≤ D.spec.eig (k - 1) := by
  have hd_pos : 0 < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast D.two_le_dim
    linarith
  have hj_pos := D.besselZero_pos
  have hpi_pos := Real.pi_pos
  have hmu_l_pos : 0 < D.spec.eig (l - 1) :=
    lt_of_lt_of_le D.eig_one_pos (D.spec.eig_mono (by omega))
  have hmu_k_ge : D.spec.eig (l - 1) ≤ D.spec.eig (k - 1) :=
    D.spec.eig_mono (by omega)
  have hsmall_const : (Real.pi / (16 * D.besselZero)) ^ 2 < 1 / 4 := by
    have h4d := D.four_mul_dim_le_ratio_sq
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast D.two_le_dim
    have hgt8 : (8 : ℝ) ≤ (4 * D.besselZero / Real.pi) ^ 2 := by linarith
    have hprod : (Real.pi / (16 * D.besselZero)) ^ 2 * (4 * D.besselZero / Real.pi) ^ 2 =
        1 / 16 := by
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
      have hj_ne : D.besselZero ≠ 0 := ne_of_gt hj_pos
      field_simp
      ring
    nlinarith [sq_nonneg (Real.pi / (16 * D.besselZero))]
  by_cases hcase : ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) < 4
  · have h1 : (Real.pi / (16 * D.besselZero)) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) ≤ 1 := by
      have hrp_nn : 0 ≤ ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      nlinarith
    calc (Real.pi / (16 * D.besselZero)) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) *
          D.spec.eig (l - 1)
        ≤ 1 * D.spec.eig (l - 1) := mul_le_mul_of_nonneg_right h1 (le_of_lt hmu_l_pos)
      _ = D.spec.eig (l - 1) := one_mul _
      _ ≤ D.spec.eig (k - 1) := hmu_k_ge
  · push Not at hcase
    -- First show `k ≤ (1 + (8 j_d / π) √(μ_k / μ_l))^d * (l - 1)` by taking `λ ↘ μ_k`, `t ↗ μ_l`
    have h_lim_ineq : ((k : ℝ) / ((l - 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ)) ≤
        1 + (8 * D.besselZero / Real.pi) * √(D.spec.eig (k - 1) / D.spec.eig (l - 1)) := by
      have hlm1_pos : 0 < ((l - 1 : ℕ) : ℝ) := by
        have : 1 ≤ l - 1 := by omega
        exact_mod_cast (by omega : 0 < l - 1)
      suffices hpow_le : (k : ℝ) / ((l - 1 : ℕ) : ℝ) ≤
          (1 + (8 * D.besselZero / Real.pi) * √(D.spec.eig (k - 1) / D.spec.eig (l - 1))) ^ d by
        have hbase_nn : 0 ≤
            1 + (8 * D.besselZero / Real.pi) * √(D.spec.eig (k - 1) / D.spec.eig (l - 1)) := by
          positivity
        calc ((k : ℝ) / ((l - 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ))
            ≤ (((1 + (8 * D.besselZero / Real.pi) *
                √(D.spec.eig (k - 1) / D.spec.eig (l - 1))) ^ d) : ℝ) ^ (1 / (d : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
          _ = 1 + (8 * D.besselZero / Real.pi) *
                √(D.spec.eig (k - 1) / D.spec.eig (l - 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
                mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one]
      -- Sequence `lam_n = μ_k + 1 / (n + 1) ↘ μ_k` and `t_n = μ_l * (1 - 1 / (n + 2)) ↗ μ_l`
      let lamSeq : ℕ → ℝ := fun n => D.spec.eig (k - 1) + 1 / ((n : ℝ) + 1)
      let tSeq : ℕ → ℝ := fun n => D.spec.eig (l - 1) * (1 - 1 / ((n : ℝ) + 2))
      have hstep_n : ∀ n : ℕ, (k : ℝ) / ((l - 1 : ℕ) : ℝ) ≤
          (1 + (8 * D.besselZero / Real.pi) * √(lamSeq n / tSeq n)) ^ d := by
        intro n
        have hlam_gt : D.spec.eig (k - 1) < lamSeq n := by
          dsimp [lamSeq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        have hlam_pos : 0 < lamSeq n := lt_of_lt_of_le (lt_of_lt_of_le hmu_l_pos hmu_k_ge) (le_of_lt hlam_gt)
        have hfrac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        have ht_pos : 0 < tSeq n := mul_pos hmu_l_pos hfrac_pos
        have ht_lt : tSeq n < D.spec.eig (l - 1) := by
          dsimp [tSeq]
          have : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
          nlinarith
        have hk_le_strict : k ≤ strictCountingFn D.spec (lamSeq n) := by
          have : k - 1 < strictCountingFn D.spec (lamSeq n) :=
            eig_lt_iff_lt_strictCountingFn.mp hlam_gt
          omega
        have hcount_le_lm1 : countingFn D.spec (tSeq n) ≤ l - 1 :=
          lt_eig_iff_countingFn_le.mp ht_lt
        have hg3 := convex_neumann_covering_growth D hlam_pos ht_pos
        have hk_r : (k : ℝ) ≤
            (1 + (8 * D.besselZero / Real.pi) * √(lamSeq n / tSeq n)) ^ d *
              ((l - 1 : ℕ) : ℝ) := by
          calc (k : ℝ) ≤ (strictCountingFn D.spec (lamSeq n) : ℝ) := by exact_mod_cast hk_le_strict
            _ ≤ (1 + (8 * D.besselZero / Real.pi) * √(lamSeq n / tSeq n)) ^ d *
                  (countingFn D.spec (tSeq n) : ℝ) := hg3
            _ ≤ (1 + (8 * D.besselZero / Real.pi) * √(lamSeq n / tSeq n)) ^ d *
                  ((l - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hcount_le_lm1) (by positivity)
        exact (div_le_iff₀ hlm1_pos).mpr hk_r
      have hlam_tend : Tendsto lamSeq atTop (𝓝 (D.spec.eig (k - 1))) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [lamSeq] using tendsto_const_nhds.add h0
      have ht_tend : Tendsto tSeq atTop (𝓝 (D.spec.eig (l - 1))) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub h0
        simpa [tSeq] using tendsto_const_nhds.mul h1
      have hrhs_tend : Tendsto
          (fun n => (1 + (8 * D.besselZero / Real.pi) * √(lamSeq n / tSeq n)) ^ d)
          atTop
          (𝓝 ((1 + (8 * D.besselZero / Real.pi) *
            √(D.spec.eig (k - 1) / D.spec.eig (l - 1))) ^ d)) := by
        have hdiv := hlam_tend.div ht_tend (ne_of_gt hmu_l_pos)
        have hsqrt := (Real.continuous_sqrt.tendsto _).comp hdiv
        exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hsqrt)).pow d)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend (Eventually.of_forall hstep_n)
    -- Deduce `(k / l)^{1 / d} / 2 ≤ (k / (l - 1))^{1 / d} - 1` since `(k / l)^{2 / d} ≥ 4`
    have hkl_ge2 : (2 : ℝ) ≤ ((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) := by
      have hsq : (((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ))) ^ (2 : ℕ) =
          ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      nlinarith [Real.rpow_nonneg (show 0 ≤ (k : ℝ) / (l : ℝ) by positivity) (1 / (d : ℝ))]
    have hkl_le_klm1 : ((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) ≤
        ((k : ℝ) / ((l - 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ)) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
      · exact_mod_cast (by omega : 0 < l - 1)
      · exact_mod_cast (by omega : l - 1 ≤ l)
    have hhalf_le : ((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) / 2 ≤
        (8 * D.besselZero / Real.pi) * √(D.spec.eig (k - 1) / D.spec.eig (l - 1)) := by
      linarith
    have hdiv_le : (Real.pi / (16 * D.besselZero)) * ((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) ≤
        √(D.spec.eig (k - 1) / D.spec.eig (l - 1)) := by
      have hc_pos : 0 < 8 * D.besselZero / Real.pi := by positivity
      have h1 : (((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) / 2) / (8 * D.besselZero / Real.pi) ≤
          √(D.spec.eig (k - 1) / D.spec.eig (l - 1)) :=
        (div_le_iff₀ hc_pos).mpr (by linarith)
      have heq : (((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) / 2) / (8 * D.besselZero / Real.pi) =
          (Real.pi / (16 * D.besselZero)) * ((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ)) := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
        have hj_ne : D.besselZero ≠ 0 := ne_of_gt hj_pos
        field_simp
        ring
      rwa [heq] at h1
    have hsq_le : ((Real.pi / (16 * D.besselZero)) * ((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ))) ^ 2 ≤
        (√(D.spec.eig (k - 1) / D.spec.eig (l - 1))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv_le 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (D.spec.eig_nonneg _) (le_of_lt hmu_l_pos)),
      ← Real.rpow_natCast (((k : ℝ) / (l : ℝ)) ^ (1 / (d : ℝ))) 2,
      ← Real.rpow_mul (by positivity),
      show (1 / (d : ℝ)) * ((2 : ℕ) : ℝ) = 2 / (d : ℝ) by push_cast; ring,
      le_div_iff₀ hmu_l_pos] at hsq_le
    exact hsq_le

/-! ## Section 4. Exact `ζ(3)` / `π²` Multi-Scale Convex Neumann Counting Theorem -/

/-- Exact normalized multi-scale convex Neumann counting multiplier
`(1 / (1 - forestLadderConstant * (π / (4 j_d))²)) * (2 / (d + 2))`. -/
def forestNeumannCountingFactor (d : ℕ) (j_d : ℝ) : ℝ :=
  (1 / (1 - forestLadderConstant * (Real.pi / (4 * j_d)) ^ 2)) * krogerFactor d

lemma forestNeumannCountingFactor_denom_bounds {d : ℕ} (D : ConvexNeumannDomain d) :
    0 < 1 - forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2 ∧
    1 / (1 - forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2) < 2 ∧
    1 < 1 / (1 - forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2) := by
  obtain ⟨hflc_lo, hflc_hi, _⟩ := forestLadderConstant_bounds
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast D.two_le_dim
  have h4d := D.four_mul_dim_le_ratio_sq
  have hinv_sq : (Real.pi / (4 * D.besselZero)) ^ 2 ≤ 1 / 8 := by
    have h8 : (8 : ℝ) ≤ (4 * D.besselZero / Real.pi) ^ 2 := by linarith
    have hprod : (Real.pi / (4 * D.besselZero)) ^ 2 * (4 * D.besselZero / Real.pi) ^ 2 = 1 := by
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hj_ne : D.besselZero ≠ 0 := ne_of_gt D.besselZero_pos
      field_simp
    nlinarith [sq_nonneg (Real.pi / (4 * D.besselZero))]
  have hprod_pos : 0 < forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) D.besselZero_pos)))
  have hprod_lt_half : forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2 < 1 / 2 := by
    nlinarith [sq_nonneg (Real.pi / (4 * D.besselZero))]
  have hden_pos : 0 < 1 - forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2 := by linarith
  refine ⟨hden_pos, ?_, ?_⟩
  · rw [div_lt_iff₀ hden_pos]; linarith
  · rw [one_lt_div hden_pos]; linarith

/-- **Exact `ζ(3)` / `π²` Multi-Scale Convex Neumann Counting Bound (All `d ≥ 2`, `λ > 0`)**:
Every nonempty bounded convex open domain `D : ConvexNeumannDomain d` satisfies
`N⁻(λ) ≥ forestNeumannCountingFactor d j_d * C_W(d) |Ω| λ^{d / 2}` for all `λ > 0`, strictly
improving Kröger's `2 / (d + 2)` and more than doubling the single-cut saving `1 / 18` of
`experiments/neumann-counting-convex-domains` Theorem 2 (`1 / 9 < forestLadderConstant`). -/
theorem convex_neumann_forest_counting_bound {d : ℕ} (D : ConvexNeumannDomain d) :
    SatisfiesNeumannPolyaScaled D.spec (forestNeumannCountingFactor d D.besselZero) := by
  obtain ⟨hden_pos, hmult_lt2, hmult_gt1⟩ := forestNeumannCountingFactor_denom_bounds D
  have hfactor_pos : 0 < forestNeumannCountingFactor d D.besselZero :=
    mul_pos (by linarith) (krogerFactor_pos d)
  rw [(neumannPolyaScaled_equivalences D.spec D.eig_zero hfactor_pos).1]
  rw [D.spec_dim]
  intro lam hlam
  let N : ℕ := countingFn D.spec lam
  have hN_ge1 : 1 ≤ N := by
    have : 0 < countingFn D.spec lam :=
      eig_le_iff_lt_countingFn.mp (by rw [D.eig_zero]; exact le_of_lt hlam)
    exact this
  by_cases hN1 : N = 1
  · -- Single-mode regime `N(λ) = 1`: `λ < μ_2 = D.spec.eig 1`, controlled by Szegő–Weinberger & `A_d ≥ 2`
    have hlam_lt_eig1 : lam < D.spec.eig 1 := by
      refine lt_eig_iff_countingFn_le.mpr ?_
      change N ≤ 1
      omega
    have hd_pos : 0 < (d : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast D.two_le_dim
      linarith
    have hvol_lam : D.spec.vol * lam ^ ((d : ℝ) / 2) ≤
        ((d : ℝ) + 2) ^ ((d : ℝ) / 2) * unitBallVolume d := by
      have hrp : lam ^ ((d : ℝ) / 2) ≤ (D.spec.eig 1) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (le_of_lt hlam) (le_of_lt hlam_lt_eig1) (le_of_lt hd_pos)
      exact (mul_le_mul_of_nonneg_left hrp (le_of_lt D.spec.vol_pos)).trans D.szego_weinberger
    have hrecip := kroger_weyl_szegoWeinberger_reciprocity (Nat.one_le_of_lt D.two_le_dim)
    have hA_ge2 : (2 : ℝ) ≤ szegoWeinbergerRatio d := two_le_szegoWeinbergerRatio D.two_le_dim
    have hinvA_le : 1 / szegoWeinbergerRatio d ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos hA_ge2
    change forestNeumannCountingFactor d D.besselZero * weylConstant d * D.spec.vol *
        lam ^ ((d : ℝ) / 2) ≤ (N : ℝ)
    rw [hN1, Nat.cast_one]
    unfold forestNeumannCountingFactor
    set mult : ℝ := 1 / (1 - forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2)
    calc mult * krogerFactor d * weylConstant d * D.spec.vol * lam ^ ((d : ℝ) / 2)
        = mult * (krogerFactor d * weylConstant d * (D.spec.vol * lam ^ ((d : ℝ) / 2))) := by ring
      _ ≤ mult * (krogerFactor d * weylConstant d *
            (((d : ℝ) + 2) ^ ((d : ℝ) / 2) * unitBallVolume d)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hvol_lam
              (mul_nonneg (le_of_lt (krogerFactor_pos d)) (le_of_lt (weylConstant_pos d))))
            (by linarith)
      _ = mult * (1 / szegoWeinbergerRatio d) := by rw [hrecip]
      _ ≤ 2 * (1 / 2) :=
          mul_le_mul (le_of_lt hmult_lt2) hinvA_le
            (le_of_lt (one_div_pos.mpr (szegoWeinbergerRatio_pos d))) two_pos.le
      _ = 1 := by norm_num
  · -- Multi-mode regime `N(λ) ≥ 2`: integrate all Nearest-Neighbor Forest scales `ladderScale N j`
    have hN2 : 2 ≤ N := by omega
    let w : ℝ := (Real.pi / (4 * D.besselZero)) ^ 2
    have hw_pos : 0 < w :=
      sq_pos_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) D.besselZero_pos))
    -- Pointwise eigenvalue lower bound for every `k ∈ Icc 1 (N - 1)` (`j = k + 1 ∈ Icc 2 N`)
    have heig_lower : ∀ k ∈ Finset.Icc 1 (N - 1),
        (w / ((ladderScale N (k + 1) : ℝ) ^ 2)) * lam ≤ D.spec.eig k := by
      intro k hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      let j : ℕ := k + 1
      have hj2 : 2 ≤ j := by dsimp [j]; omega
      let m : ℕ := ladderScale N j
      have hm2 : 2 ≤ m := two_le_ladderScale N j
      let L : ℕ := m - 1
      have hL1_eq : ((L : ℝ) + 1) = (m : ℝ) := by
        have : L + 1 = m := by dsimp [L]; omega
        exact_mod_cast this
      have hu_eq : Real.pi ^ 2 / (16 * D.besselZero ^ 2 * ((L : ℝ) + 1) ^ 2) =
          w / ((m : ℝ) ^ 2) := by
        rw [hL1_eq]; dsimp [w]; field_simp; ring
      by_contra hlt_eig
      push Not at hlt_eig
      have hj_le_strict : j ≤ strictCountingFn D.spec ((w / ((m : ℝ) ^ 2)) * lam) := by
        have : k < strictCountingFn D.spec ((w / ((m : ℝ) ^ 2)) * lam) :=
          eig_lt_iff_lt_strictCountingFn.mp hlt_eig
        dsimp [j]; omega
      rcases convex_neumann_forest_growth D hlam L with hle1 | ⟨M, _, hM_ge, hcount_ge⟩
      · rw [hu_eq] at hle1
        omega
      · rw [hu_eq] at hM_ge
        have hjM : j ≤ M := hj_le_strict.trans hM_ge
        have hMN : M + (ladderScale N j - 1) * ((M + 1) / 2) ≤ N := hcount_ge
        exact ladderScale_exceeds_contradiction hj2 hjM hMN
    -- Bound the Riesz-1 sum `∑_{k < N} (λ - μ_{k+1})` from above
    have hriesz_upper :
        rieszMean D.spec 1 lam ≤ (N : ℝ) * lam * (1 - normalizedLadderSum N * w) := by
      unfold rieszMean
      rw [sublevelFinset_eq_range]
      change (∑ k ∈ Finset.range N, (lam - D.spec.eig k) ^ (1 : ℝ)) ≤ _
      have hpow1 : ∑ k ∈ Finset.range N, (lam - D.spec.eig k) ^ (1 : ℝ) =
          ∑ k ∈ Finset.range N, (lam - D.spec.eig k) :=
        Finset.sum_congr rfl (fun _ _ => Real.rpow_one _)
      rw [hpow1]
      have hrange_split : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange_split, Finset.sum_insert (by simp)]
      have h0_term : lam - D.spec.eig 0 = lam := by rw [D.eig_zero, sub_zero]
      have hrest_le : ∑ k ∈ Finset.Icc 1 (N - 1), (lam - D.spec.eig k) ≤
          ∑ k ∈ Finset.Icc 1 (N - 1), (lam - (w / ((ladderScale N (k + 1) : ℝ) ^ 2)) * lam) :=
        Finset.sum_le_sum (fun k hk => sub_le_sub_left (heig_lower k hk) lam)
      have hshift_sum : ∑ k ∈ Finset.Icc 1 (N - 1),
          (lam - (w / ((ladderScale N (k + 1) : ℝ) ^ 2)) * lam) =
          ((N : ℝ) - 1) * lam -
            lam * w * ∑ j ∈ Finset.Icc 2 N, (1 : ℝ) / ((ladderScale N j : ℝ) ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
        have hcard : N - 1 + 1 - 1 = N - 1 := by omega
        rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        congr 1
        have hbij : ∑ k ∈ Finset.Icc 1 (N - 1), (w / ((ladderScale N (k + 1) : ℝ) ^ 2)) * lam =
            ∑ j ∈ Finset.Icc 2 N, (lam * w) * ((1 : ℝ) / ((ladderScale N j : ℝ) ^ 2)) := by
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a _ b _ h; omega
          · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k _; ring
        rw [hbij, ← Finset.mul_sum]
      have hnls_def : lam * w * ∑ j ∈ Finset.Icc 2 N, (1 : ℝ) / ((ladderScale N j : ℝ) ^ 2) =
          (N : ℝ) * lam * normalizedLadderSum N * w := by
        unfold normalizedLadderSum
        have hN_ne : (N : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h0_term]
      linarith
    have hflc_lt := forestLadderConstant_lt_normalizedLadderSum hN2
    have hriesz_flc :
        rieszMean D.spec 1 lam ≤ (N : ℝ) * lam * (1 - forestLadderConstant * w) := by
      have hw_mul : forestLadderConstant * w < normalizedLadderSum N * w :=
        mul_lt_mul_of_pos_right hflc_lt hw_pos
      have hNlam_pos : 0 < (N : ℝ) * lam := mul_pos (by positivity) hlam
      nlinarith
    have hkroger := D.kroger_riesz_one lam (le_of_lt hlam)
    have hrpow_split : lam ^ (1 + (d : ℝ) / 2) = lam * lam ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_add hlam, Real.rpow_one]
    rw [hrpow_split] at hkroger
    have hcomb : krogerFactor d * weylConstant d * D.spec.vol * (lam * lam ^ ((d : ℝ) / 2)) ≤
        (N : ℝ) * lam * (1 - forestLadderConstant * w) :=
      hkroger.trans hriesz_flc
    have hcancel_lam : krogerFactor d * weylConstant d * D.spec.vol * lam ^ ((d : ℝ) / 2) ≤
        (N : ℝ) * (1 - forestLadderConstant * w) := by
      refine le_of_mul_le_mul_right ?_ hlam
      linarith
    change forestNeumannCountingFactor d D.besselZero * weylConstant d * D.spec.vol *
        lam ^ ((d : ℝ) / 2) ≤ (N : ℝ)
    unfold forestNeumannCountingFactor
    have hdiv := (div_le_iff₀ hden_pos).mpr hcancel_lam
    calc 1 / (1 - forestLadderConstant * w) * krogerFactor d * weylConstant d *
          D.spec.vol * lam ^ ((d : ℝ) / 2)
        = (krogerFactor d * weylConstant d * D.spec.vol * lam ^ ((d : ℝ) / 2)) /
            (1 - forestLadderConstant * w) := by ring
      _ ≤ (N : ℝ) := hdiv

/-- **Strict Comparison with `experiments/neumann-counting-convex-domains` Theorem 2 (`∀ d ≥ 2`)**:
In every dimension `d ≥ 2`, `forestNeumannCountingFactor d j_d` strictly exceeds both Kröger's
universal constant `2 / (d + 2)` and the single-cut bound
`(1 / (1 - (1 / 18) * (π / j_d)² / 16))` (`u_d = (π / (12 j_d))²`, `1 / (1 - u_d / 2)`) of
`experiments/neumann-counting-convex-domains`. -/
theorem forestNeumannCountingFactor_gt_singleCut_and_kroger {d : ℕ} (D : ConvexNeumannDomain d) :
    let u_d : ℝ := (Real.pi / (12 * D.besselZero)) ^ 2
    krogerFactor d < (1 / (1 - u_d / 2)) * krogerFactor d ∧
    (1 / (1 - u_d / 2)) * krogerFactor d < forestNeumannCountingFactor d D.besselZero := by
  intro u_d
  obtain ⟨hden_pos, _, _⟩ := forestNeumannCountingFactor_denom_bounds D
  have h19 : (1 : ℝ) / 9 < forestLadderConstant := forestLadderConstant_bounds.2.2
  have hw_pos : 0 < (Real.pi / (4 * D.besselZero)) ^ 2 :=
    sq_pos_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) D.besselZero_pos))
  have hud_eq : u_d / 2 = ((1 : ℝ) / 18) * (Real.pi / (4 * D.besselZero)) ^ 2 := by
    dsimp [u_d]; ring
  have hud_pos : 0 < u_d / 2 := by rw [hud_eq]; positivity
  have hlt_sav : u_d / 2 < forestLadderConstant * (Real.pi / (4 * D.besselZero)) ^ 2 := by
    rw [hud_eq]
    refine mul_lt_mul_of_pos_right ?_ hw_pos
    linarith
  have hden_old_pos : 0 < 1 - u_d / 2 := by linarith
  have hk_pos : 0 < krogerFactor d := krogerFactor_pos d
  refine ⟨?_, ?_⟩
  · have h1 : 1 < 1 / (1 - u_d / 2) := (one_lt_div hden_old_pos).mpr (by linarith)
    nlinarith
  · unfold forestNeumannCountingFactor
    refine mul_lt_mul_of_pos_right ?_ hk_pos
    exact one_div_lt_one_div_of_lt hden_pos (by linarith)

/-- **Three-Dimensional Numerical Improvement (`j_3 = π`, Certified via `Complex.besselJ`)**:
In dimension `d = 3` (where `Complex.besselJ (1 / 2) π = 0` gives `j_3 = π`), the normalized
Neumann counting constant `forestNeumannCountingFactor 3 π` satisfies
`2 / 5 < 576 / 1435 < 141 / 350 < forestNeumannCountingFactor 3 π < 403 / 1000`. -/
theorem threeDim_forestNeumannCountingFactor_bounds :
    Complex.besselJ (1 / 2 : ℂ) (Real.pi : ℂ) = 0 ∧
    Real.pi * √(3 : ℝ) / 2 ≤ Real.pi ∧
    (2 : ℝ) / 5 < 576 / 1435 ∧
    (576 : ℝ) / 1435 < 141 / 350 ∧
    (141 : ℝ) / 350 < forestNeumannCountingFactor 3 Real.pi ∧
    forestNeumannCountingFactor 3 Real.pi < 403 / 1000 := by
  have hbessel := besselJ_one_half_pi_eq_zero_and_pos_on_Ioo.1
  have hsqrt3_le2 : √(3 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcube : Real.pi * √(3 : ℝ) / 2 ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  obtain ⟨hflc_lo, hflc_hi, _⟩ := forestLadderConstant_bounds
  have hw3 : (Real.pi / (4 * Real.pi)) ^ 2 = (1 : ℝ) / 16 := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  have hk3 : krogerFactor 3 = (2 : ℝ) / 5 := by
    unfold krogerFactor; norm_num
  unfold forestNeumannCountingFactor
  rw [hw3, hk3]
  have hden_pos : 0 < 1 - forestLadderConstant * (1 / 16) := by linarith
  refine ⟨hbessel, hcube, by norm_num, by norm_num, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hden_pos]
    linarith
  · rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hden_pos]
    linarith

end

end TruthMines.PolyaEigenvalueConjecture
