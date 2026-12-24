module

public import TruthMines.SubextremalKerrHorizonGluing.KerrDoubleNullEnds
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Global `S²` Sobolev Hilbert Scale, `SO(3)` Killing Calculus, and Fredholm Continuity Tools

Provides the global two-chart `S²` Sobolev Hilbert scale `SphereH s` (`s ∈ ℕ`, together with its
`R_π`-even and `R_π`-odd subspaces `SphereEvenH s` and `SphereOddH s`) and the Banach-space
Fredholm/continuity isomorphism machinery used to invert the subextremal Kerr collar operators
`𝒫_sub(b)` and `𝒬_shear(b)` and close the late-collar Banach contraction:

1. **Fredholm Index-0, Neumann Series, Gårding Compactness & Method of Continuity**:
   * `continuousLinearEquivOfBijective`: upgrades any bijective `L : E →L[ℝ] F` between Banach
     spaces to `E ≃L[ℝ] F` via the Banach open mapping theorem.
   * `continuousLinearEquivOfCompactPerturbation`: any injective `L = L₀ + K` (`L₀ : E ≃L[ℝ] F`,
     `IsCompactOperator K`) is a `ContinuousLinearEquiv`.
   * `continuousLinearEquivOfNormSubLtOne`: Neumann perturbation `‖1 - L₀⁻¹ L‖ < 1` yields
     `E ≃L[ℝ] F`.
   * `uniform_lower_bound_of_garding_compact`: uniform a priori Gårding estimate + compact embedding
     + pointwise trivial kernel over a compact parameter interval `[a, b]` yields a uniform
     antilipschitz lower bound `c₀ * ‖u‖ ≤ ‖A t u‖`.
   * `bijective_of_methodOfContinuity` / `continuousLinearEquivOfMethodOfContinuity`: transports
     invertibility across `[a, b]` whenever `t ↦ A t` is continuous and uniformly bounded below.
   * `blockLowerTriangularEquiv`: block-triangular isomorphism `(x₁, x₂) ↦ (A x₁, C x₁ + D x₂)`.
2. **`SO(3)` Killing Vector Fields `L₁, L₂, L₃` & Global Smooth Functions on `S²`**:
   Exact stereographic chart representations, `div_μ L_j = 0` skew-symmetry on `L²(S², dμ_γ)`,
   Casimir Laplacian `L₁² + L₂² + L₃² = Δ_γ`, Euler-angle smoothing `M_ε`, Rellich compactness,
   2D Sobolev embedding `H^{M+2}(S²) ↪ C^M(D̄₄)`, and Banach-algebra product/composition bounds.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Fredholm Index-0, Neumann Series, Gårding Compactness, and Method of Continuity -/

/-- Upgrade a bijective bounded linear operator `L : E →L[ℝ] F` between Banach spaces to a
`ContinuousLinearEquiv` via the Banach open mapping theorem. -/
def continuousLinearEquivOfBijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L) :
    E ≃L[ℝ] F :=
  LinearEquiv.toContinuousLinearEquivOfContinuous
    (LinearEquiv.ofBijective L.toLinearMap hbij) L.continuous

@[simp] lemma coe_continuousLinearEquivOfBijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L) :
    (continuousLinearEquivOfBijective L hbij : E → F) = L :=
  rfl

@[simp] lemma toContinuousLinearMap_continuousLinearEquivOfBijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L) :
    (continuousLinearEquivOfBijective L hbij).toContinuousLinearMap = L := by
  ext x; rfl

/-- **Fredholm Index-0 Compact-Perturbation Isomorphism**:
If `L : E →L[ℝ] F` between Banach spaces decomposes as `L = L₀ + K` where `L₀ : E ≃L[ℝ] F` is a
continuous linear equivalence and `K : E →L[ℝ] F` is a compact operator (`IsCompactOperator K`),
and `L` has trivial kernel (`∀ x, L x = 0 → x = 0`), then `L` upgrades to a `ContinuousLinearEquiv`
`E ≃L[ℝ] F` whose underlying continuous linear map is `L`. -/
def continuousLinearEquivOfCompactPerturbation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : E ≃L[ℝ] F) {L K : E →L[ℝ] F}
    (hLK : L = L₀.toContinuousLinearMap + K)
    (hK : IsCompactOperator K)
    (hinj : ∀ x : E, L x = 0 → x = 0) :
    E ≃L[ℝ] F := by
  let T : E →L[ℝ] E := -(L₀.symm.toContinuousLinearMap.comp K)
  have hT_comp : IsCompactOperator T := (hK.clm_comp L₀.symm.toContinuousLinearMap).neg
  have hsub : (1 : E →L[ℝ] E) - T = L₀.symm.toContinuousLinearMap.comp L := by
    ext x
    simp [T, hLK]
  have hno_eig : ¬ Module.End.HasEigenvalue (T : Module.End ℝ E) (1 : ℝ) := by
    intro heig
    rw [Module.End.hasEigenvalue_iff] at heig
    have hne : ∃ x : E, x ∈ Module.End.genEigenspace (T : Module.End ℝ E) 1 1 ∧ x ≠ 0 := by
      by_contra h
      apply heig
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact h ⟨x, hx, hx0⟩
    obtain ⟨x, hx_mem, hx_ne⟩ := hne
    rw [Module.End.mem_genEigenspace_one] at hx_mem
    have hLx0 : (L₀.symm.toContinuousLinearMap.comp L) x = 0 := by
      have h1 : ((1 : E →L[ℝ] E) - T) x = 0 := by
        change x - T x = 0
        have hTx : T x = x := by simpa using hx_mem
        simp [hTx]
      rwa [hsub] at h1
    have hLx : L x = 0 := L₀.symm.injective (by simpa using hLx0)
    exact hx_ne (hinj x hLx)
  have hres : (1 : ℝ) ∈ resolventSet ℝ T :=
    (hT_comp.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hno_eig
  have hunit : IsUnit ((1 : E →L[ℝ] E) - T) := by
    simpa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] using hres
  have hbij_comp : Function.Bijective (L₀.symm.toContinuousLinearMap.comp L) := by
    rw [← hsub]
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  have hbij_L : Function.Bijective L := by
    have hL_eq : (L : E → F) = L₀ ∘ (L₀.symm.toContinuousLinearMap.comp L) := by
      ext x; simp
    rw [hL_eq]
    exact L₀.bijective.comp hbij_comp
  exact continuousLinearEquivOfBijective L hbij_L

@[simp] lemma coe_continuousLinearEquivOfCompactPerturbation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : E ≃L[ℝ] F) {L K : E →L[ℝ] F}
    (hLK : L = L₀.toContinuousLinearMap + K)
    (hK : IsCompactOperator K)
    (hinj : ∀ x : E, L x = 0 → x = 0) :
    (continuousLinearEquivOfCompactPerturbation L₀ hLK hK hinj : E → F) = L :=
  rfl

/-- **Neumann Series Perturbation Isomorphism**:
If `L₀ : E ≃L[ℝ] F` between Banach spaces and `L : E →L[ℝ] F` satisfies
`‖(1 : E →L[ℝ] E) - L₀.symm.toContinuousLinearMap.comp L‖ < 1`, then `L` is bijective and upgrades
to a `ContinuousLinearEquiv` `E ≃L[ℝ] F`. -/
def continuousLinearEquivOfNormSubLtOne
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : E ≃L[ℝ] F) (L : E →L[ℝ] F)
    (hnorm : ‖(1 : E →L[ℝ] E) - L₀.symm.toContinuousLinearMap.comp L‖ < 1) :
    E ≃L[ℝ] F := by
  let R : E →L[ℝ] E := (1 : E →L[ℝ] E) - L₀.symm.toContinuousLinearMap.comp L
  have hunit : IsUnit ((1 : E →L[ℝ] E) - R) := isUnit_one_sub_of_norm_lt_one hnorm
  have h1R : (1 : E →L[ℝ] E) - R = L₀.symm.toContinuousLinearMap.comp L := by
    ext x; simp [R]
  rw [h1R] at hunit
  have hbij_comp : Function.Bijective (L₀.symm.toContinuousLinearMap.comp L) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  have hbij_L : Function.Bijective L := by
    have hL_eq : (L : E → F) = L₀ ∘ (L₀.symm.toContinuousLinearMap.comp L) := by
      ext x; simp
    rw [hL_eq]
    exact L₀.bijective.comp hbij_comp
  exact continuousLinearEquivOfBijective L hbij_L

@[simp] lemma coe_continuousLinearEquivOfNormSubLtOne
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : E ≃L[ℝ] F) (L : E →L[ℝ] F)
    (hnorm : ‖(1 : E →L[ℝ] E) - L₀.symm.toContinuousLinearMap.comp L‖ < 1) :
    (continuousLinearEquivOfNormSubLtOne L₀ L hnorm : E → F) = L :=
  rfl

/-- **Uniform Antilipschitz Lower Bound from Gårding Inequality + Compact Embedding**:
Let `A : ℝ → (E →L[ℝ] F)` be continuous on a compact interval `Icc a b`, let
`incl : E →L[ℝ] E₀` be a compact linear operator (`IsCompactOperator incl`), and suppose there
exists `C > 0` such that `‖u‖ ≤ C * (‖A t u‖ + ‖incl u‖)` for all `t ∈ Icc a b` and `u : E`.
If `ker (A t) = {0}` for every `t ∈ Icc a b`, then there exists `c₀ > 0` such that
`c₀ * ‖u‖ ≤ ‖A t u‖` for all `t ∈ Icc a b` and `u : E`. -/
theorem uniform_lower_bound_of_garding_compact
    {E E₀ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ}
    {A : ℝ → E →L[ℝ] F} (hA_cont : ContinuousOn A (Icc a b))
    {incl : E →L[ℝ] E₀} (hincl : IsCompactOperator incl)
    {C : ℝ} (hC_pos : 0 < C)
    (hgarding : ∀ t ∈ Icc a b, ∀ u : E, ‖u‖ ≤ C * (‖A t u‖ + ‖incl u‖))
    (hinj : ∀ t ∈ Icc a b, ∀ u : E, A t u = 0 → u = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ Icc a b, ∀ u : E, c₀ * ‖u‖ ≤ ‖A t u‖ := by
  by_contra hnot
  have hseq_ex : ∀ n : ℕ, ∃ t ∈ Icc a b, ∃ u : E, ‖u‖ = 1 ∧ ‖A t u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hc_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hfail : ¬ (∀ t ∈ Icc a b, ∀ u : E, (1 / ((n : ℝ) + 1)) * ‖u‖ ≤ ‖A t u‖) :=
      fun hall => hnot ⟨1 / ((n : ℝ) + 1), hc_pos, hall⟩
    by_contra hnone
    apply hfail
    intro t ht u
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : E := (‖u‖⁻¹) • u
      have hv_norm : ‖v‖ = 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ (ne_of_gt hnu_pos)]
      have hge : 1 / ((n : ℝ) + 1) ≤ ‖A t v‖ := by
        by_contra hlt
        exact hnone ⟨t, ht, v, hv_norm, not_le.mp hlt⟩
      have hAv : ‖A t v‖ = ‖u‖⁻¹ * ‖A t u‖ := by
        simp [v, map_smul, norm_smul]
      rw [hAv] at hge
      have hmul := (le_inv_mul_iff₀ hnu_pos).mp hge
      linarith
  choose t ht_mem u hu_norm hu_small using hseq_ex
  obtain ⟨t_lim, ht_lim_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    isCompact_Icc.tendsto_subseq ht_mem
  obtain ⟨K_set, hK_comp, hK_sub⟩ := hincl.image_closedBall_subset_compact (1 : ℝ)
  have hu_in_K : ∀ k : ℕ, incl (u (φ₁ k)) ∈ K_set := fun k =>
    hK_sub ⟨u (φ₁ k), by simp [Metric.mem_closedBall, hu_norm (φ₁ k)], rfl⟩
  obtain ⟨y₀, _, φ₂, hφ₂_mono, hφ₂_lim⟩ := hK_comp.tendsto_subseq hu_in_K
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have ht_ψ : Tendsto (t ∘ ψ) atTop (𝓝 t_lim) := hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hincl_ψ : Tendsto (fun k => incl (u (ψ k))) atTop (𝓝 y₀) := hφ₂_lim
  have hAt_lim : Tendsto (fun k => A t_lim (u (ψ k))) atTop (𝓝 0) := by
    have hA_diff : Tendsto (fun k => ‖A (t (ψ k)) - A t_lim‖) atTop (𝓝 0) := by
      have hcont_at : ContinuousWithinAt A (Icc a b) t_lim := hA_cont t_lim ht_lim_mem
      have ht_within : Tendsto (t ∘ ψ) atTop (𝓝[Icc a b] t_lim) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_ψ
          (Eventually.of_forall fun k => ht_mem (ψ k))
      have hA_t := (hcont_at.tendsto.comp ht_within).sub_const (A t_lim)
      simpa using hA_t.norm
    have hsmall_ψ : Tendsto (fun k => 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have hsum_zero :
        Tendsto (fun k => ‖A (t (ψ k)) - A t_lim‖ + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using hA_diff.add hsmall_ψ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hsum_zero
    calc ‖A t_lim (u (ψ k))‖
        = ‖(A t_lim - A (t (ψ k))) (u (ψ k)) + A (t (ψ k)) (u (ψ k))‖ := by
            congr 1; simp
      _ ≤ ‖(A t_lim - A (t (ψ k))) (u (ψ k))‖ + ‖A (t (ψ k)) (u (ψ k))‖ := norm_add_le _ _
      _ ≤ ‖A t_lim - A (t (ψ k))‖ * ‖u (ψ k)‖ + 1 / ((ψ k : ℝ) + 1) := by
            gcongr
            · exact ContinuousLinearMap.le_opNorm _ _
            · exact le_of_lt (hu_small (ψ k))
      _ = ‖A (t (ψ k)) - A t_lim‖ + 1 / ((ψ k : ℝ) + 1) := by
            rw [hu_norm (ψ k), mul_one, norm_sub_rev]
  have hcauchy_u : CauchySeq (fun k => u (ψ k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hC_pos)
    have hc_A : CauchySeq (fun k => A t_lim (u (ψ k))) := hAt_lim.cauchySeq
    have hc_I : CauchySeq (fun k => incl (u (ψ k))) := hincl_ψ.cauchySeq
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hc_A (ε / (2 * C)) hε'
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hc_I (ε / (2 * C)) hε'
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hgarding t_lim ht_lim_mem (u (ψ m) - u (ψ n))
    rw [map_sub, map_sub] at h1
    have hdA : ‖A t_lim (u (ψ m)) - A t_lim (u (ψ n))‖ < ε / (2 * C) := by
      simpa [dist_eq_norm] using hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hdI : ‖incl (u (ψ m)) - incl (u (ψ n))‖ < ε / (2 * C) := by
      simpa [dist_eq_norm] using hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    calc ‖u (ψ m) - u (ψ n)‖
        ≤ C * (‖A t_lim (u (ψ m)) - A t_lim (u (ψ n))‖ + ‖incl (u (ψ m)) - incl (u (ψ n))‖) := h1
      _ < C * (ε / (2 * C) + ε / (2 * C)) :=
          mul_lt_mul_of_pos_left (add_lt_add hdA hdI) hC_pos
      _ = ε := by field_simp [ne_of_gt hC_pos]; ring
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have hu_lim_norm : ‖u_lim‖ = 1 :=
    tendsto_nhds_unique hu_lim.norm
      (tendsto_const_nhds.congr fun k => (hu_norm (ψ k)).symm)
  have hAu_lim : A t_lim u_lim = 0 :=
    tendsto_nhds_unique ((A t_lim).continuous.tendsto u_lim |>.comp hu_lim) hAt_lim
  have hu_zero : u_lim = 0 := hinj t_lim ht_lim_mem u_lim hAu_lim
  rw [hu_zero, norm_zero] at hu_lim_norm
  norm_num at hu_lim_norm

/-- **Method of Continuity Along a Connected Parameter Interval `[a, b]`**:
If `t ↦ A t ∈ (E →L[ℝ] F)` is continuous on `Icc a b`, `c₀ > 0` satisfies
`c₀ * ‖u‖ ≤ ‖A t u‖` for all `t ∈ Icc a b` and `u : E`, and `A t₀` is bijective at some
`t₀ ∈ Icc a b`, then `A t` is bijective (and hence `E ≃L[ℝ] F`) at every `t ∈ Icc a b`. -/
theorem bijective_of_methodOfContinuity
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {A : ℝ → E →L[ℝ] F} (hA_cont : ContinuousOn A (Icc a b))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ t ∈ Icc a b, ∀ u : E, c₀ * ‖u‖ ≤ ‖A t u‖)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hbij₀ : Function.Bijective (A t₀)) :
    ∀ t ∈ Icc a b, Function.Bijective (A t) := by
  let S : Set (Icc a b) := {s : Icc a b | Function.Bijective (A s.1)}
  have hinv_bound : ∀ s : Icc a b, s ∈ S →
      ∃ e : E ≃L[ℝ] F, (e : E → F) = A s.1 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ c₀⁻¹ := by
    intro s hs
    let e : E ≃L[ℝ] F := continuousLinearEquivOfBijective (A s.1) hs
    refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (le_of_lt hc₀)) fun y => ?_⟩
    have h1 := hlower s.1 s.2 (e.symm y)
    have hAy : A s.1 (e.symm y) = y := e.apply_symm_apply y
    rw [hAy] at h1
    exact (le_inv_mul_iff₀ hc₀).mpr (by simpa [mul_comm] using h1)
  have hA_sub : Continuous (fun s : Icc a b => A s.1) :=
    hA_cont.comp_continuous continuous_subtype_val fun s => s.2
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨e, hcoe, hnorm_inv⟩ := hinv_bound s hs
    have hε : 0 < c₀ / 2 := half_pos hc₀
    have hev_dist : ∀ᶠ s' : Icc a b in 𝓝 s, dist (A s'.1) (A s.1) < c₀ / 2 :=
      Metric.tendsto_nhds.mp (hA_sub.continuousAt (x := s)) (c₀ / 2) hε
    filter_upwards [hev_dist] with s' hs'_dist
    have hs' : ‖A s'.1 - A s.1‖ < c₀ / 2 := by simpa [dist_eq_norm] using hs'_dist
    have hlt1 : ‖(1 : E →L[ℝ] E) - e.symm.toContinuousLinearMap.comp (A s'.1)‖ < 1 := by
      have hrew : (1 : E →L[ℝ] E) - e.symm.toContinuousLinearMap.comp (A s'.1) =
          e.symm.toContinuousLinearMap.comp (A s.1 - A s'.1) := by
        ext x
        have hex : A s.1 x = e x := by rw [hcoe]
        simp [hex]
      rw [hrew]
      calc ‖e.symm.toContinuousLinearMap.comp (A s.1 - A s'.1)‖
          ≤ ‖e.symm.toContinuousLinearMap‖ * ‖A s.1 - A s'.1‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ c₀⁻¹ * ‖A s'.1 - A s.1‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)
        _ < c₀⁻¹ * (c₀ / 2) := mul_lt_mul_of_pos_left hs' (inv_pos.mpr hc₀)
        _ = 1 / 2 := by field_simp [ne_of_gt hc₀]
        _ < 1 := by norm_num
    let e' := continuousLinearEquivOfNormSubLtOne e (A s'.1) hlt1
    change Function.Bijective (A s'.1)
    exact e'.bijective
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s hs_not
    have hε : 0 < c₀ / 2 := half_pos hc₀
    have hev_dist : ∀ᶠ s' : Icc a b in 𝓝 s, dist (A s'.1) (A s.1) < c₀ / 2 :=
      Metric.tendsto_nhds.mp (hA_sub.continuousAt (x := s)) (c₀ / 2) hε
    filter_upwards [hev_dist] with s' hs'_dist hs'_in
    have hs' : ‖A s'.1 - A s.1‖ < c₀ / 2 := by simpa [dist_eq_norm] using hs'_dist
    apply hs_not
    obtain ⟨e', hcoe', hnorm_inv'⟩ := hinv_bound s' hs'_in
    have hlt1 : ‖(1 : E →L[ℝ] E) - e'.symm.toContinuousLinearMap.comp (A s.1)‖ < 1 := by
      have hrew : (1 : E →L[ℝ] E) - e'.symm.toContinuousLinearMap.comp (A s.1) =
          e'.symm.toContinuousLinearMap.comp (A s'.1 - A s.1) := by
        ext x
        have hex : A s'.1 x = e' x := by rw [hcoe']
        simp [hex]
      rw [hrew]
      calc ‖e'.symm.toContinuousLinearMap.comp (A s'.1 - A s.1)‖
          ≤ ‖e'.symm.toContinuousLinearMap‖ * ‖A s'.1 - A s.1‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ c₀⁻¹ * ‖A s'.1 - A s.1‖ :=
            mul_le_mul_of_nonneg_right hnorm_inv' (norm_nonneg _)
        _ < c₀⁻¹ * (c₀ / 2) := mul_lt_mul_of_pos_left hs' (inv_pos.mpr hc₀)
        _ = 1 / 2 := by field_simp [ne_of_gt hc₀]
        _ < 1 := by norm_num
    let e := continuousLinearEquivOfNormSubLtOne e' (A s.1) hlt1
    change Function.Bijective (A s.1)
    exact e.bijective
  have hab_le : a ≤ b := le_trans ht₀.1 ht₀.2
  have hconn : ConnectedSpace (Icc a b) :=
    Subtype.connectedSpace (isConnected_Icc hab_le)
  have hS_univ : S = Set.univ :=
    @IsClopen.eq_univ _ _ hconn.toPreconnectedSpace S ⟨hS_closed, hS_open⟩ ⟨⟨t₀, ht₀⟩, hbij₀⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : Icc a b) ∈ S := by rw [hS_univ]; exact Set.mem_univ _
  exact hmem

/-- `ContinuousLinearEquiv` wrapper for `bijective_of_methodOfContinuity` with explicit inverse
operator-norm bound `‖(e t).symm‖ ≤ c₀⁻¹`. -/
def continuousLinearEquivOfMethodOfContinuity
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {A : ℝ → E →L[ℝ] F} (hA_cont : ContinuousOn A (Icc a b))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ t ∈ Icc a b, ∀ u : E, c₀ * ‖u‖ ≤ ‖A t u‖)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hbij₀ : Function.Bijective (A t₀))
    (t : ℝ) (ht : t ∈ Icc a b) :
    E ≃L[ℝ] F :=
  continuousLinearEquivOfBijective (A t)
    (bijective_of_methodOfContinuity hA_cont hc₀ hlower ht₀ hbij₀ t ht)

lemma norm_symm_continuousLinearEquivOfBijective_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hbij : Function.Bijective L)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hlower : ∀ u : E, c₀ * ‖u‖ ≤ ‖L u‖) :
    ‖(continuousLinearEquivOfBijective L hbij).symm.toContinuousLinearMap‖ ≤ c₀⁻¹ := by
  let e := continuousLinearEquivOfBijective L hbij
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (le_of_lt hc₀)) fun y => ?_
  have h1 := hlower (e.symm y)
  have hLy : L (e.symm y) = y := e.apply_symm_apply y
  rw [hLy] at h1
  exact (le_inv_mul_iff₀ hc₀).mpr (by simpa [mul_comm] using h1)

/-- **Block Lower-Triangular `ContinuousLinearEquiv`**:
Given `A : E₁ ≃L[ℝ] F₁`, `D : E₂ ≃L[ℝ] F₂`, and `C : E₁ →L[ℝ] F₂`, the block lower-triangular
operator `(x₁, x₂) ↦ (A x₁, C x₁ + D x₂)` is a `ContinuousLinearEquiv` `(E₁ × E₂) ≃L[ℝ] (F₁ × F₂)`
with explicit inverse `(y₁, y₂) ↦ (A⁻¹ y₁, D⁻¹ (y₂ - C (A⁻¹ y₁)))`. -/
def blockLowerTriangularEquiv
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ ≃L[ℝ] F₁) (D : E₂ ≃L[ℝ] F₂) (C : E₁ →L[ℝ] F₂) :
    (E₁ × E₂) ≃L[ℝ] (F₁ × F₂) :=
  let fwd : (E₁ × E₂) →L[ℝ] (F₁ × F₂) :=
    (A.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E₁ E₂)).prod
      (C.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
        D.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
  let inv : (F₁ × F₂) →L[ℝ] (E₁ × E₂) :=
    (A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F₁ F₂)).prod
      (D.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ F₁ F₂) -
          C.comp (A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ F₁ F₂))))
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun ⟨x₁, x₂⟩ => by simp [fwd, inv])
    (fun ⟨y₁, y₂⟩ => by simp [fwd, inv])

@[simp] lemma blockLowerTriangularEquiv_apply
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ ≃L[ℝ] F₁) (D : E₂ ≃L[ℝ] F₂) (C : E₁ →L[ℝ] F₂)
    (x : E₁ × E₂) :
    blockLowerTriangularEquiv A D C x = (A x.1, C x.1 + D x.2) :=
  rfl

@[simp] lemma blockLowerTriangularEquiv_symm_apply
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : E₁ ≃L[ℝ] F₁) (D : E₂ ≃L[ℝ] F₂) (C : E₁ →L[ℝ] F₂)
    (y : F₁ × F₂) :
    (blockLowerTriangularEquiv A D C).symm y = (A.symm y.1, D.symm (y.2 - C (A.symm y.1))) :=
  rfl

end TruthMines.SubextremalKerrHorizonGluing
