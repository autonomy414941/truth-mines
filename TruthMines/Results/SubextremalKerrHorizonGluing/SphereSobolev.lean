module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrDoubleNullEnds
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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


/-! ### 2. Global Smooth Functions on `S²`, `SO(3)` Killing Derivations, and `L²(S²)` Skew-Symmetry -/

/-- Stereographic planar coordinate pair `(X, Y) ∈ ℝ × ℝ`. -/
abbrev Pt2 : Type := ℝ × ℝ

/-- `C^∞` smoothness order `((⊤ : ℕ∞) : WithTop ℕ∞)` (excluding `ω`, so compactly supported
`Real.smoothTransition` cutoffs are included). -/
abbrev smoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Squared Euclidean radius `X² + Y²` on `Pt2`. -/
def normSq2 (p : Pt2) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Stereographic transition `τ(X, Y) = (X / (X² + Y²), Y / (X² + Y²))` on `Pt2 \ {0}`. -/
def stereoTransition2 (p : Pt2) : Pt2 :=
  (p.1 / normSq2 p, p.2 / normSq2 p)

/-- Half-turn rotation `R_π(X, Y) = (-X, -Y)` on `Pt2`. -/
def halfTurn2 (p : Pt2) : Pt2 := (-p.1, -p.2)

/-- Open stereographic disk `{p ∈ ℝ² | X² + Y² < R2}`. -/
def stereoDisk2 (R2 : ℝ) : Set Pt2 := {p : Pt2 | normSq2 p < R2}

/-- Open equatorial annulus `{p ∈ ℝ² | 1/3 < X² + Y² < 3}`. -/
def annulusPt2 : Set Pt2 := {p : Pt2 | (1 / 3 : ℝ) < normSq2 p ∧ normSq2 p < 3}

/-- Planar partial derivative `∂_X f(p) = Df(p)(1, 0)`. -/
def pderivX (f : Pt2 → ℝ) (p : Pt2) : ℝ := fderiv ℝ f p (1, 0)

/-- Planar partial derivative `∂_Y f(p) = Df(p)(0, 1)`. -/
def pderivY (f : Pt2 → ℝ) (p : Pt2) : ℝ := fderiv ℝ f p (0, 1)

lemma fderiv_pt2_apply (f : Pt2 → ℝ) (p v : Pt2) :
    fderiv ℝ f p v = v.1 * pderivX f p + v.2 * pderivY f p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

lemma contDiff_pderivX {n : ℕ∞} {f : Pt2 → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (pderivX f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma contDiff_pderivY {n : ℕ∞} {f : Pt2 → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (pderivY f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma contDiff_smooth_pderivX {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (pderivX f) := by
  have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) = smoothOrder := by simp [smoothOrder]
  exact contDiff_pderivX (n := ⊤) (by rwa [htop])

lemma contDiff_smooth_pderivY {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (pderivY f) := by
  have htop : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) = smoothOrder := by simp [smoothOrder]
  exact contDiff_pderivY (n := ⊤) (by rwa [htop])

lemma hasDerivAt_pderivX {f : Pt2 → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t : ℝ => f (t, y)) (pderivX f (x, y)) x := by
  have hpair : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hf.hasFDerivAt.comp_hasDerivAt x hpair

lemma hasDerivAt_pderivY {f : Pt2 → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t : ℝ => f (x, t)) (pderivY f (x, y)) y := by
  have hpair : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hf.hasFDerivAt.comp_hasDerivAt y hpair

@[simp] lemma pderivX_const (c : ℝ) (p : Pt2) : pderivX (fun _ => c) p = 0 := by
  simp [pderivX]

@[simp] lemma pderivY_const (c : ℝ) (p : Pt2) : pderivY (fun _ => c) p = 0 := by
  simp [pderivY]

@[simp] lemma pderivX_fst (p : Pt2) : pderivX (fun q : Pt2 => q.1) p = 1 :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) differentiableAt_fst).unique (hasDerivAt_id' p.1)

@[simp] lemma pderivY_fst (p : Pt2) : pderivY (fun q : Pt2 => q.1) p = 0 :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) differentiableAt_fst).unique
    (hasDerivAt_const p.2 p.1)

@[simp] lemma pderivX_snd (p : Pt2) : pderivX (fun q : Pt2 => q.2) p = 0 :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) differentiableAt_snd).unique
    (hasDerivAt_const p.1 p.2)

@[simp] lemma pderivY_snd (p : Pt2) : pderivY (fun q : Pt2 => q.2) p = 1 :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) differentiableAt_snd).unique (hasDerivAt_id' p.2)

lemma pderivX_add {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivX (fun q => f q + g q) p = pderivX f p + pderivX g p :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (hf.fun_add hg)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).add
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg))

lemma pderivY_add {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivY (fun q => f q + g q) p = pderivY f p + pderivY g p :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (hf.fun_add hg)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).add
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg))

lemma pderivX_sub {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivX (fun q => f q - g q) p = pderivX f p - pderivX g p :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (hf.fun_sub hg)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).sub
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg))

lemma pderivY_sub {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivY (fun q => f q - g q) p = pderivY f p - pderivY g p :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (hf.fun_sub hg)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).sub
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg))

lemma pderivX_mul {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivX (fun q => f q * g q) p = pderivX f p * g p + f p * pderivX g p :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (hf.fun_mul hg)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).mul
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg))

lemma pderivY_mul {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivY (fun q => f q * g q) p = pderivY f p * g p + f p * pderivY g p :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (hf.fun_mul hg)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).mul
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg))

lemma differentiableAt_div_pt2 {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hgp : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  have hinv : DifferentiableAt ℝ (fun q => (g q)⁻¹) p :=
    ((hasDerivAt_inv hgp).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt
  simpa only [div_eq_mul_inv] using hf.fun_mul hinv

lemma pderivX_div {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hgp : g p ≠ 0) :
    pderivX (fun q => f q / g q) p =
      (pderivX f p * g p - f p * pderivX g p) / (g p) ^ 2 :=
  (hasDerivAt_pderivX (x := p.1) (y := p.2) (differentiableAt_div_pt2 hf hg hgp)).unique
    ((hasDerivAt_pderivX (x := p.1) (y := p.2) hf).div
      (hasDerivAt_pderivX (x := p.1) (y := p.2) hg) hgp)

lemma pderivY_div {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hgp : g p ≠ 0) :
    pderivY (fun q => f q / g q) p =
      (pderivY f p * g p - f p * pderivY g p) / (g p) ^ 2 :=
  (hasDerivAt_pderivY (x := p.1) (y := p.2) (differentiableAt_div_pt2 hf hg hgp)).unique
    ((hasDerivAt_pderivY (x := p.1) (y := p.2) hf).div
      (hasDerivAt_pderivY (x := p.1) (y := p.2) hg) hgp)

lemma differentiable_normSq2 : Differentiable ℝ normSq2 := by
  unfold normSq2
  exact (differentiable_fst.pow 2).add (differentiable_snd.pow 2)

@[simp] lemma pderivX_normSq2 (p : Pt2) : pderivX normSq2 p = 2 * p.1 := by
  have hrew : normSq2 = fun q : Pt2 => q.1 * q.1 + q.2 * q.2 := by
    ext q; simp [normSq2, sq]
  rw [hrew, pderivX_add (differentiableAt_fst.fun_mul differentiableAt_fst)
        (differentiableAt_snd.fun_mul differentiableAt_snd),
      pderivX_mul differentiableAt_fst differentiableAt_fst,
      pderivX_mul differentiableAt_snd differentiableAt_snd]
  simp; ring

@[simp] lemma pderivY_normSq2 (p : Pt2) : pderivY normSq2 p = 2 * p.2 := by
  have hrew : normSq2 = fun q : Pt2 => q.1 * q.1 + q.2 * q.2 := by
    ext q; simp [normSq2, sq]
  rw [hrew, pderivY_add (differentiableAt_fst.fun_mul differentiableAt_fst)
        (differentiableAt_snd.fun_mul differentiableAt_snd),
      pderivY_mul differentiableAt_fst differentiableAt_fst,
      pderivY_mul differentiableAt_snd differentiableAt_snd]
  simp; ring

lemma normSq2_nonneg (p : Pt2) : 0 ≤ normSq2 p := by
  unfold normSq2; positivity

lemma one_add_normSq2_pos (p : Pt2) : 0 < 1 + normSq2 p := by
  linarith [normSq2_nonneg p]

lemma one_add_normSq2_ne_zero (p : Pt2) : 1 + normSq2 p ≠ 0 :=
  ne_of_gt (one_add_normSq2_pos p)

lemma normSq2_stereoTransition2 {p : Pt2} (hp : normSq2 p ≠ 0) :
    normSq2 (stereoTransition2 p) = 1 / normSq2 p := by
  unfold stereoTransition2
  unfold normSq2 at hp ⊢
  dsimp
  rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hp) hp]
  ring

lemma stereoTransition2_involutive {p : Pt2} (hp : normSq2 p ≠ 0) :
    stereoTransition2 (stereoTransition2 p) = p := by
  have hnorm : normSq2 (stereoTransition2 p) = 1 / normSq2 p := normSq2_stereoTransition2 hp
  calc stereoTransition2 (stereoTransition2 p)
      = ((stereoTransition2 p).1 / normSq2 (stereoTransition2 p),
         (stereoTransition2 p).2 / normSq2 (stereoTransition2 p)) := rfl
    _ = ((p.1 / normSq2 p) / (1 / normSq2 p), (p.2 / normSq2 p) / (1 / normSq2 p)) := by
        rw [hnorm]; rfl
    _ = p := by
        ext <;> dsimp <;> rw [div_div_div_cancel_right₀ hp, div_one]

@[simp] lemma stereoTransition2_halfTurn2 (p : Pt2) :
    stereoTransition2 (halfTurn2 p) = halfTurn2 (stereoTransition2 p) := by
  unfold stereoTransition2 halfTurn2 normSq2
  ext <;> dsimp <;> ring

/-- Explicit `2 × 2` linear map `(x, y) ↦ (a x + b y, c x + d y)` on `Pt2 = ℝ × ℝ`. -/
def mat2CLM (a b c d : ℝ) : Pt2 →L[ℝ] Pt2 :=
  ((a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  ((c • ContinuousLinearMap.fst ℝ ℝ ℝ) + (d • ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] lemma mat2CLM_apply (a b c d : ℝ) (v : Pt2) :
    mat2CLM a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  ext <;> simp [mat2CLM]

lemma det_mat2CLM (a b c d : ℝ) :
    LinearMap.det (mat2CLM a b c d).toLinearMap = a * d - b * c := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] Pt2 :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← LinearMap.det_conj (mat2CLM a b c d).toLinearMap e.symm, ← LinearMap.det_toMatrix']
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, e, mat2CLM]

/-- Explicit Fréchet derivative of `stereoTransition2` at `p ≠ 0`. -/
def stereoTransition2CLM (p : Pt2) : Pt2 →L[ℝ] Pt2 :=
  let ρ2 := normSq2 p
  mat2CLM ((p.2 ^ 2 - p.1 ^ 2) / ρ2 ^ 2) (-2 * p.1 * p.2 / ρ2 ^ 2)
          (-2 * p.1 * p.2 / ρ2 ^ 2) ((p.1 ^ 2 - p.2 ^ 2) / ρ2 ^ 2)

lemma hasFDerivAt_stereoTransition2 {p : Pt2} (hp : normSq2 p ≠ 0) :
    HasFDerivAt stereoTransition2 (stereoTransition2CLM p) p := by
  have hfst : HasFDerivAt (fun q : Pt2 => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : Pt2 => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hρ : HasFDerivAt normSq2
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : Pt2 => q.1 * q.1)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hfst.fun_mul hfst).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
        simp; ring
    have h2 : HasFDerivAt (fun q : Pt2 => q.2 * q.2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hsnd.fun_mul hsnd).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
        simp; ring
    have hrew : (fun q : Pt2 => q.1 * q.1 + q.2 * q.2) = normSq2 := by
      ext q; simp [normSq2, sq]
    rw [← hrew]
    exact h1.fun_add h2
  have hinv : HasFDerivAt (fun q : Pt2 => (normSq2 q)⁻¹)
      ((-(normSq2 p ^ 2)⁻¹) •
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasDerivAt_inv hp).comp_hasFDerivAt p hρ
  have h1 := (hfst.fun_mul hinv).prodMk (hsnd.fun_mul hinv)
  have hrew : (fun q : Pt2 => (q.1 * (normSq2 q)⁻¹, q.2 * (normSq2 q)⁻¹)) = stereoTransition2 := by
    ext q <;> simp [stereoTransition2, div_eq_mul_inv]
  rw [hrew] at h1
  refine h1.congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨v1, v2⟩ => ?_
  have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  apply Prod.ext
  · simp [stereoTransition2CLM, mat2CLM]
    apply eq_of_sub_eq_zero; field_simp [hp, hp2]; unfold normSq2; ring
  · simp [stereoTransition2CLM, mat2CLM]
    apply eq_of_sub_eq_zero; field_simp [hp, hp2]; unfold normSq2; ring

lemma abs_det_stereoTransition2CLM {p : Pt2} (hp : normSq2 p ≠ 0) :
    |LinearMap.det (stereoTransition2CLM p).toLinearMap| = 1 / (normSq2 p) ^ 2 := by
  have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
  unfold stereoTransition2CLM
  rw [det_mat2CLM]
  have hdet :
      ((p.2 ^ 2 - p.1 ^ 2) / (normSq2 p) ^ 2) * ((p.1 ^ 2 - p.2 ^ 2) / (normSq2 p) ^ 2) -
        (-2 * p.1 * p.2 / (normSq2 p) ^ 2) * (-2 * p.1 * p.2 / (normSq2 p) ^ 2) =
      (-1) / (normSq2 p) ^ 2 := by
    have hp4 : (normSq2 p) ^ 2 * (normSq2 p) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hp)
    have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff hp4 hp2]
    unfold normSq2
    ring
  rw [hdet, neg_div, abs_neg, abs_of_pos (by positivity)]

lemma contDiffOn_stereoTransition2 {s : Set Pt2} (hs : ∀ p ∈ s, normSq2 p ≠ 0) :
    ContDiffOn ℝ smoothOrder stereoTransition2 s := by
  have hnorm : ContDiff ℝ smoothOrder normSq2 := by
    unfold normSq2
    exact (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact (contDiffOn_fst.div hnorm.contDiffOn hs).prodMk
    (contDiffOn_snd.div hnorm.contDiffOn hs)

/-- Smooth radial partition-of-unity function on `S²`:
`psiStereo2(X, Y) = Real.smoothTransition ((1 + 3 * ((1 - (X² + Y²)) / (1 + X² + Y²))) / 2)`,
satisfying `psiStereo2(p) + psiStereo2(τ(p)) = 1` for all `p ≠ 0`, `psiStereo2(p) = 1` for
`X² + Y² ≤ 1/2`, `psiStereo2(p) = 0` for `X² + Y² ≥ 2`, and `psiStereo2(p) > 0` for `X² + Y² < 2`. -/
def psiStereo2 (p : Pt2) : ℝ :=
  Real.smoothTransition ((1 + 3 * ((1 - normSq2 p) / (1 + normSq2 p))) / 2)

lemma contDiff_psiStereo2 : ContDiff ℝ smoothOrder psiStereo2 := by
  unfold psiStereo2
  have hnorm : ContDiff ℝ smoothOrder normSq2 :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hquot : ContDiff ℝ smoothOrder (fun p : Pt2 => (1 - normSq2 p) / (1 + normSq2 p)) :=
    (contDiff_const.sub hnorm).div (contDiff_const.add hnorm) one_add_normSq2_ne_zero
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul hquot)).div_const 2)

lemma psiStereo2_nonneg (p : Pt2) : 0 ≤ psiStereo2 p :=
  Real.smoothTransition.nonneg _

lemma psiStereo2_le_one (p : Pt2) : psiStereo2 p ≤ 1 :=
  Real.smoothTransition.le_one _

@[simp] lemma psiStereo2_halfTurn2 (p : Pt2) : psiStereo2 (halfTurn2 p) = psiStereo2 p := by
  unfold psiStereo2 normSq2 halfTurn2
  dsimp; ring_nf

lemma psiStereo2_eq_one_of_le {p : Pt2} (hp : normSq2 p ≤ 1 / 2) :
    psiStereo2 p = 1 := by
  unfold psiStereo2
  apply Real.smoothTransition.one_of_one_le
  have hpos : 0 < 1 + normSq2 p := one_add_normSq2_pos p
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h1 : (1 : ℝ) ≤ 3 * ((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [mul_div_assoc', le_div_iff₀ hpos]; linarith
  linarith

lemma psiStereo2_eq_zero_of_ge {p : Pt2} (hp : 2 ≤ normSq2 p) :
    psiStereo2 p = 0 := by
  unfold psiStereo2
  apply Real.smoothTransition.zero_of_nonpos
  have hpos : 0 < 1 + normSq2 p := one_add_normSq2_pos p
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h1 : 3 * ((1 - normSq2 p) / (1 + normSq2 p)) ≤ -1 := by
    rw [mul_div_assoc', div_le_iff₀ hpos]; linarith
  linarith

lemma psiStereo2_pos_of_lt {p : Pt2} (hp : normSq2 p < 2) :
    0 < psiStereo2 p := by
  unfold psiStereo2
  apply Real.smoothTransition.pos_of_pos
  have hpos : 0 < 1 + normSq2 p := one_add_normSq2_pos p
  apply div_pos _ (by norm_num)
  have h1 : -1 < 3 * ((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [mul_div_assoc', lt_div_iff₀ hpos]; linarith
  linarith

lemma smoothTransition_add_symm (t : ℝ) :
    Real.smoothTransition t + Real.smoothTransition (1 - t) = 1 := by
  unfold Real.smoothTransition
  have hd : expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0 :=
    ne_of_gt (Real.smoothTransition.pos_denom t)
  have h1 : 1 - (1 - t) = t := by ring
  rw [h1, add_comm (expNegInvGlue (1 - t)) (expNegInvGlue t), ← add_div, div_self hd]

lemma psiStereo2_partition {p : Pt2} (hp : normSq2 p ≠ 0) :
    psiStereo2 p + psiStereo2 (stereoTransition2 p) = 1 := by
  unfold psiStereo2
  rw [normSq2_stereoTransition2 hp]
  have hpos : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hpos' : 1 + 1 / normSq2 p ≠ 0 := by
    have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
    positivity
  have hquot : (1 - 1 / normSq2 p) / (1 + 1 / normSq2 p) =
      -((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [← neg_div, div_eq_div_iff hpos' hpos]
    have hmul1 : (1 - 1 / normSq2 p) * (1 + normSq2 p) = normSq2 p - 1 / normSq2 p := by
      calc (1 - 1 / normSq2 p) * (1 + normSq2 p)
          = 1 + normSq2 p - 1 / normSq2 p - (1 / normSq2 p) * normSq2 p := by ring
        _ = normSq2 p - 1 / normSq2 p := by rw [one_div_mul_cancel hp]; ring
    have hmul2 : -(1 - normSq2 p) * (1 + 1 / normSq2 p) = normSq2 p - 1 / normSq2 p := by
      calc -(1 - normSq2 p) * (1 + 1 / normSq2 p)
          = normSq2 p - 1 - 1 / normSq2 p + normSq2 p * (1 / normSq2 p) := by ring
        _ = normSq2 p - 1 / normSq2 p := by rw [mul_one_div_cancel hp]; ring
    rw [hmul1, hmul2]
  have harg :
      (1 + 3 * ((1 - 1 / normSq2 p) / (1 + 1 / normSq2 p))) / 2 =
      1 - (1 + 3 * ((1 - normSq2 p) / (1 + normSq2 p))) / 2 := by
    rw [hquot]; ring
  rw [harg]
  exact smoothTransition_add_symm _

lemma hasCompactSupport_of_vanish_ge_two {G : Pt2 → ℝ}
    (hG : ∀ p : Pt2, 2 ≤ normSq2 p → G p = 0) :
    HasCompactSupport G := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)) ?_
  intro p hp
  rw [Function.mem_support] at hp
  have hlt : normSq2 p < 2 := by
    by_contra hge
    exact hp (hG p (not_lt.mp hge))
  unfold normSq2 at hlt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- A globally `C^∞` real-valued function on `S²` represented by its North (`true`) and South
(`false`) stereographic chart pullbacks on `ℝ²`, compatible under `stereoTransition2`. -/
@[ext]
structure SmoothSphereFn where
  chart : Bool → Pt2 → ℝ
  smooth : ∀ b : Bool, ContDiff ℝ smoothOrder (chart b)
  transition : ∀ p : Pt2, normSq2 p ≠ 0 →
    chart false (stereoTransition2 p) = chart true p

namespace SmoothSphereFn

lemma transition_symm (f : SmoothSphereFn) {p : Pt2} (hp : normSq2 p ≠ 0) :
    f.chart true (stereoTransition2 p) = f.chart false p := by
  have hτ_ne : normSq2 (stereoTransition2 p) ≠ 0 := by
    rw [normSq2_stereoTransition2 hp]; exact one_div_ne_zero hp
  have h := f.transition (stereoTransition2 p) hτ_ne
  rw [stereoTransition2_involutive hp] at h
  exact h.symm

lemma transition_bool (f : SmoothSphereFn) (b : Bool) {p : Pt2} (hp : normSq2 p ≠ 0) :
    f.chart (!b) (stereoTransition2 p) = f.chart b p := by
  cases b
  · exact f.transition_symm hp
  · exact f.transition p hp

lemma continuous_chart (f : SmoothSphereFn) (b : Bool) : Continuous (f.chart b) :=
  (f.smooth b).continuous

lemma differentiable_chart (f : SmoothSphereFn) (b : Bool) : Differentiable ℝ (f.chart b) :=
  (f.smooth b).differentiable (by simp [smoothOrder])

instance : Zero SmoothSphereFn :=
  ⟨⟨fun _ _ => 0, fun _ => contDiff_const, fun _ _ => rfl⟩⟩

instance : One SmoothSphereFn :=
  ⟨⟨fun _ _ => 1, fun _ => contDiff_const, fun _ _ => rfl⟩⟩

instance : Add SmoothSphereFn :=
  ⟨fun f g =>
    ⟨fun b p => f.chart b p + g.chart b p,
     fun b => (f.smooth b).add (g.smooth b),
     fun p hp => by simp [f.transition p hp, g.transition p hp]⟩⟩

instance : Neg SmoothSphereFn :=
  ⟨fun f =>
    ⟨fun b p => -f.chart b p,
     fun b => (f.smooth b).neg,
     fun p hp => by simp [f.transition p hp]⟩⟩

instance : Sub SmoothSphereFn :=
  ⟨fun f g =>
    ⟨fun b p => f.chart b p - g.chart b p,
     fun b => (f.smooth b).sub (g.smooth b),
     fun p hp => by simp [f.transition p hp, g.transition p hp]⟩⟩

instance : Mul SmoothSphereFn :=
  ⟨fun f g =>
    ⟨fun b p => f.chart b p * g.chart b p,
     fun b => (f.smooth b).mul (g.smooth b),
     fun p hp => by simp [f.transition p hp, g.transition p hp]⟩⟩

instance : SMul ℝ SmoothSphereFn :=
  ⟨fun c f =>
    ⟨fun b p => c * f.chart b p,
     fun b => contDiff_const.mul (f.smooth b),
     fun p hp => by simp [f.transition p hp]⟩⟩

@[simp] lemma zero_chart (b : Bool) (p : Pt2) : (0 : SmoothSphereFn).chart b p = 0 := rfl
@[simp] lemma one_chart (b : Bool) (p : Pt2) : (1 : SmoothSphereFn).chart b p = 1 := rfl
@[simp] lemma add_chart (f g : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (f + g).chart b p = f.chart b p + g.chart b p := rfl
@[simp] lemma neg_chart (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (-f).chart b p = -f.chart b p := rfl
@[simp] lemma sub_chart (f g : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (f - g).chart b p = f.chart b p - g.chart b p := rfl
@[simp] lemma mul_chart (f g : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (f * g).chart b p = f.chart b p * g.chart b p := rfl
@[simp] lemma smul_chart (c : ℝ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (c • f).chart b p = c * f.chart b p := rfl

instance : CommRing SmoothSphereFn where
  add := (· + ·)
  add_assoc _ _ _ := by ext b p; exact add_assoc _ _ _
  zero := 0
  zero_add _ := by ext b p; exact zero_add _
  add_zero _ := by ext b p; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by ext b p; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel _ := by ext b p; exact neg_add_cancel _
  add_comm _ _ := by ext b p; exact add_comm _ _
  mul := (· * ·)
  left_distrib _ _ _ := by ext b p; exact mul_add _ _ _
  right_distrib _ _ _ := by ext b p; exact add_mul _ _ _
  zero_mul _ := by ext b p; exact zero_mul _
  mul_zero _ := by ext b p; exact mul_zero _
  mul_assoc _ _ _ := by ext b p; exact mul_assoc _ _ _
  one := 1
  one_mul _ := by ext b p; exact one_mul _
  mul_one _ := by ext b p; exact mul_one _
  natCast n := ⟨fun _ _ => (n : ℝ), fun _ => contDiff_const, fun _ _ => rfl⟩
  natCast_zero := by ext b p; simp
  natCast_succ n := by ext b p; dsimp; exact Nat.cast_succ n
  intCast n := ⟨fun _ _ => (n : ℝ), fun _ => contDiff_const, fun _ _ => rfl⟩
  intCast_ofNat n := by ext b p; rfl
  intCast_negSucc n := by
    ext b p
    change (((Int.negSucc n : ℤ) : ℝ)) = -(((n + 1 : ℕ) : ℝ))
    rw [Int.cast_negSucc]
  mul_comm _ _ := by ext b p; exact mul_comm _ _

instance : Module ℝ SmoothSphereFn where
  one_smul _ := by ext b p; exact one_mul _
  mul_smul _ _ _ := by ext b p; exact mul_assoc _ _ _
  smul_zero _ := by ext b p; exact mul_zero _
  smul_add _ _ _ := by ext b p; exact mul_add _ _ _
  add_smul _ _ _ := by ext b p; exact add_mul _ _ _
  zero_smul _ := by ext b p; exact zero_mul _

/-- Constant function `c` on `S²`. -/
def const (c : ℝ) : SmoothSphereFn := c • (1 : SmoothSphereFn)

@[simp] lemma const_chart (c : ℝ) (b : Bool) (p : Pt2) :
    (const c).chart b p = c := by simp [const]

/-- Half-turn involution `R_π : (X, Y) ↦ (-X, -Y)` on `SmoothSphereFn`. -/
def halfTurnLinear : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun f :=
    ⟨fun b p => f.chart b (halfTurn2 p),
     fun b => (f.smooth b).comp (contDiff_fst.neg.prodMk contDiff_snd.neg),
     fun p hp => by
       have hp' : normSq2 (halfTurn2 p) ≠ 0 := by
         simpa [normSq2, halfTurn2] using hp
       rw [← stereoTransition2_halfTurn2 p]
       exact f.transition (halfTurn2 p) hp'⟩
  map_add' _ _ := by ext b p; rfl
  map_smul' _ _ := by ext b p; rfl

@[simp] lemma halfTurnLinear_chart (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (halfTurnLinear f).chart b p = f.chart b (halfTurn2 p) := rfl

@[simp] lemma halfTurnLinear_involutive (f : SmoothSphereFn) :
    halfTurnLinear (halfTurnLinear f) = f := by
  ext b ⟨x, y⟩; simp [halfTurn2]

/-- Canonical extension of a two-chart `C^∞` function defined on `stereoDisk2 4` (`X² + Y² < 4`)
and compatible across the overlap `{1/4 < X² + Y² < 4}` to a global `SmoothSphereFn` agreeing with
the input on all of `stereoDisk2 4`. -/
def ofDiskSmooth (f : Bool → Pt2 → ℝ)
    (hf_smooth : ∀ b : Bool, ContDiffOn ℝ smoothOrder (f b) (stereoDisk2 4))
    (_hf_trans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      f false (stereoTransition2 p) = f true p) :
    SmoothSphereFn where
  chart b p :=
    psiStereo2 p * f b p +
      (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p))
  smooth b := by
    have hcont_norm : Continuous normSq2 := differentiable_normSq2.continuous
    have hopen4 : IsOpen (stereoDisk2 4) := isOpen_lt hcont_norm continuous_const
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hp₀ : normSq2 p₀ < 3
    · by_cases hp_in : normSq2 p₀ < 1 / 2
      · have hopen2 : IsOpen (stereoDisk2 (1 / 2)) := isOpen_lt hcont_norm continuous_const
        have hev :
            (fun p : Pt2 =>
              psiStereo2 p * f b p +
                (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p)))
              =ᶠ[𝓝 p₀] f b := by
          filter_upwards [hopen2.mem_nhds hp_in] with p hp
          have hpsi : psiStereo2 p = 1 := psiStereo2_eq_one_of_le (le_of_lt hp)
          simp [hpsi]
        have hf_at : ContDiffAt ℝ smoothOrder (f b) p₀ :=
          (hf_smooth b).contDiffAt (hopen4.mem_nhds (by linarith : normSq2 p₀ < 4))
        exact hf_at.congr_of_eventuallyEq hev
      · have hgt : (1 / 3 : ℝ) < normSq2 p₀ := by linarith [not_lt.mp hp_in]
        have hopen_ann : IsOpen annulusPt2 :=
          (isOpen_lt continuous_const hcont_norm).inter (isOpen_lt hcont_norm continuous_const)
        have hev :
            (fun p : Pt2 =>
              psiStereo2 p * f b p +
                (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p)))
              =ᶠ[𝓝 p₀]
            (fun p : Pt2 =>
              psiStereo2 p * f b p + (1 - psiStereo2 p) * f (!b) (stereoTransition2 p)) := by
          filter_upwards [hopen_ann.mem_nhds ⟨hgt, hp₀⟩] with p hp
          have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
          simp [hne]
        have hfb_at : ContDiffAt ℝ smoothOrder (f b) p₀ :=
          (hf_smooth b).contDiffAt (hopen4.mem_nhds (by linarith : normSq2 p₀ < 4))
        have hτ_mem : stereoTransition2 p₀ ∈ stereoDisk2 4 := by
          change normSq2 (stereoTransition2 p₀) < 4
          have hne₀ : normSq2 p₀ ≠ 0 := ne_of_gt (by linarith)
          rw [normSq2_stereoTransition2 hne₀, div_lt_iff₀ (by linarith : 0 < normSq2 p₀)]
          linarith
        have hτ_at : ContDiffAt ℝ smoothOrder stereoTransition2 p₀ :=
          (contDiffOn_stereoTransition2 (s := annulusPt2)
            (fun q hq => ne_of_gt (by linarith [hq.1]))).contDiffAt
            (hopen_ann.mem_nhds ⟨hgt, hp₀⟩)
        have hf_opp_at : ContDiffAt ℝ smoothOrder (fun p => f (!b) (stereoTransition2 p)) p₀ :=
          ((hf_smooth (!b)).contDiffAt (hopen4.mem_nhds hτ_mem)).comp p₀ hτ_at
        exact ((contDiff_psiStereo2.contDiffAt.mul hfb_at).add
          ((contDiff_const.sub contDiff_psiStereo2).contDiffAt.mul hf_opp_at)).congr_of_eventuallyEq hev
    · have hge : (5 / 2 : ℝ) < normSq2 p₀ := by linarith [not_lt.mp hp₀]
      have hopen_ext : IsOpen {p : Pt2 | (5 / 2 : ℝ) < normSq2 p} :=
        isOpen_lt continuous_const hcont_norm
      have hev :
          (fun p : Pt2 =>
            psiStereo2 p * f b p +
              (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else f (!b) (stereoTransition2 p)))
            =ᶠ[𝓝 p₀] (fun p : Pt2 => f (!b) (stereoTransition2 p)) := by
        filter_upwards [hopen_ext.mem_nhds hge] with p hp
        have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [show (5 / 2 : ℝ) < normSq2 p from hp])
        have hpsi : psiStereo2 p = 0 :=
          psiStereo2_eq_zero_of_ge (by linarith [show (5 / 2 : ℝ) < normSq2 p from hp])
        simp [hpsi, hne]
      have hτ_mem : stereoTransition2 p₀ ∈ stereoDisk2 4 := by
        change normSq2 (stereoTransition2 p₀) < 4
        have hne₀ : normSq2 p₀ ≠ 0 := ne_of_gt (by linarith)
        rw [normSq2_stereoTransition2 hne₀, div_lt_iff₀ (by linarith : 0 < normSq2 p₀)]
        linarith
      have hτ_at : ContDiffAt ℝ smoothOrder stereoTransition2 p₀ :=
        (contDiffOn_stereoTransition2 (s := {p : Pt2 | (5 / 2 : ℝ) < normSq2 p})
          (fun q hq => ne_of_gt (by linarith [show (5 / 2 : ℝ) < normSq2 q from hq]))).contDiffAt
          (hopen_ext.mem_nhds hge)
      have hf_opp_at : ContDiffAt ℝ smoothOrder (fun p => f (!b) (stereoTransition2 p)) p₀ :=
        ((hf_smooth (!b)).contDiffAt (hopen4.mem_nhds hτ_mem)).comp p₀ hτ_at
      exact hf_opp_at.congr_of_eventuallyEq hev
  transition p hp := by
    have hτ_ne : normSq2 (stereoTransition2 p) ≠ 0 := by
      rw [normSq2_stereoTransition2 hp]; exact one_div_ne_zero hp
    have hpart : psiStereo2 (stereoTransition2 p) = 1 - psiStereo2 p := by
      linarith [psiStereo2_partition hp]
    simp [hp, hτ_ne, stereoTransition2_involutive hp, hpart]
    ring

lemma ofDiskSmooth_eq_on_disk4 (f : Bool → Pt2 → ℝ)
    (hf_smooth : ∀ b : Bool, ContDiffOn ℝ smoothOrder (f b) (stereoDisk2 4))
    (hf_trans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      f false (stereoTransition2 p) = f true p)
    (b : Bool) {p : Pt2} (hp : normSq2 p < 4) :
    (ofDiskSmooth f hf_smooth hf_trans).chart b p = f b p := by
  dsimp [ofDiskSmooth]
  by_cases hle : normSq2 p ≤ 1 / 2
  · rw [psiStereo2_eq_one_of_le hle]; ring
  · have hgt : (1 / 4 : ℝ) < normSq2 p := by linarith [not_le.mp hle]
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hne)]
    have htr : f (!b) (stereoTransition2 p) = f b p := by
      cases b
      · have hτ_gt : (1 / 4 : ℝ) < normSq2 (stereoTransition2 p) := by
          rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith : 0 < normSq2 p)]; linarith
        have hτ_lt : normSq2 (stereoTransition2 p) < 4 := by
          rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]; linarith
        have h1 := hf_trans (stereoTransition2 p) hτ_gt hτ_lt
        rw [stereoTransition2_involutive hne] at h1
        exact h1.symm
      · exact hf_trans p hgt hp
    rw [htr]; ring

/-- Unit-sphere Cartesian coordinate functions `ω_0 = 2X/p`, `ω_1 = 2Y/p`,
`ω_2 = poleSign b * (1 - X² - Y²)/p` as elements of `SmoothSphereFn`. -/
def sphereOmega (i : Fin 3) : SmoothSphereFn where
  chart b p :=
    match i with
    | 0 => 2 * p.1 / (1 + normSq2 p)
    | 1 => 2 * p.2 / (1 + normSq2 p)
    | 2 => poleSign b * (1 - normSq2 p) / (1 + normSq2 p)
  smooth b := by
    have hnorm : ContDiff ℝ smoothOrder normSq2 :=
      (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
    have hden : ContDiff ℝ smoothOrder (fun p : Pt2 => 1 + normSq2 p) :=
      contDiff_const.add hnorm
    fin_cases i
    · exact (contDiff_const.mul contDiff_fst).div hden one_add_normSq2_ne_zero
    · exact (contDiff_const.mul contDiff_snd).div hden one_add_normSq2_ne_zero
    · exact (contDiff_const.mul (contDiff_const.sub hnorm)).div hden one_add_normSq2_ne_zero
  transition p hp := by
    have hd1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have hd2 : 1 + normSq2 (stereoTransition2 p) ≠ 0 := one_add_normSq2_ne_zero _
    fin_cases i
    · dsimp
      rw [normSq2_stereoTransition2 hp] at hd2 ⊢
      unfold stereoTransition2; dsimp
      rw [div_eq_div_iff hd2 hd1]
      calc 2 * (p.1 / normSq2 p) * (1 + normSq2 p)
          = 2 * ((p.1 / normSq2 p) * normSq2 p) + 2 * p.1 * (1 / normSq2 p) := by ring
        _ = 2 * p.1 + 2 * p.1 * (1 / normSq2 p) := by rw [div_mul_cancel₀ _ hp]
        _ = 2 * p.1 * (1 + 1 / normSq2 p) := by ring
    · dsimp
      rw [normSq2_stereoTransition2 hp] at hd2 ⊢
      unfold stereoTransition2; dsimp
      rw [div_eq_div_iff hd2 hd1]
      calc 2 * (p.2 / normSq2 p) * (1 + normSq2 p)
          = 2 * ((p.2 / normSq2 p) * normSq2 p) + 2 * p.2 * (1 / normSq2 p) := by ring
        _ = 2 * p.2 + 2 * p.2 * (1 / normSq2 p) := by rw [div_mul_cancel₀ _ hp]
        _ = 2 * p.2 * (1 + 1 / normSq2 p) := by ring
    · dsimp [poleSign]
      rw [normSq2_stereoTransition2 hp] at hd2 ⊢
      rw [div_eq_div_iff hd2 hd1]
      calc -1 * (1 - 1 / normSq2 p) * (1 + normSq2 p)
          = -1 - normSq2 p + 1 / normSq2 p + (1 / normSq2 p) * normSq2 p := by ring
        _ = 1 / normSq2 p - normSq2 p := by rw [one_div_mul_cancel hp]; ring
        _ = 1 - normSq2 p + 1 / normSq2 p - normSq2 p * (1 / normSq2 p) := by
            rw [mul_one_div_cancel hp]; ring
        _ = 1 * (1 - normSq2 p) * (1 + 1 / normSq2 p) := by ring

lemma sphereOmega_sum_sq :
    (sphereOmega 0) * (sphereOmega 0) +
    (sphereOmega 1) * (sphereOmega 1) +
    (sphereOmega 2) * (sphereOmega 2) = 1 := by
  ext b p
  have hd : (1 + normSq2 p) * (1 + normSq2 p) ≠ 0 :=
    mul_ne_zero (one_add_normSq2_ne_zero p) (one_add_normSq2_ne_zero p)
  cases b <;>
    (dsimp [add_chart, mul_chart, one_chart, sphereOmega, poleSign]
     rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
         div_eq_one_iff_eq hd]
     unfold normSq2; ring)

end SmoothSphereFn

/-! #### `SO(3)` Killing Vector Fields `L₁, L₂, L₃` and Casimir Algebra -/

/-- `X`-component of the `j`-th `SO(3)` Killing vector field `L_j` (`j ∈ Fin 3`) in chart `b`. -/
def killVecX (b : Bool) (j : Fin 3) (p : Pt2) : ℝ :=
  match j with
  | 0 => -(poleSign b) * p.1 * p.2
  | 1 => poleSign b * (p.1 ^ 2 - p.2 ^ 2 + 1) / 2
  | 2 => -p.2

/-- `Y`-component of the `j`-th `SO(3)` Killing vector field `L_j` (`j ∈ Fin 3`) in chart `b`. -/
def killVecY (b : Bool) (j : Fin 3) (p : Pt2) : ℝ :=
  match j with
  | 0 => poleSign b * (p.1 ^ 2 - p.2 ^ 2 - 1) / 2
  | 1 => poleSign b * p.1 * p.2
  | 2 => p.1

lemma contDiff_killVecX (b : Bool) (j : Fin 3) : ContDiff ℝ smoothOrder (killVecX b j) := by
  fin_cases j
  · exact (contDiff_const.mul contDiff_fst).mul contDiff_snd
  · exact (contDiff_const.mul (((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).add contDiff_const)).div_const 2
  · exact contDiff_snd.neg

lemma contDiff_killVecY (b : Bool) (j : Fin 3) : ContDiff ℝ smoothOrder (killVecY b j) := by
  fin_cases j
  · exact (contDiff_const.mul (((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).sub contDiff_const)).div_const 2
  · exact (contDiff_const.mul contDiff_fst).mul contDiff_snd
  · exact contDiff_fst

/-- Exact pushforward invariance `(Dτ_p)(L_{j, true}(p)) = L_{j, false}(τ(p))` on `Pt2 \ {0}`. -/
lemma stereoTransition2CLM_killVec (j : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0) :
    stereoTransition2CLM p (killVecX true j p, killVecY true j p) =
      (killVecX false j (stereoTransition2 p), killVecY false j (stereoTransition2 p)) := by
  have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  fin_cases j <;>
    (ext <;>
      (simp [stereoTransition2CLM, stereoTransition2, mat2CLM, killVecX, killVecY, poleSign]
       apply eq_of_sub_eq_zero
       field_simp [hp, hp2]
       unfold normSq2; ring))

lemma pderiv_killVec (b : Bool) (p : Pt2) :
    pderivX (killVecX b 0) p = -(poleSign b) * p.2 ∧
    pderivY (killVecX b 0) p = -(poleSign b) * p.1 ∧
    pderivX (killVecY b 0) p = poleSign b * p.1 ∧
    pderivY (killVecY b 0) p = -(poleSign b) * p.2 ∧
    pderivX (killVecX b 1) p = poleSign b * p.1 ∧
    pderivY (killVecX b 1) p = -(poleSign b) * p.2 ∧
    pderivX (killVecY b 1) p = poleSign b * p.2 ∧
    pderivY (killVecY b 1) p = poleSign b * p.1 ∧
    pderivX (killVecX b 2) p = 0 ∧
    pderivY (killVecX b 2) p = -1 ∧
    pderivX (killVecY b 2) p = 1 ∧
    pderivY (killVecY b 2) p = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecX b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecX, mul_assoc] using
        ((hasDerivAt_id p.1).const_mul (-(poleSign b))).mul_const p.2)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecX b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecX] using (hasDerivAt_id p.2).const_mul (-(poleSign b) * p.1))
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecY b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (t ^ 2 - p.2 ^ 2 - 1) / 2)
            (poleSign b * p.1) p.1 := by
          convert (((((hasDerivAt_pow 2 p.1).sub (hasDerivAt_const p.1 (p.2 ^ 2))).sub
            (hasDerivAt_const p.1 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecY b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (p.1 ^ 2 - t ^ 2 - 1) / 2)
            (-(poleSign b) * p.2) p.2 := by
          convert (((((hasDerivAt_const p.2 (p.1 ^ 2)).sub (hasDerivAt_pow 2 p.2)).sub
            (hasDerivAt_const p.2 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecX b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (t ^ 2 - p.2 ^ 2 + 1) / 2)
            (poleSign b * p.1) p.1 := by
          convert (((((hasDerivAt_pow 2 p.1).sub (hasDerivAt_const p.1 (p.2 ^ 2))).add
            (hasDerivAt_const p.1 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecX b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (p.1 ^ 2 - t ^ 2 + 1) / 2)
            (-(poleSign b) * p.2) p.2 := by
          convert (((((hasDerivAt_const p.2 (p.1 ^ 2)).sub (hasDerivAt_pow 2 p.2)).add
            (hasDerivAt_const p.2 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecY b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecY, mul_assoc] using
        ((hasDerivAt_id p.1).const_mul (poleSign b)).mul_const p.2)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecY b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecY] using (hasDerivAt_id p.2).const_mul (poleSign b * p.1))
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecX b 2).differentiable (by simp [smoothOrder]) p)).unique
      (hasDerivAt_const p.1 (-p.2))
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecX b 2).differentiable (by simp [smoothOrder]) p)).unique
      ((hasDerivAt_id' p.2).neg)
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecY b 2).differentiable (by simp [smoothOrder]) p)).unique
      (hasDerivAt_id' p.1)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecY b 2).differentiable (by simp [smoothOrder]) p)).unique
      (hasDerivAt_const p.2 p.1)

/-- Exact divergence-free identity `∂_X((4 / p²) L_j^X) + ∂_Y((4 / p²) L_j^Y) = 0` for the round
`S²` area density `4 / (1 + X² + Y²)²`. -/
lemma div_roundWeight_killVec_eq_zero (b : Bool) (j : Fin 3) (p : Pt2) :
    pderivX (fun q => (4 / (1 + normSq2 q) ^ 2) * killVecX b j q) p +
      pderivY (fun q => (4 / (1 + normSq2 q) ^ 2) * killVecY b j q) p = 0 := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hd4 : ((1 + normSq2 p) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hd)
  have h1_diff : DifferentiableAt ℝ (fun q : Pt2 => 1 + normSq2 q) p :=
    (differentiableAt_const (1 : ℝ)).fun_add (differentiable_normSq2 p)
  have hden_diff : DifferentiableAt ℝ (fun q : Pt2 => (1 + normSq2 q) ^ 2) p :=
    h1_diff.pow 2
  have hw_diff : DifferentiableAt ℝ (fun q : Pt2 => 4 / (1 + normSq2 q) ^ 2) p :=
    differentiableAt_div_pt2 (differentiableAt_const (4 : ℝ)) hden_diff (pow_ne_zero 2 hd)
  have hwX : pderivX (fun q => 4 / (1 + normSq2 q) ^ 2) p =
      (-16 * p.1 * (1 + normSq2 p)) / ((1 + normSq2 p) ^ 2) ^ 2 := by
    rw [pderivX_div (differentiableAt_const _) hden_diff (pow_ne_zero 2 hd)]
    have hsqX : pderivX (fun q => (1 + normSq2 q) ^ 2) p = 2 * (1 + normSq2 p) * (2 * p.1) := by
      have hrew : (fun q : Pt2 => (1 + normSq2 q) ^ 2) =
          fun q => (1 + normSq2 q) * (1 + normSq2 q) := by ext q; ring
      rw [hrew, pderivX_mul h1_diff h1_diff,
        pderivX_add (differentiableAt_const _) (differentiable_normSq2 p)]
      simp; ring
    rw [hsqX, pderivX_const]; ring
  have hwY : pderivY (fun q => 4 / (1 + normSq2 q) ^ 2) p =
      (-16 * p.2 * (1 + normSq2 p)) / ((1 + normSq2 p) ^ 2) ^ 2 := by
    rw [pderivY_div (differentiableAt_const _) hden_diff (pow_ne_zero 2 hd)]
    have hsqY : pderivY (fun q => (1 + normSq2 q) ^ 2) p = 2 * (1 + normSq2 p) * (2 * p.2) := by
      have hrew : (fun q : Pt2 => (1 + normSq2 q) ^ 2) =
          fun q => (1 + normSq2 q) * (1 + normSq2 q) := by ext q; ring
      rw [hrew, pderivY_mul h1_diff h1_diff,
        pderivY_add (differentiableAt_const _) (differentiable_normSq2 p)]
      simp; ring
    rw [hsqY, pderivY_const]; ring
  rw [pderivX_mul hw_diff ((contDiff_killVecX b j).differentiable (by simp [smoothOrder]) p),
      pderivY_mul hw_diff ((contDiff_killVecY b j).differentiable (by simp [smoothOrder]) p),
      hwX, hwY]
  obtain ⟨d0xx, _, _, d0yy, d1xx, _, _, d1yy, d2xx, _, _, d2yy⟩ := pderiv_killVec b p
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · rw [d0xx, d0yy]
    dsimp [killVecX, killVecY]
    apply eq_of_sub_eq_zero; field_simp [hd, hd4]; unfold normSq2; ring
  · rw [d1xx, d1yy]
    dsimp [killVecX, killVecY]
    apply eq_of_sub_eq_zero; field_simp [hd, hd4]; unfold normSq2; ring
  · rw [d2xx, d2yy]
    dsimp [killVecX, killVecY]
    apply eq_of_sub_eq_zero; field_simp [hd, hd4]; unfold normSq2; ring

/-- Chart-level action `(L_{j, b} g)(p) = L_{j, b}^X(p) ∂_X g(p) + L_{j, b}^Y(p) ∂_Y g(p)`. -/
def killChart (b : Bool) (j : Fin 3) (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  killVecX b j p * pderivX g p + killVecY b j p * pderivY g p

lemma killChart_eq_fderiv (b : Bool) (j : Fin 3) (g : Pt2 → ℝ) (p : Pt2) :
    killChart b j g p = fderiv ℝ g p (killVecX b j p, killVecY b j p) := by
  rw [fderiv_pt2_apply, killChart]

/-- Global `SO(3)` Killing derivation `L_j : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn` (`j ∈ Fin 3`). -/
def killL (j : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun f :=
    { chart := fun b => killChart b j (f.chart b)
      smooth := fun b =>
        ((contDiff_killVecX b j).mul (contDiff_smooth_pderivX (f.smooth b))).add
          ((contDiff_killVecY b j).mul (contDiff_smooth_pderivY (f.smooth b)))
      transition := fun p hp => by
        rw [killChart_eq_fderiv, killChart_eq_fderiv]
        have hopen : IsOpen {q : Pt2 | normSq2 q ≠ 0} :=
          isOpen_compl_singleton.preimage differentiable_normSq2.continuous
        have hev : f.chart true =ᶠ[𝓝 p] (fun q => f.chart false (stereoTransition2 q)) := by
          filter_upwards [hopen.mem_nhds hp] with q hq
          exact (f.transition q hq).symm
        have hfd : fderiv ℝ (f.chart true) p =
            fderiv ℝ (fun q => f.chart false (stereoTransition2 q)) p :=
          Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev
        rw [hfd]
        have hcomp :
            HasFDerivAt (fun q => f.chart false (stereoTransition2 q))
              ((fderiv ℝ (f.chart false) (stereoTransition2 p)).comp
                (stereoTransition2CLM p)) p :=
          ((f.differentiable_chart false (stereoTransition2 p)).hasFDerivAt).comp p
            (hasFDerivAt_stereoTransition2 hp)
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, stereoTransition2CLM_killVec j hp] }
  map_add' f g := by
    ext b p
    dsimp [killChart]
    have hadd_eq : (f + g).chart b = fun q => f.chart b q + g.chart b q := rfl
    rw [hadd_eq, pderivX_add (f.differentiable_chart b p) (g.differentiable_chart b p),
        pderivY_add (f.differentiable_chart b p) (g.differentiable_chart b p)]
    ring
  map_smul' c f := by
    ext b p
    dsimp [killChart]
    have hsmul_eq : (c • f).chart b = fun q => (fun _ => c) q * f.chart b q := rfl
    rw [hsmul_eq, pderivX_mul (differentiableAt_const c) (f.differentiable_chart b p),
        pderivY_mul (differentiableAt_const c) (f.differentiable_chart b p),
        pderivX_const, pderivY_const]
    ring

@[simp] lemma killL_chart (j : Fin 3) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (killL j f).chart b p = killChart b j (f.chart b) p := rfl

lemma killL_mul (j : Fin 3) (f g : SmoothSphereFn) :
    killL j (f * g) = (killL j f) * g + f * (killL j g) := by
  ext b p
  simp only [killL_chart, SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart, killChart]
  have hmul_eq : (f * g).chart b = fun q => f.chart b q * g.chart b q := rfl
  rw [hmul_eq, pderivX_mul (f.differentiable_chart b p) (g.differentiable_chart b p),
      pderivY_mul (f.differentiable_chart b p) (g.differentiable_chart b p)]
  ring

@[simp] lemma killL_one (j : Fin 3) : killL j (1 : SmoothSphereFn) = 0 := by
  ext b p
  have hone : (1 : SmoothSphereFn).chart b = fun _ => (1 : ℝ) := rfl
  simp [killChart, hone]

@[simp] lemma killL_const (j : Fin 3) (c : ℝ) : killL j (SmoothSphereFn.const c) = 0 := by
  simp [SmoothSphereFn.const, map_smul]

/-- Inversion of planar partial derivatives `(∂_X, ∂_Y)` in terms of `L₁, L₂, L₃`:
`∑_j L_{j, b}^X (L_j f)_b = (1 + X² + Y²)² / 4 * ∂_X f_b` and
`∑_j L_{j, b}^Y (L_j f)_b = (1 + X² + Y²)² / 4 * ∂_Y f_b`. -/
lemma sum_killVec_mul_killL (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (∑ j : Fin 3, killVecX b j p * (killL j f).chart b p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivX (f.chart b) p) ∧
    (∑ j : Fin 3, killVecY b j p * (killL j f).chart b p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivY (f.chart b) p) := by
  cases b <;>
    (simp only [Fin.sum_univ_three, killL_chart]
     dsimp [killChart, killVecX, killVecY, poleSign, normSq2]
     constructor <;> ring)

/-- Round-sphere Casimir Laplacian `Δ_γ = L₁² + L₂² + L₃²` on `SmoothSphereFn`. -/
def sphereLap : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  ∑ j : Fin 3, (killL j).comp (killL j)

@[simp] lemma sphereLap_apply (f : SmoothSphereFn) :
    sphereLap f = ∑ j : Fin 3, killL j (killL j f) := by
  simp [sphereLap]

lemma pderivX_pderivY_comm {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) (p : Pt2) :
    pderivX (pderivY g) p = pderivY (pderivX g) p := by
  have hg2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g p :=
    (hg.of_le (by simp [smoothOrder])).contDiffAt
  have hf1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
    ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp [smoothOrder])).differentiable
      (by simp [smoothOrder]) p).hasFDerivAt
  have hX : pderivX (pderivY g) p = (fderiv ℝ (fderiv ℝ g) p (1, 0)) (0, 1) := by
    have hpy : pderivY g = fun q => fderiv ℝ g q (0, 1) := rfl
    rw [hpy]; unfold pderivX
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  have hY : pderivY (pderivX g) p = (fderiv ℝ (fderiv ℝ g) p (0, 1)) (1, 0) := by
    have hpx : pderivX g = fun q => fderiv ℝ g q (1, 0) := rfl
    rw [hpx]; unfold pderivY
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  rw [hX, hY]
  exact hg2.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

/-- Exact `𝔰𝔬(3)` commutation relations `[L₀, L₁] = -L₂`, `[L₁, L₂] = -L₀`, `[L₂, L₀] = -L₁`
and conformal stereographic Laplacian identity `Δ_γ f = ((1 + X² + Y²)² / 4) (∂_X² f + ∂_Y² f)`. -/
lemma killL_comm_and_sphereLap_chart (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (killL 0 (killL 1 f) - killL 1 (killL 0 f) = -killL 2 f) ∧
    (killL 1 (killL 2 f) - killL 2 (killL 1 f) = -killL 0 f) ∧
    (killL 2 (killL 0 f) - killL 0 (killL 2 f) = -killL 1 f) ∧
    (sphereLap f).chart b p =
      ((1 + normSq2 p) ^ 2 / 4) *
        (pderivX (pderivX (f.chart b)) p + pderivY (pderivY (f.chart b)) p) := by
  have dp_kill : ∀ (c : Bool) (j : Fin 3) (h : Pt2 → ℝ),
      ContDiff ℝ smoothOrder h →
      ∀ q : Pt2,
        pderivX (killChart c j h) q =
          pderivX (killVecX c j) q * pderivX h q + killVecX c j q * pderivX (pderivX h) q +
          pderivX (killVecY c j) q * pderivY h q + killVecY c j q * pderivX (pderivY h) q ∧
        pderivY (killChart c j h) q =
          pderivY (killVecX c j) q * pderivX h q + killVecX c j q * pderivY (pderivX h) q +
          pderivY (killVecY c j) q * pderivY h q + killVecY c j q * pderivY (pderivY h) q := by
    intro c j h hh q
    have hdx : Differentiable ℝ (pderivX h) :=
      (contDiff_smooth_pderivX hh).differentiable (by simp [smoothOrder])
    have hdy : Differentiable ℝ (pderivY h) :=
      (contDiff_smooth_pderivY hh).differentiable (by simp [smoothOrder])
    have hLX : Differentiable ℝ (killVecX c j) :=
      (contDiff_killVecX c j).differentiable (by simp [smoothOrder])
    have hLY : Differentiable ℝ (killVecY c j) :=
      (contDiff_killVecY c j).differentiable (by simp [smoothOrder])
    have hrew : killChart c j h =
        fun r => killVecX c j r * pderivX h r + killVecY c j r * pderivY h r := rfl
    constructor
    · rw [hrew, pderivX_add ((hLX q).fun_mul (hdx q)) ((hLY q).fun_mul (hdy q)),
          pderivX_mul (hLX q) (hdx q), pderivX_mul (hLY q) (hdy q)]
      ring
    · rw [hrew, pderivY_add ((hLX q).fun_mul (hdx q)) ((hLY q).fun_mul (hdy q)),
          pderivY_mul (hLX q) (hdx q), pderivY_mul (hLY q) (hdy q)]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext c q
    obtain ⟨h1x, h1y⟩ := dp_kill c 1 (f.chart c) (f.smooth c) q
    obtain ⟨h0x, h0y⟩ := dp_kill c 0 (f.chart c) (f.smooth c) q
    obtain ⟨d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, _, _, _, _⟩ := pderiv_killVec c q
    have hsym := pderivX_pderivY_comm (f.smooth c) q
    have hc1 : ((killL 1) f).chart c = killChart c 1 (f.chart c) := rfl
    have hc0 : ((killL 0) f).chart c = killChart c 0 (f.chart c) := rfl
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart, killL_chart, killChart]
    rw [hc1, hc0, h1x, h1y, h0x, h0y, d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, hsym]
    cases c <;> (dsimp [killVecX, killVecY, poleSign]; ring)
  · ext c q
    obtain ⟨h2x, h2y⟩ := dp_kill c 2 (f.chart c) (f.smooth c) q
    obtain ⟨h1x, h1y⟩ := dp_kill c 1 (f.chart c) (f.smooth c) q
    obtain ⟨_, _, _, _, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy⟩ := pderiv_killVec c q
    have hsym := pderivX_pderivY_comm (f.smooth c) q
    have hc2 : ((killL 2) f).chart c = killChart c 2 (f.chart c) := rfl
    have hc1 : ((killL 1) f).chart c = killChart c 1 (f.chart c) := rfl
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart, killL_chart, killChart]
    rw [hc2, hc1, h2x, h2y, h1x, h1y, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy, hsym]
    cases c <;> (dsimp [killVecX, killVecY, poleSign]; ring)
  · ext c q
    obtain ⟨h0x, h0y⟩ := dp_kill c 0 (f.chart c) (f.smooth c) q
    obtain ⟨h2x, h2y⟩ := dp_kill c 2 (f.chart c) (f.smooth c) q
    obtain ⟨d0xx, d0xy, d0yx, d0yy, _, _, _, _, d2xx, d2xy, d2yx, d2yy⟩ := pderiv_killVec c q
    have hsym := pderivX_pderivY_comm (f.smooth c) q
    have hc0 : ((killL 0) f).chart c = killChart c 0 (f.chart c) := rfl
    have hc2 : ((killL 2) f).chart c = killChart c 2 (f.chart c) := rfl
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart, killL_chart, killChart]
    rw [hc0, hc2, h0x, h0y, h2x, h2y, d0xx, d0xy, d0yx, d0yy, d2xx, d2xy, d2yx, d2yy, hsym]
    cases c <;> (dsimp [killVecX, killVecY, poleSign]; ring)
  · obtain ⟨h0x, h0y⟩ := dp_kill b 0 (f.chart b) (f.smooth b) p
    obtain ⟨h1x, h1y⟩ := dp_kill b 1 (f.chart b) (f.smooth b) p
    obtain ⟨h2x, h2y⟩ := dp_kill b 2 (f.chart b) (f.smooth b) p
    obtain ⟨d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy⟩ :=
      pderiv_killVec b p
    have hsym := pderivX_pderivY_comm (f.smooth b) p
    have hc0 : ((killL 0) f).chart b = killChart b 0 (f.chart b) := rfl
    have hc1 : ((killL 1) f).chart b = killChart b 1 (f.chart b) := rfl
    have hc2 : ((killL 2) f).chart b = killChart b 2 (f.chart b) := rfl
    simp only [sphereLap_apply, Fin.sum_univ_three, SmoothSphereFn.add_chart,
      killL_chart, killChart]
    rw [hc0, hc1, hc2, h0x, h0y, h1x, h1y, h2x, h2y,
        d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy, hsym]
    cases b <;> (dsimp [killVecX, killVecY, poleSign, normSq2]; ring)

lemma killL_comm_01 (f : SmoothSphereFn) :
    killL 0 (killL 1 f) - killL 1 (killL 0 f) = -killL 2 f :=
  (killL_comm_and_sphereLap_chart f true (0, 0)).1

lemma killL_comm_12 (f : SmoothSphereFn) :
    killL 1 (killL 2 f) - killL 2 (killL 1 f) = -killL 0 f :=
  (killL_comm_and_sphereLap_chart f true (0, 0)).2.1

lemma killL_comm_20 (f : SmoothSphereFn) :
    killL 2 (killL 0 f) - killL 0 (killL 2 f) = -killL 1 f :=
  (killL_comm_and_sphereLap_chart f true (0, 0)).2.2.1

/-- **Casimir Commutation Identity `[L_i, Δ_γ] = 0`**:
Every `SO(3)` generator `killL i` commutes identically with `sphereLap = L₀² + L₁² + L₂²`. -/
theorem killL_sphereLap_comm (i : Fin 3) (f : SmoothSphereFn) :
    killL i (sphereLap f) = sphereLap (killL i f) := by
  simp only [sphereLap_apply, Fin.sum_univ_three, map_add]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have c1 : killL 0 (killL 1 (killL 1 f)) =
        killL 1 (killL 1 (killL 0 f)) - killL 2 (killL 1 f) - killL 1 (killL 2 f) := by
      have h1 := killL_comm_01 (killL 1 f)
      have h2 := congrArg (killL 1) (killL_comm_01 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    have c2 : killL 0 (killL 2 (killL 2 f)) =
        killL 2 (killL 2 (killL 0 f)) + killL 1 (killL 2 f) + killL 2 (killL 1 f) := by
      have h1 := killL_comm_20 (killL 2 f)
      have h2 := congrArg (killL 2) (killL_comm_20 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    rw [c1, c2]; abel
  · have c0 : killL 1 (killL 0 (killL 0 f)) =
        killL 0 (killL 0 (killL 1 f)) + killL 2 (killL 0 f) + killL 0 (killL 2 f) := by
      have h1 := killL_comm_01 (killL 0 f)
      have h2 := congrArg (killL 0) (killL_comm_01 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    have c2 : killL 1 (killL 2 (killL 2 f)) =
        killL 2 (killL 2 (killL 1 f)) - killL 0 (killL 2 f) - killL 2 (killL 0 f) := by
      have h1 := killL_comm_12 (killL 2 f)
      have h2 := congrArg (killL 2) (killL_comm_12 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    rw [c0, c2]; abel
  · have c0 : killL 2 (killL 0 (killL 0 f)) =
        killL 0 (killL 0 (killL 2 f)) - killL 1 (killL 0 f) - killL 0 (killL 1 f) := by
      have h1 := killL_comm_20 (killL 0 f)
      have h2 := congrArg (killL 0) (killL_comm_20 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    have c1 : killL 2 (killL 1 (killL 1 f)) =
        killL 1 (killL 1 (killL 2 f)) + killL 0 (killL 1 f) + killL 1 (killL 0 f) := by
      have h1 := killL_comm_12 (killL 1 f)
      have h2 := congrArg (killL 1) (killL_comm_12 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    rw [c0, c1]; abel

/-- Action of `L₀, L₁, L₂` on the Cartesian harmonics `ω₀, ω₁, ω₂` on `S² ⊂ ℝ³`. -/
lemma killL_sphereOmega :
    killL 0 (SmoothSphereFn.sphereOmega 0) = 0 ∧
    killL 0 (SmoothSphereFn.sphereOmega 1) = -SmoothSphereFn.sphereOmega 2 ∧
    killL 0 (SmoothSphereFn.sphereOmega 2) = SmoothSphereFn.sphereOmega 1 ∧
    killL 1 (SmoothSphereFn.sphereOmega 0) = SmoothSphereFn.sphereOmega 2 ∧
    killL 1 (SmoothSphereFn.sphereOmega 1) = 0 ∧
    killL 1 (SmoothSphereFn.sphereOmega 2) = -SmoothSphereFn.sphereOmega 0 ∧
    killL 2 (SmoothSphereFn.sphereOmega 0) = -SmoothSphereFn.sphereOmega 1 ∧
    killL 2 (SmoothSphereFn.sphereOmega 1) = SmoothSphereFn.sphereOmega 0 ∧
    killL 2 (SmoothSphereFn.sphereOmega 2) = 0 := by
  have hd_omega : ∀ (b : Bool) (p : Pt2),
      pderivX ((SmoothSphereFn.sphereOmega 0).chart b) p =
        (2 * (1 - p.1 ^ 2 + p.2 ^ 2)) / (1 + normSq2 p) ^ 2 ∧
      pderivY ((SmoothSphereFn.sphereOmega 0).chart b) p =
        (-4 * p.1 * p.2) / (1 + normSq2 p) ^ 2 ∧
      pderivX ((SmoothSphereFn.sphereOmega 1).chart b) p =
        (-4 * p.1 * p.2) / (1 + normSq2 p) ^ 2 ∧
      pderivY ((SmoothSphereFn.sphereOmega 1).chart b) p =
        (2 * (1 + p.1 ^ 2 - p.2 ^ 2)) / (1 + normSq2 p) ^ 2 ∧
      pderivX ((SmoothSphereFn.sphereOmega 2).chart b) p =
        (-4 * poleSign b * p.1) / (1 + normSq2 p) ^ 2 ∧
      pderivY ((SmoothSphereFn.sphereOmega 2).chart b) p =
        (-4 * poleSign b * p.2) / (1 + normSq2 p) ^ 2 := by
    intro b p
    have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have hden_diff : DifferentiableAt ℝ (fun q : Pt2 => 1 + normSq2 q) p :=
      (differentiableAt_const (1 : ℝ)).fun_add (differentiable_normSq2 p)
    have hdenX : pderivX (fun q : Pt2 => 1 + normSq2 q) p = 2 * p.1 := by
      rw [pderivX_add (differentiableAt_const 1) (differentiable_normSq2 p)]; simp
    have hdenY : pderivY (fun q : Pt2 => 1 + normSq2 q) p = 2 * p.2 := by
      rw [pderivY_add (differentiableAt_const 1) (differentiable_normSq2 p)]; simp
    have hc0 : (SmoothSphereFn.sphereOmega 0).chart b =
        fun q : Pt2 => (2 * q.1) / (1 + normSq2 q) := rfl
    have hc1 : (SmoothSphereFn.sphereOmega 1).chart b =
        fun q : Pt2 => (2 * q.2) / (1 + normSq2 q) := rfl
    have hc2 : (SmoothSphereFn.sphereOmega 2).chart b =
        fun q : Pt2 => (poleSign b * (1 - normSq2 q)) / (1 + normSq2 q) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc0, pderivX_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_fst) hden_diff hd,
          pderivX_mul (differentiableAt_const 2) differentiableAt_fst, hdenX]
      simp [normSq2]; ring
    · rw [hc0, pderivY_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_fst) hden_diff hd,
          pderivY_mul (differentiableAt_const 2) differentiableAt_fst, hdenY]
      simp [normSq2]; ring
    · rw [hc1, pderivX_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_snd) hden_diff hd,
          pderivX_mul (differentiableAt_const 2) differentiableAt_snd, hdenX]
      simp [normSq2]; ring
    · rw [hc1, pderivY_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_snd) hden_diff hd,
          pderivY_mul (differentiableAt_const 2) differentiableAt_snd, hdenY]
      simp [normSq2]; ring
    · rw [hc2, pderivX_div ((differentiableAt_const _).fun_mul
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p))) hden_diff hd,
          pderivX_mul (differentiableAt_const _)
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p)),
          pderivX_sub (differentiableAt_const 1) (differentiable_normSq2 p), hdenX]
      simp [normSq2]; ring
    · rw [hc2, pderivY_div ((differentiableAt_const _).fun_mul
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p))) hden_diff hd,
          pderivY_mul (differentiableAt_const _)
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p)),
          pderivY_sub (differentiableAt_const 1) (differentiable_normSq2 p), hdenY]
      simp [normSq2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext b p
     obtain ⟨d0x, d0y, d1x, d1y, d2x, d2y⟩ := hd_omega b p
     have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
     have hd2 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hd
     simp only [killL_chart, killChart, SmoothSphereFn.zero_chart, SmoothSphereFn.neg_chart,
       d0x, d0y, d1x, d1y, d2x, d2y]
     cases b <;>
       (dsimp [killVecX, killVecY, SmoothSphereFn.sphereOmega, poleSign]
        apply eq_of_sub_eq_zero; field_simp [hd, hd2]; unfold normSq2; ring))

/-! #### Global Round-`S²` Area Integral `sphereIntegral` and `L²(S²)` Skew-Symmetry of `L_j` -/

/-- Round-`S²` area weight `4 / (1 + X² + Y²)²`. -/
def roundAreaWeight2 (p : Pt2) : ℝ :=
  4 / (1 + normSq2 p) ^ 2

lemma contDiff_roundAreaWeight2 : ContDiff ℝ smoothOrder roundAreaWeight2 := by
  unfold roundAreaWeight2
  have hnorm : ContDiff ℝ smoothOrder normSq2 :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact contDiff_const.div ((contDiff_const.add hnorm).pow 2)
    (fun p => pow_ne_zero 2 (one_add_normSq2_ne_zero p))

lemma roundAreaWeight2_pos (p : Pt2) : 0 < roundAreaWeight2 p := by
  unfold roundAreaWeight2
  have h := one_add_normSq2_pos p
  positivity

/-- Two-chart global round-`S²` area integral `∫_{S²} f dμ_γ`. -/
def sphereIntegral (f : SmoothSphereFn) : ℝ :=
  ∑ b : Bool, ∫ p : Pt2, psiStereo2 p * f.chart b p * roundAreaWeight2 p

lemma integrable_psiStereo2_chart (f : SmoothSphereFn) (b : Bool) :
    Integrable (fun p : Pt2 => psiStereo2 p * f.chart b p * roundAreaWeight2 p) := by
  have hcont : Continuous (fun p : Pt2 => psiStereo2 p * f.chart b p * roundAreaWeight2 p) :=
    (contDiff_psiStereo2.continuous.mul (f.continuous_chart b)).mul
      contDiff_roundAreaWeight2.continuous
  refine hcont.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish_ge_two fun p hp => ?_)
  rw [psiStereo2_eq_zero_of_ge hp]; ring

/-- Linear functional `∫_{S²} (·) dμ_γ : SmoothSphereFn →ₗ[ℝ] ℝ`. -/
def sphereIntegralLM : SmoothSphereFn →ₗ[ℝ] ℝ where
  toFun := sphereIntegral
  map_add' f g := by
    unfold sphereIntegral
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrew : ∀ p : Pt2,
        psiStereo2 p * (f + g).chart b p * roundAreaWeight2 p =
        (psiStereo2 p * f.chart b p * roundAreaWeight2 p) +
        (psiStereo2 p * g.chart b p * roundAreaWeight2 p) := by
      intro p; simp [SmoothSphereFn.add_chart]; ring
    simp_rw [hrew]
    exact MeasureTheory.integral_add (integrable_psiStereo2_chart f b)
      (integrable_psiStereo2_chart g b)
  map_smul' c f := by
    unfold sphereIntegral
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrew : ∀ p : Pt2,
        psiStereo2 p * (c • f).chart b p * roundAreaWeight2 p =
        c * (psiStereo2 p * f.chart b p * roundAreaWeight2 p) := by
      intro p; simp [SmoothSphereFn.smul_chart]; ring
    simp_rw [hrew]
    exact MeasureTheory.integral_const_mul c _

@[simp] lemma sphereIntegralLM_apply (f : SmoothSphereFn) :
    sphereIntegralLM f = sphereIntegral f := rfl

lemma sphereIntegral_nonneg {f : SmoothSphereFn}
    (hf : ∀ (b : Bool) (p : Pt2), 0 ≤ f.chart b p) :
    0 ≤ sphereIntegral f := by
  unfold sphereIntegral
  refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
  exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) (hf b p))
    (le_of_lt (roundAreaWeight2_pos p))

lemma sphereIntegral_mono {f g : SmoothSphereFn}
    (hfg : ∀ (b : Bool) (p : Pt2), f.chart b p ≤ g.chart b p) :
    sphereIntegral f ≤ sphereIntegral g := by
  have h := sphereIntegral_nonneg (f := g - f) (fun b p => sub_nonneg.mpr (hfg b p))
  have hlin : sphereIntegral (g - f) = sphereIntegral g - sphereIntegral f :=
    map_sub sphereIntegralLM g f
  linarith

lemma sphereIntegral_one_pos : 0 < sphereIntegral 1 := by
  unfold sphereIntegral
  have htrue :
      0 < ∫ p : Pt2, psiStereo2 p * (1 : SmoothSphereFn).chart true p * roundAreaWeight2 p := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((contDiff_psiStereo2.continuous.mul continuous_const).mul
        contDiff_roundAreaWeight2.continuous)
      (hasCompactSupport_of_vanish_ge_two fun p hp => by
        rw [psiStereo2_eq_zero_of_ge hp]; ring)
      (fun p => mul_nonneg (mul_nonneg (psiStereo2_nonneg p) zero_le_one)
        (le_of_lt (roundAreaWeight2_pos p)))
      (x := (0, 0)) ?_
    have hpsi0 : psiStereo2 (0, 0) = 1 :=
      psiStereo2_eq_one_of_le (by simp [normSq2])
    have hw0 : 0 < roundAreaWeight2 (0, 0) := roundAreaWeight2_pos (0, 0)
    simp [hpsi0, ne_of_gt hw0]
  have hfalse :
      0 ≤ ∫ p : Pt2, psiStereo2 p * (1 : SmoothSphereFn).chart false p * roundAreaWeight2 p :=
    MeasureTheory.integral_nonneg fun p =>
      mul_nonneg (mul_nonneg (psiStereo2_nonneg p) (by simp))
        (le_of_lt (roundAreaWeight2_pos p))
  simp only [Fintype.sum_bool]
  linarith

lemma sphereIntegral_mul_self_eq_zero_iff (f : SmoothSphereFn) :
    sphereIntegral (f * f) = 0 ↔ f = 0 := by
  constructor
  · intro hzero
    unfold sphereIntegral at hzero
    simp only [Fintype.sum_bool] at hzero
    have hnn : ∀ b : Bool,
        0 ≤ ∫ p : Pt2, psiStereo2 p * (f * f).chart b p * roundAreaWeight2 p := fun b =>
      MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (mul_nonneg (psiStereo2_nonneg p)
          (by simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _))
          (le_of_lt (roundAreaWeight2_pos p))
    have h_zero_b : ∀ b : Bool,
        (∫ p : Pt2, psiStereo2 p * (f * f).chart b p * roundAreaWeight2 p) = 0 := by
      intro b; cases b <;> linarith [hnn true, hnn false]
    have h_disk : ∀ (b : Bool) (p : Pt2), normSq2 p < 2 → f.chart b p = 0 := by
      intro b p hp
      by_contra hne
      have hpos :
          0 < ∫ q : Pt2, psiStereo2 q * (f * f).chart b q * roundAreaWeight2 q := by
        refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
          ((contDiff_psiStereo2.continuous.mul ((f * f).continuous_chart b)).mul
            contDiff_roundAreaWeight2.continuous)
          (hasCompactSupport_of_vanish_ge_two fun q hq => by
            rw [psiStereo2_eq_zero_of_ge hq]; ring)
          (fun q => mul_nonneg (mul_nonneg (psiStereo2_nonneg q)
            (by simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _))
            (le_of_lt (roundAreaWeight2_pos q)))
          (x := p) ?_
        have hpsi : 0 < psiStereo2 p := psiStereo2_pos_of_lt hp
        have hsq : 0 < (f * f).chart b p := by
          simp only [SmoothSphereFn.mul_chart]; exact mul_self_pos.mpr hne
        exact ne_of_gt (mul_pos (mul_pos hpsi hsq) (roundAreaWeight2_pos p))
      linarith [h_zero_b b]
    ext b p
    by_cases hp : normSq2 p < 2
    · exact h_disk b p hp
    · have hge : 2 ≤ normSq2 p := not_lt.mp hp
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      rw [← f.transition_bool b hne]
      refine h_disk (!b) (stereoTransition2 p) ?_
      rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
  · rintro rfl
    have h0 : (0 : SmoothSphereFn) * 0 = 0 := mul_zero 0
    rw [h0]
    exact map_zero sphereIntegralLM

/-- 2D Divergence Lemma on `Pt2 = ℝ × ℝ`: for `C^∞` functions `H₁, H₂ : Pt2 → ℝ` vanishing on
`{X² + Y² ≥ 2}`, `∫ p : Pt2, (∂_X H₁(p) + ∂_Y H₂(p)) = 0`. -/
lemma integral_pderivX_add_pderivY_eq_zero {H₁ H₂ : Pt2 → ℝ}
    (hH₁_smooth : ContDiff ℝ smoothOrder H₁)
    (hH₂_smooth : ContDiff ℝ smoothOrder H₂)
    (hH₁_supp : ∀ p : Pt2, 2 ≤ normSq2 p → H₁ p = 0)
    (hH₂_supp : ∀ p : Pt2, 2 ≤ normSq2 p → H₂ p = 0) :
    (∫ p : Pt2, (pderivX H₁ p + pderivY H₂ p)) = 0 := by
  have hdX_supp : ∀ p : Pt2, 2 < normSq2 p → pderivX H₁ p = 0 := by
    intro p hp
    have hopen : IsOpen {q : Pt2 | 2 < normSq2 q} :=
      isOpen_lt continuous_const differentiable_normSq2.continuous
    have hev : H₁ =ᶠ[𝓝 p] fun _ : Pt2 => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hH₁_supp q (le_of_lt hq)
    unfold pderivX
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hdY_supp : ∀ p : Pt2, 2 < normSq2 p → pderivY H₂ p = 0 := by
    intro p hp
    have hopen : IsOpen {q : Pt2 | 2 < normSq2 q} :=
      isOpen_lt continuous_const differentiable_normSq2.continuous
    have hev : H₂ =ᶠ[𝓝 p] fun _ : Pt2 => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hH₂_supp q (le_of_lt hq)
    unfold pderivY
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hbox_cpt : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
    isCompact_Icc.prod isCompact_Icc
  have hint1 : Integrable (pderivX H₁) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (contDiff_smooth_pderivX hH₁_smooth).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox_cpt fun p hp => ?_)
    rw [Function.mem_support] at hp
    have hle : normSq2 p ≤ 2 := by
      by_contra hgt; exact hp (hdX_supp p (not_le.mp hgt))
    unfold normSq2 at hle
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
           ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  have hint2 : Integrable (pderivY H₂) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (contDiff_smooth_pderivY hH₂_smooth).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox_cpt fun p hp => ?_)
    rw [Function.mem_support] at hp
    have hle : normSq2 p ≤ 2 := by
      by_contra hgt; exact hp (hdY_supp p (not_le.mp hgt))
    unfold normSq2 at hle
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
           ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  change (∫ p : Pt2, pderivX H₁ p + pderivY H₂ p ∂(volume.prod volume)) = 0
  rw [MeasureTheory.integral_add hint1 hint2]
  have hzero1 : (∫ p : Pt2, pderivX H₁ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = 0 := by
    rw [MeasureTheory.integral_prod (pderivX H₁) hint1,
        MeasureTheory.integral_integral_swap (f := fun x y => pderivX H₁ (x, y)) hint1]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.zero_apply]
    have hcompl : ∀ x ∉ Ioc (-2 : ℝ) 2, pderivX H₁ (x, y) = 0 := by
      intro x hx
      apply hdX_supp (x, y)
      unfold normSq2; dsimp
      by_cases h1 : x ≤ -2
      · nlinarith [sq_nonneg y]
      · have h2 : 2 < x := not_le.mp fun hle => hx ⟨not_le.mp h1, hle⟩
        nlinarith [sq_nonneg y]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hdiff1 : Differentiable ℝ H₁ := hH₁_smooth.differentiable (by simp [smoothOrder])
    have hcont1 : Continuous (fun x : ℝ => pderivX H₁ (x, y)) :=
      (contDiff_smooth_pderivX hH₁_smooth).continuous.comp
        (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_pderivX (hdiff1 (x, y)))
      (hcont1.intervalIntegrable _ _)]
    rw [hH₁_supp (2, y) (by unfold normSq2; dsimp; nlinarith [sq_nonneg y]),
        hH₁_supp (-2, y) (by unfold normSq2; dsimp; nlinarith [sq_nonneg y]),
        sub_self]
  have hzero2 : (∫ p : Pt2, pderivY H₂ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = 0 := by
    rw [MeasureTheory.integral_prod (pderivY H₂) hint2]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.zero_apply]
    have hcompl : ∀ y ∉ Ioc (-2 : ℝ) 2, pderivY H₂ (x, y) = 0 := by
      intro y hy
      apply hdY_supp (x, y)
      unfold normSq2; dsimp
      by_cases h1 : y ≤ -2
      · nlinarith [sq_nonneg x]
      · have h2 : 2 < y := not_le.mp fun hle => hy ⟨not_le.mp h1, hle⟩
        nlinarith [sq_nonneg x]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hdiff2 : Differentiable ℝ H₂ := hH₂_smooth.differentiable (by simp [smoothOrder])
    have hcont2 : Continuous (fun y : ℝ => pderivY H₂ (x, y)) :=
      (contDiff_smooth_pderivY hH₂_smooth).continuous.comp
        (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_pderivY (hdiff2 (x, y)))
      (hcont2.intervalIntegrable _ _)]
    rw [hH₂_supp (x, 2) (by unfold normSq2; dsimp; nlinarith [sq_nonneg x]),
        hH₂_supp (x, -2) (by unfold normSq2; dsimp; nlinarith [sq_nonneg x]),
        sub_self]
  rw [hzero1, hzero2, add_zero]

/-- **Total-Derivative Vanishing Identity `∫_{S²} (L_j h) dμ_γ = 0`** and
**`L²(S², dμ_γ)` Skew-Symmetry `∫_{S²} (L_j f) g dμ_γ = - ∫_{S²} f (L_j g) dμ_γ`**. -/
theorem sphereIntegral_killL_eq_zero (j : Fin 3) (h : SmoothSphereFn) :
    sphereIntegral (killL j h) = 0 := by
  have hopen_ann : IsOpen annulusPt2 :=
    (isOpen_lt continuous_const differentiable_normSq2.continuous).inter
      (isOpen_lt differentiable_normSq2.continuous continuous_const)
  have hkill_psi_supp : ∀ (b : Bool), ∀ p ∉ annulusPt2, killChart b j psiStereo2 p = 0 := by
    intro b p hp_not
    by_cases hlow : normSq2 p < 1 / 2
    · have hopen_low : IsOpen (stereoDisk2 (1 / 2)) :=
        isOpen_lt differentiable_normSq2.continuous continuous_const
      have hev : psiStereo2 =ᶠ[𝓝 p] fun _ : Pt2 => (1 : ℝ) := by
        filter_upwards [hopen_low.mem_nhds hlow] with q hq
        exact psiStereo2_eq_one_of_le (le_of_lt hq)
      rw [killChart_eq_fderiv, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
    · have hge_half : (1 / 2 : ℝ) ≤ normSq2 p := not_lt.mp hlow
      have hgt13 : (1 / 3 : ℝ) < normSq2 p := by linarith
      have hge3 : 3 ≤ normSq2 p := not_lt.mp fun hlt3 => hp_not ⟨hgt13, hlt3⟩
      have hopen_hi : IsOpen {q : Pt2 | 2 < normSq2 q} :=
        isOpen_lt continuous_const differentiable_normSq2.continuous
      have hev : psiStereo2 =ᶠ[𝓝 p] fun _ : Pt2 => (0 : ℝ) := by
        filter_upwards [hopen_hi.mem_nhds (by linarith : 2 < normSq2 p)] with q hq
        exact psiStereo2_eq_zero_of_ge (le_of_lt hq)
      rw [killChart_eq_fderiv, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hchart_ibp : ∀ b : Bool,
      (∫ p : Pt2, psiStereo2 p * (killL j h).chart b p * roundAreaWeight2 p) =
      -(∫ p in annulusPt2,
          killChart b j psiStereo2 p * h.chart b p * roundAreaWeight2 p) := by
    intro b
    let H₁ : Pt2 → ℝ := fun p => psiStereo2 p * h.chart b p * (roundAreaWeight2 p * killVecX b j p)
    let H₂ : Pt2 → ℝ := fun p => psiStereo2 p * h.chart b p * (roundAreaWeight2 p * killVecY b j p)
    have hH₁_sm : ContDiff ℝ smoothOrder H₁ :=
      (contDiff_psiStereo2.mul (h.smooth b)).mul
        (contDiff_roundAreaWeight2.mul (contDiff_killVecX b j))
    have hH₂_sm : ContDiff ℝ smoothOrder H₂ :=
      (contDiff_psiStereo2.mul (h.smooth b)).mul
        (contDiff_roundAreaWeight2.mul (contDiff_killVecY b j))
    have hdiv0 : (∫ p : Pt2, (pderivX H₁ p + pderivY H₂ p)) = 0 :=
      integral_pderivX_add_pderivY_eq_zero hH₁_sm hH₂_sm
        (fun p hp => by simp [H₁, psiStereo2_eq_zero_of_ge hp])
        (fun p hp => by simp [H₂, psiStereo2_eq_zero_of_ge hp])
    have hp_ident : ∀ p : Pt2,
        pderivX H₁ p + pderivY H₂ p =
          psiStereo2 p * (killL j h).chart b p * roundAreaWeight2 p +
          killChart b j psiStereo2 p * h.chart b p * roundAreaWeight2 p := by
      intro p
      have hd_psi := contDiff_psiStereo2.differentiable (by simp [smoothOrder]) p
      have hd_h := h.differentiable_chart b p
      have hd_wX := (contDiff_roundAreaWeight2.mul (contDiff_killVecX b j)).differentiable
        (by simp [smoothOrder]) p
      have hd_wY := (contDiff_roundAreaWeight2.mul (contDiff_killVecY b j)).differentiable
        (by simp [smoothOrder]) p
      dsimp [H₁, H₂]
      rw [pderivX_mul (hd_psi.fun_mul hd_h) hd_wX, pderivX_mul hd_psi hd_h,
          pderivY_mul (hd_psi.fun_mul hd_h) hd_wY, pderivY_mul hd_psi hd_h]
      have hdiv_w := div_roundWeight_killVec_eq_zero b j p
      unfold roundAreaWeight2 at hdiv_w ⊢
      simp only [killL_chart, killChart]
      linear_combination (psiStereo2 p * h.chart b p) * hdiv_w
    simp_rw [hp_ident] at hdiv0
    have hint_kpsi :
        Integrable (fun p : Pt2 => killChart b j psiStereo2 p * h.chart b p * roundAreaWeight2 p) := by
      have hsm : ContDiff ℝ smoothOrder (fun p : Pt2 => killChart b j psiStereo2 p) :=
        ((contDiff_killVecX b j).mul (contDiff_smooth_pderivX contDiff_psiStereo2)).add
          ((contDiff_killVecY b j).mul (contDiff_smooth_pderivY contDiff_psiStereo2))
      refine ((hsm.continuous.mul (h.continuous_chart b)).mul
        contDiff_roundAreaWeight2.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2))
          fun p hp => ?_)
      rw [Function.mem_support] at hp
      have hmem : p ∈ annulusPt2 := by
        by_contra hnot
        dsimp only [Pi.mul_apply] at hp
        exact hp (by rw [hkill_psi_supp b p hnot]; ring)
      have hlt3 : normSq2 p < 3 := hmem.2
      unfold normSq2 at hlt3
      exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
             ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
    rw [MeasureTheory.integral_add (integrable_psiStereo2_chart (killL j h) b) hint_kpsi] at hdiv0
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hkill_psi_supp b p hp]; ring)]
    linarith
  unfold sphereIntegral
  simp only [Fintype.sum_bool, hchart_ibp true, hchart_ibp false]
  have hann_img : stereoTransition2 '' annulusPt2 = annulusPt2 := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
      refine ⟨?_, ?_⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.1]
    · intro hq
      have hne : normSq2 q ≠ 0 := ne_of_gt (by linarith [hq.1])
      refine ⟨stereoTransition2 q, ?_, stereoTransition2_involutive hne⟩
      refine ⟨?_, ?_⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.1]
  have hann_inj : Set.InjOn stereoTransition2 annulusPt2 := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hne₁ : normSq2 p₁ ≠ 0 := ne_of_gt (by linarith [hp₁.1])
    have hne₂ : normSq2 p₂ ≠ 0 := ne_of_gt (by linarith [hp₂.1])
    rw [← stereoTransition2_involutive hne₁, heq, stereoTransition2_involutive hne₂]
  have : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    hopen_ann.measurableSet
    (f := stereoTransition2)
    (f' := fun p => stereoTransition2CLM p)
    (fun p hp => (hasFDerivAt_stereoTransition2 (ne_of_gt (by linarith [hp.1]))).hasFDerivWithinAt)
    hann_inj
    (fun q => killChart false j psiStereo2 q * h.chart false q * roundAreaWeight2 q)
  rw [hann_img] at hjac
  change -∫ (p : Pt2) in annulusPt2,
      killChart true j psiStereo2 p * h.chart true p * roundAreaWeight2 p ∂(volume.prod volume) +
    -∫ (p : Pt2) in annulusPt2,
      killChart false j psiStereo2 p * h.chart false p * roundAreaWeight2 p ∂(volume.prod volume) = 0
  rw [hjac]
  have hcancel :
      ∀ p ∈ annulusPt2,
        |LinearMap.det (stereoTransition2CLM p).toLinearMap| •
          (killChart false j psiStereo2 (stereoTransition2 p) *
            h.chart false (stereoTransition2 p) * roundAreaWeight2 (stereoTransition2 p)) =
        -(killChart true j psiStereo2 p * h.chart true p * roundAreaWeight2 p) := by
    intro p hp
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
    rw [abs_det_stereoTransition2CLM hne, h.transition p hne, smul_eq_mul]
    have hw_trans :
        (1 / (normSq2 p) ^ 2) * roundAreaWeight2 (stereoTransition2 p) = roundAreaWeight2 p := by
      unfold roundAreaWeight2
      rw [normSq2_stereoTransition2 hne]
      have hd1 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_normSq2_ne_zero p)
      have hd2 : (1 + 1 / normSq2 p) ^ 2 ≠ 0 := by
        have hp_pos : 0 < normSq2 p := by linarith [hp.1]
        positivity
      have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp2 hd2) hd1]
      field_simp [hne]; ring
    have hpsi_anti :
        killChart false j psiStereo2 (stereoTransition2 p) = -killChart true j psiStereo2 p := by
      have hev : (fun q => psiStereo2 q + psiStereo2 (stereoTransition2 q)) =ᶠ[𝓝 p]
          fun _ : Pt2 => (1 : ℝ) := by
        filter_upwards [hopen_ann.mem_nhds hp] with q hq
        exact psiStereo2_partition (ne_of_gt (by linarith [hq.1]))
      have hd1 := (contDiff_psiStereo2.differentiable (by simp [smoothOrder]) p).hasFDerivAt
      have hd2 := ((contDiff_psiStereo2.differentiable (by simp [smoothOrder])
        (stereoTransition2 p)).hasFDerivAt).comp p (hasFDerivAt_stereoTransition2 hne)
      have hsum0 :
          fderiv ℝ (fun q => psiStereo2 q + psiStereo2 (stereoTransition2 q)) p
            (killVecX true j p, killVecY true j p) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
      have hfderiv :
          fderiv ℝ (fun q => psiStereo2 q + psiStereo2 (stereoTransition2 q)) p =
            fderiv ℝ psiStereo2 p + (fderiv ℝ psiStereo2 (stereoTransition2 p)).comp (stereoTransition2CLM p) :=
        (hd1.fun_add hd2).fderiv
      rw [hfderiv, _root_.add_apply, ContinuousLinearMap.comp_apply,
          stereoTransition2CLM_killVec j hne, ← killChart_eq_fderiv, ← killChart_eq_fderiv]
          at hsum0
      linarith
    rw [hpsi_anti]
    linear_combination -(killChart true j psiStereo2 p * h.chart true p) * hw_trans
  rw [MeasureTheory.setIntegral_congr_fun hopen_ann.measurableSet hcancel,
      MeasureTheory.integral_neg]
  ring

/-- **`L²(S², dμ_γ)` Skew-Symmetry of `SO(3)` Killing Derivations**:
`∫_{S²} (L_j f) * g dμ_γ = - ∫_{S²} f * (L_j g) dμ_γ`. -/
theorem sphereIntegral_killL_mul (j : Fin 3) (f g : SmoothSphereFn) :
    sphereIntegral ((killL j f) * g) = -sphereIntegral (f * (killL j g)) := by
  have h := sphereIntegral_killL_eq_zero j (f * g)
  rw [killL_mul] at h
  have hadd : sphereIntegral ((killL j f) * g + f * (killL j g)) =
      sphereIntegral ((killL j f) * g) + sphereIntegral (f * (killL j g)) :=
    map_add sphereIntegralLM _ _
  linarith

lemma sphereIntegral_sphereLap_symm (f g : SmoothSphereFn) :
    sphereIntegral ((sphereLap f) * g) = sphereIntegral (f * (sphereLap g)) := by
  have h1 : (sphereLap f) * g = ∑ j : Fin 3, (killL j (killL j f)) * g := by
    ext b p; simp [sphereLap_apply, Fin.sum_univ_three]; ring
  have h2 : f * (sphereLap g) = ∑ j : Fin 3, f * (killL j (killL j g)) := by
    ext b p; simp [sphereLap_apply, Fin.sum_univ_three]; ring
  rw [h1, h2]
  change sphereIntegralLM (∑ j : Fin 3, (killL j (killL j f)) * g) =
    sphereIntegralLM (∑ j : Fin 3, f * (killL j (killL j g)))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sphereIntegralLM_apply]
  rw [sphereIntegral_killL_mul j (killL j f) g,
      sphereIntegral_killL_mul j f (killL j g), neg_neg]

/-! #### `R_π` Half-Turn Symmetry of `sphereIntegral` and `killL` -/

/-- Sign `(-1, -1, +1)` acquired by `killL j` under conjugation by `R_π(X, Y) = (-X, -Y)`. -/
def halfTurnKillSign : Fin 3 → ℝ
  | 0 => -1
  | 1 => -1
  | 2 => 1

lemma halfTurnKillSign_sq (j : Fin 3) : (halfTurnKillSign j) ^ 2 = 1 := by
  fin_cases j <;> norm_num [halfTurnKillSign]

lemma halfTurnLinear_killL (j : Fin 3) (f : SmoothSphereFn) :
    killL j (SmoothSphereFn.halfTurnLinear f) =
      halfTurnKillSign j • SmoothSphereFn.halfTurnLinear (killL j f) := by
  ext b p
  have hd : DifferentiableAt ℝ (f.chart b) (halfTurn2 p) := f.differentiable_chart b (halfTurn2 p)
  have hneg : HasFDerivAt halfTurn2 (-ContinuousLinearMap.id ℝ Pt2) p := by
    have h1 : HasFDerivAt (fun q : Pt2 => -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    have h2 : HasFDerivAt (fun q : Pt2 => -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
    exact (h1.prodMk h2).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
      ext <;> simp
  have hcomp : HasFDerivAt ((SmoothSphereFn.halfTurnLinear f).chart b)
      ((fderiv ℝ (f.chart b) (halfTurn2 p)).comp (-ContinuousLinearMap.id ℝ Pt2)) p :=
    hd.hasFDerivAt.comp p hneg
  have hpX : pderivX ((SmoothSphereFn.halfTurnLinear f).chart b) p =
      -pderivX (f.chart b) (halfTurn2 p) := by
    unfold pderivX; rw [hcomp.fderiv]; simp
  have hpY : pderivY ((SmoothSphereFn.halfTurnLinear f).chart b) p =
      -pderivY (f.chart b) (halfTurn2 p) := by
    unfold pderivY; rw [hcomp.fderiv]; simp
  simp only [killL_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.halfTurnLinear_chart,
    killChart, hpX, hpY]
  fin_cases j <;>
    (dsimp [killVecX, killVecY, halfTurn2, halfTurnKillSign]; ring)

lemma halfTurnLinear_sphereLap (f : SmoothSphereFn) :
    sphereLap (SmoothSphereFn.halfTurnLinear f) = SmoothSphereFn.halfTurnLinear (sphereLap f) := by
  simp only [sphereLap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [halfTurnLinear_killL j f, map_smul, halfTurnLinear_killL j (killL j f),
      smul_smul, ← sq, halfTurnKillSign_sq, one_smul]

lemma sphereIntegral_halfTurnLinear (f : SmoothSphereFn) :
    sphereIntegral (SmoothSphereFn.halfTurnLinear f) = sphereIntegral f := by
  unfold sphereIntegral
  refine Finset.sum_congr rfl fun b _ => ?_
  let G : Pt2 → ℝ := fun p => psiStereo2 p * f.chart b p * roundAreaWeight2 p
  have hnorm_neg : ∀ p : Pt2, normSq2 (halfTurn2 p) = normSq2 p := by
    intro ⟨x, y⟩; unfold normSq2 halfTurn2; dsimp; ring
  have hpsi_neg : ∀ p : Pt2, psiStereo2 (halfTurn2 p) = psiStereo2 p := by
    intro p; unfold psiStereo2; rw [hnorm_neg]
  have hw_neg : ∀ p : Pt2, roundAreaWeight2 (halfTurn2 p) = roundAreaWeight2 p := by
    intro p; unfold roundAreaWeight2; rw [hnorm_neg]
  have himg : halfTurn2 '' (Set.univ : Set Pt2) = Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨(-x, -y), by simp [halfTurn2]⟩
  have hinj : Set.InjOn halfTurn2 Set.univ := by
    intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [halfTurn2, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  have hfderiv : ∀ p ∈ (Set.univ : Set Pt2),
      HasFDerivWithinAt halfTurn2 (-ContinuousLinearMap.id ℝ Pt2) Set.univ p := by
    intro p _
    have h1 : HasFDerivAt (fun q : Pt2 => -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    have h2 : HasFDerivAt (fun q : Pt2 => -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
    exact ((h1.prodMk h2).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
      ext <;> simp).hasFDerivWithinAt
  have : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    MeasurableSet.univ (f := halfTurn2) (f' := fun _ => -ContinuousLinearMap.id ℝ Pt2)
    hfderiv hinj G
  rw [himg] at hjac
  have hdet : |LinearMap.det (-ContinuousLinearMap.id ℝ Pt2).toLinearMap| = 1 := by
    have hmat : (-ContinuousLinearMap.id ℝ Pt2) = mat2CLM (-1) 0 0 (-1) := by
      ext <;> simp [mat2CLM]
    rw [hmat, det_mat2CLM]; norm_num
  simp only [hdet, one_smul, MeasureTheory.Measure.restrict_univ] at hjac
  change (∫ p : Pt2, psiStereo2 p * (SmoothSphereFn.halfTurnLinear f).chart b p * roundAreaWeight2 p
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
    ∫ p : Pt2, G p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
  rw [hjac]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp [G]
  rw [hpsi_neg p, hw_neg p]

/-! #### Recursive `SO(3)`-Invariant Sobolev Inner Products on `SmoothSphereFn` -/

/-- Recursive `SO(3)`-invariant Sobolev inner product on `SmoothSphereFn`:
`⟨f, g⟩_0 = ∫_{S²} f g dμ_γ` and `⟨f, g⟩_{s+1} = ⟨f, g⟩_s + ∑_{j=0}^2 ⟨L_j f, L_j g⟩_s`. -/
def sphereSobolevInner : ℕ → SmoothSphereFn → SmoothSphereFn → ℝ
  | 0, f, g => sphereIntegral (f * g)
  | s + 1, f, g =>
      sphereSobolevInner s f g + ∑ j : Fin 3, sphereSobolevInner s (killL j f) (killL j g)

lemma sphereSobolevInner_comm (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s f g = sphereSobolevInner s g f := by
  induction s generalizing f g with
  | zero => simp [sphereSobolevInner, mul_comm]
  | succ s ih =>
    simp only [sphereSobolevInner, ih f g]
    congr 1; refine Finset.sum_congr rfl fun j _ => ih _ _

lemma sphereSobolevInner_add_left (s : ℕ) (f₁ f₂ g : SmoothSphereFn) :
    sphereSobolevInner s (f₁ + f₂) g =
      sphereSobolevInner s f₁ g + sphereSobolevInner s f₂ g := by
  induction s generalizing f₁ f₂ g with
  | zero =>
    simp only [sphereSobolevInner, add_mul]
    exact map_add sphereIntegralLM (f₁ * g) (f₂ * g)
  | succ s ih =>
    simp only [sphereSobolevInner, map_add, ih, Finset.sum_add_distrib]
    ring

lemma sphereSobolevInner_add_right (s : ℕ) (f g₁ g₂ : SmoothSphereFn) :
    sphereSobolevInner s f (g₁ + g₂) =
      sphereSobolevInner s f g₁ + sphereSobolevInner s f g₂ := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_add_left,
      sphereSobolevInner_comm s g₁ f, sphereSobolevInner_comm s g₂ f]

lemma sphereSobolevInner_smul_left (s : ℕ) (c : ℝ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (c • f) g = c * sphereSobolevInner s f g := by
  induction s generalizing f g with
  | zero =>
    have hsmul : (c • f) * g = c • (f * g) := by ext b p; simp [mul_assoc]
    simp only [sphereSobolevInner, hsmul]
    have hlin := sphereIntegralLM.map_smul c (f * g)
    simpa only [sphereIntegralLM_apply, smul_eq_mul] using hlin
  | succ s ih =>
    simp only [sphereSobolevInner, map_smul, ih, ← Finset.mul_sum]
    ring

lemma sphereSobolevInner_smul_right (s : ℕ) (c : ℝ) (f g : SmoothSphereFn) :
    sphereSobolevInner s f (c • g) = c * sphereSobolevInner s f g := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_smul_left, sphereSobolevInner_comm]

@[simp] lemma sphereSobolevInner_zero_left (s : ℕ) (g : SmoothSphereFn) :
    sphereSobolevInner s 0 g = 0 := by
  have h := sphereSobolevInner_smul_left s 0 0 g
  simpa using h

@[simp] lemma sphereSobolevInner_zero_right (s : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s f 0 = 0 := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_zero_left]

lemma sphereSobolevInner_neg_left (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (-f) g = -sphereSobolevInner s f g := by
  have h := sphereSobolevInner_smul_left s (-1) f g
  simpa using h

lemma sphereSobolevInner_neg_right (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s f (-g) = -sphereSobolevInner s f g := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_neg_left, sphereSobolevInner_comm]

lemma sphereSobolevInner_sub_left (s : ℕ) (f₁ f₂ g : SmoothSphereFn) :
    sphereSobolevInner s (f₁ - f₂) g =
      sphereSobolevInner s f₁ g - sphereSobolevInner s f₂ g := by
  rw [sub_eq_add_neg, sphereSobolevInner_add_left, sphereSobolevInner_neg_left, sub_eq_add_neg]

lemma sphereSobolevInner_sub_right (s : ℕ) (f g₁ g₂ : SmoothSphereFn) :
    sphereSobolevInner s f (g₁ - g₂) =
      sphereSobolevInner s f g₁ - sphereSobolevInner s f g₂ := by
  rw [sub_eq_add_neg, sphereSobolevInner_add_right, sphereSobolevInner_neg_right, sub_eq_add_neg]

lemma sphereSobolevInner_self_nonneg (s : ℕ) (f : SmoothSphereFn) :
    0 ≤ sphereSobolevInner s f f := by
  induction s generalizing f with
  | zero =>
    exact sphereIntegral_nonneg fun b p => by
      simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _
  | succ s ih =>
    simp only [sphereSobolevInner]
    exact add_nonneg (ih f) (Finset.sum_nonneg fun j _ => ih (killL j f))

lemma sphereSobolevInner_mono {r s : ℕ} (hrs : r ≤ s) (f : SmoothSphereFn) :
    sphereSobolevInner r f f ≤ sphereSobolevInner s f f := by
  induction hrs with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [sphereSobolevInner, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun j _ => sphereSobolevInner_self_nonneg m (killL j f)

lemma sphereSobolevInner_killL_le_succ (s : ℕ) (j : Fin 3) (f : SmoothSphereFn) :
    sphereSobolevInner s (killL j f) (killL j f) ≤ sphereSobolevInner (s + 1) f f := by
  simp only [sphereSobolevInner]
  have h1 : sphereSobolevInner s (killL j f) (killL j f) ≤
      ∑ i : Fin 3, sphereSobolevInner s (killL i f) (killL i f) :=
    Finset.single_le_sum (fun i _ => sphereSobolevInner_self_nonneg s (killL i f))
      (Finset.mem_univ j)
  linarith [sphereSobolevInner_self_nonneg s f]

lemma sphereSobolevInner_self_eq_zero_iff (s : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hle := sphereSobolevInner_mono (Nat.zero_le s) f
    have hge := sphereSobolevInner_self_nonneg 0 f
    have hz : sphereIntegral (f * f) = 0 := by
      change sphereSobolevInner 0 f f = 0; linarith
    exact (sphereIntegral_mul_self_eq_zero_iff f).mp hz
  · rintro rfl
    exact sphereSobolevInner_zero_left s 0

lemma sphereSobolevInner_cauchy_schwarz (s : ℕ) (f g : SmoothSphereFn) :
    (sphereSobolevInner s f g) ^ 2 ≤
      sphereSobolevInner s f f * sphereSobolevInner s g g := by
  by_cases hg : sphereSobolevInner s g g = 0
  · have hg0 : g = 0 := (sphereSobolevInner_self_eq_zero_iff s g).mp hg
    subst hg0; simp
  · have hg_pos : 0 < sphereSobolevInner s g g :=
      lt_of_le_of_ne (sphereSobolevInner_self_nonneg s g) (Ne.symm hg)
    let t : ℝ := -(sphereSobolevInner s f g / sphereSobolevInner s g g)
    have hnn := sphereSobolevInner_self_nonneg s (f + t • g)
    rw [sphereSobolevInner_add_left, sphereSobolevInner_add_right, sphereSobolevInner_add_right,
        sphereSobolevInner_smul_left, sphereSobolevInner_smul_right,
        sphereSobolevInner_smul_left, sphereSobolevInner_smul_right,
        sphereSobolevInner_comm s g f] at hnn
    have hmul : 0 ≤ (sphereSobolevInner s g g) *
        (sphereSobolevInner s f f + t * sphereSobolevInner s f g +
         (t * sphereSobolevInner s f g + t * (t * sphereSobolevInner s g g))) :=
      mul_nonneg (le_of_lt hg_pos) hnn
    dsimp [t] at hmul
    have hrew :
        sphereSobolevInner s g g *
          (sphereSobolevInner s f f +
            -(sphereSobolevInner s f g / sphereSobolevInner s g g) * sphereSobolevInner s f g +
            (-(sphereSobolevInner s f g / sphereSobolevInner s g g) * sphereSobolevInner s f g +
              -(sphereSobolevInner s f g / sphereSobolevInner s g g) *
                (-(sphereSobolevInner s f g / sphereSobolevInner s g g) *
                  sphereSobolevInner s g g))) =
        sphereSobolevInner s f f * sphereSobolevInner s g g - (sphereSobolevInner s f g) ^ 2 := by
      field_simp [hg]; ring
    linarith

lemma sphereSobolevInner_halfTurnLinear (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (SmoothSphereFn.halfTurnLinear f) (SmoothSphereFn.halfTurnLinear g) =
      sphereSobolevInner s f g := by
  induction s generalizing f g with
  | zero =>
    change sphereIntegral ((SmoothSphereFn.halfTurnLinear f) * (SmoothSphereFn.halfTurnLinear g)) =
      sphereIntegral (f * g)
    have hmul : (SmoothSphereFn.halfTurnLinear f) * (SmoothSphereFn.halfTurnLinear g) =
        SmoothSphereFn.halfTurnLinear (f * g) := by
      ext b p; rfl
    rw [hmul, sphereIntegral_halfTurnLinear]
  | succ s ih =>
    simp only [sphereSobolevInner, ih f g]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [halfTurnLinear_killL j f, halfTurnLinear_killL j g,
        sphereSobolevInner_smul_left, sphereSobolevInner_smul_right,
        ih (killL j f) (killL j g), ← mul_assoc, ← sq, halfTurnKillSign_sq, one_mul]

/-- **All-Order `SO(3)` Skew-Symmetry**: Because `∑_{j=0}^2 L_j ⊗ L_j` is `SO(3)`-adjoint-invariant,
`⟨L_k f, g⟩_s = -⟨f, L_k g⟩_s` holds for every Sobolev order `s ∈ ℕ` and every `k ∈ Fin 3`. -/
theorem sphereSobolevInner_killL_skew (s : ℕ) (k : Fin 3) (f g : SmoothSphereFn) :
    sphereSobolevInner s (killL k f) g = -sphereSobolevInner s f (killL k g) := by
  induction s generalizing k f g with
  | zero => exact sphereIntegral_killL_mul k f g
  | succ s ih =>
    suffices hsum : sphereSobolevInner (s + 1) (killL k f) g +
        sphereSobolevInner (s + 1) f (killL k g) = 0 by linarith
    simp only [sphereSobolevInner, Fin.sum_univ_three]
    have hbase : sphereSobolevInner s (killL k f) g + sphereSobolevInner s f (killL k g) = 0 := by
      rw [ih k f g]; ring
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · have c10f : killL 1 (killL 0 f) = killL 0 (killL 1 f) + killL 2 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 f); simp at e' ⊢; linarith
      have c10g : killL 1 (killL 0 g) = killL 0 (killL 1 g) + killL 2 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 g); simp at e' ⊢; linarith
      have c20f : killL 2 (killL 0 f) = killL 0 (killL 2 f) - killL 1 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 f); simp at e' ⊢; linarith
      have c20g : killL 2 (killL 0 g) = killL 0 (killL 2 g) - killL 1 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 g); simp at e' ⊢; linarith
      rw [c10f, c10g, c20f, c20g]
      simp only [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_sub_left, sphereSobolevInner_sub_right]
      linarith [hbase,
        ih 0 (killL 0 f) (killL 0 g),
        ih 0 (killL 1 f) (killL 1 g),
        ih 0 (killL 2 f) (killL 2 g)]
    · have c01f : killL 0 (killL 1 f) = killL 1 (killL 0 f) - killL 2 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 f); simp at e' ⊢; linarith
      have c01g : killL 0 (killL 1 g) = killL 1 (killL 0 g) - killL 2 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 g); simp at e' ⊢; linarith
      have c21f : killL 2 (killL 1 f) = killL 1 (killL 2 f) + killL 0 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 f); simp at e' ⊢; linarith
      have c21g : killL 2 (killL 1 g) = killL 1 (killL 2 g) + killL 0 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 g); simp at e' ⊢; linarith
      rw [c01f, c01g, c21f, c21g]
      simp only [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_sub_left, sphereSobolevInner_sub_right]
      linarith [hbase,
        ih 1 (killL 0 f) (killL 0 g),
        ih 1 (killL 1 f) (killL 1 g),
        ih 1 (killL 2 f) (killL 2 g)]
    · have c02f : killL 0 (killL 2 f) = killL 2 (killL 0 f) + killL 1 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 f); simp at e' ⊢; linarith
      have c02g : killL 0 (killL 2 g) = killL 2 (killL 0 g) + killL 1 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 g); simp at e' ⊢; linarith
      have c12f : killL 1 (killL 2 f) = killL 2 (killL 1 f) - killL 0 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 f); simp at e' ⊢; linarith
      have c12g : killL 1 (killL 2 g) = killL 2 (killL 1 g) - killL 0 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 g); simp at e' ⊢; linarith
      rw [c02f, c02g, c12f, c12g]
      simp only [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_sub_left, sphereSobolevInner_sub_right]
      linarith [hbase,
        ih 2 (killL 0 f) (killL 0 g),
        ih 2 (killL 1 f) (killL 1 g),
        ih 2 (killL 2 f) (killL 2 g)]

/-- **Exact Sobolev Shift Identity `⟨f, g⟩_{s+1} = ⟨f, (1 - Δ_γ) g⟩_s = ⟨(1 - Δ_γ) f, g⟩_s`**. -/
lemma sphereSobolevInner_succ_eq_right (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner (s + 1) f g = sphereSobolevInner s f (g - sphereLap g) := by
  simp only [sphereSobolevInner, sphereSobolevInner_sub_right, sphereLap_apply,
    Fin.sum_univ_three, sphereSobolevInner_add_right]
  rw [sphereSobolevInner_killL_skew s 0 f (killL 0 g),
      sphereSobolevInner_killL_skew s 1 f (killL 1 g),
      sphereSobolevInner_killL_skew s 2 f (killL 2 g)]
  ring

lemma sphereSobolevInner_succ_eq_left (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner (s + 1) f g = sphereSobolevInner s (f - sphereLap f) g := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_succ_eq_right, sphereSobolevInner_comm]

/-- **Exact Elliptic Shift Isometry**:
`⟨(1 - Δ_γ) f, (1 - Δ_γ) g⟩_s = ⟨f, g⟩_{s+2}` for every `s ∈ ℕ` and all `f, g ∈ SmoothSphereFn`. -/
theorem sphereSobolevInner_oneSubLap_isometry (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (f - sphereLap f) (g - sphereLap g) =
      sphereSobolevInner (s + 2) f g := by
  rw [← sphereSobolevInner_succ_eq_left s f (g - sphereLap g),
      ← sphereSobolevInner_succ_eq_right (s + 1) f g]

/-- **Log-Convex Sobolev Interpolation Inequality**:
`⟨f, f⟩_{s+1}² ≤ ⟨f, f⟩_s * ⟨f, f⟩_{s+2}` for every `s ∈ ℕ` and `f ∈ SmoothSphereFn`. -/
theorem sphereSobolevInner_interp (s : ℕ) (f : SmoothSphereFn) :
    (sphereSobolevInner (s + 1) f f) ^ 2 ≤
      sphereSobolevInner s f f * sphereSobolevInner (s + 2) f f := by
  rw [sphereSobolevInner_succ_eq_right s f f,
      ← sphereSobolevInner_oneSubLap_isometry s f f]
  exact sphereSobolevInner_cauchy_schwarz s f (f - sphereLap f)

/-! #### Polynomial Zonal Smoothing Operators `zonalSmoothOp N` on `S²` -/

instance : IsScalarTower ℝ SmoothSphereFn SmoothSphereFn where
  smul_assoc c f g := by ext b p; simp [mul_assoc]

instance : SMulCommClass ℝ SmoothSphereFn SmoothSphereFn where
  smul_comm c f g := by ext b p; simp [mul_left_comm]

@[simp] lemma SmoothSphereFn.pow_chart (f : SmoothSphereFn) (n : ℕ) (b : Bool) (p : Pt2) :
    (f ^ n).chart b p = (f.chart b p) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

/-- Left multiplication by `g ∈ SmoothSphereFn` as an `ℝ`-linear endomorphism. -/
def SmoothSphereFn.mulLeftLM (g : SmoothSphereFn) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun f := g * f
  map_add' f₁ f₂ := mul_add g f₁ f₂
  map_smul' c f := by simp [mul_smul_comm]

@[simp] lemma SmoothSphereFn.mulLeftLM_apply (g f : SmoothSphereFn) :
    SmoothSphereFn.mulLeftLM g f = g * f := rfl

lemma sphereLap_one : sphereLap (1 : SmoothSphereFn) = 0 := by
  simp [sphereLap_apply, killL_one]

lemma killL_pow_succ (j : Fin 3) (g : SmoothSphereFn) (m : ℕ) :
    killL j (g ^ (m + 1)) = ((m : ℝ) + 1) • (g ^ m * killL j g) := by
  induction m with
  | zero =>
    simp only [Nat.zero_eq, pow_one, pow_zero, Nat.cast_zero, zero_add, one_smul, one_mul]
  | succ m ih =>
    have hpow : g ^ (m + 2) = g * g ^ (m + 1) := by ring
    rw [hpow, killL_mul, ih]
    ext b p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.pow_chart, Nat.cast_succ]
    ring

/-- The 4-element polynomial factor family `(1, ω₀, ω₁, ω₂)` generating zonal polynomials on `S²`. -/
def zonalBasisFactor : Fin 4 → SmoothSphereFn
  | 0 => 1
  | 1 => SmoothSphereFn.sphereOmega 0
  | 2 => SmoothSphereFn.sphereOmega 1
  | 3 => SmoothSphereFn.sphereOmega 2

/-- Finite set of monomials of degree `≤ N` in `(1, ω₀, ω₁, ω₂)` inside `SmoothSphereFn`. -/
def zonalPolySet : ℕ → Set SmoothSphereFn
  | 0 => {(1 : SmoothSphereFn)}
  | N + 1 => ⋃ k : Fin 4, (fun φ => zonalBasisFactor k * φ) '' zonalPolySet N

lemma finite_zonalPolySet (N : ℕ) : (zonalPolySet N).Finite := by
  induction N with
  | zero => exact Set.finite_singleton _
  | succ N ih =>
    exact Set.finite_iUnion fun k => ih.image _

lemma zonalPolySet_mono (N : ℕ) : zonalPolySet N ⊆ zonalPolySet (N + 1) := by
  intro φ hφ
  simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image]
  exact ⟨0, φ, hφ, by simp [zonalBasisFactor]⟩

/-- Finite-dimensional subspace `V_N ≤ SmoothSphereFn` of spherical polynomials of degree `≤ N`. -/
def zonalPolySubspace (N : ℕ) : Submodule ℝ SmoothSphereFn :=
  Submodule.span ℝ (zonalPolySet N)

instance finiteDimensional_zonalPolySubspace (N : ℕ) :
    FiniteDimensional ℝ (zonalPolySubspace N) :=
  FiniteDimensional.span_of_finite ℝ (finite_zonalPolySet N)

lemma zonalPolySubspace_mono (N : ℕ) :
    zonalPolySubspace N ≤ zonalPolySubspace (N + 1) :=
  Submodule.span_mono (zonalPolySet_mono N)

lemma killL_zonalBasisFactor_mem_span (j : Fin 3) (k : Fin 4) :
    killL j (zonalBasisFactor k) ∈ zonalPolySubspace 1 := by
  have hmem : ∀ l : Fin 4, zonalBasisFactor l ∈ zonalPolySubspace 1 := by
    intro l
    apply Submodule.subset_span
    simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨l, 1, rfl, mul_one _⟩
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := killL_sphereOmega
  fin_cases j <;> fin_cases k <;>
    simp only [zonalBasisFactor, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      killL_one, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact Submodule.neg_mem _ (hmem 3)
  · exact hmem 2
  · exact Submodule.zero_mem _
  · exact hmem 3
  · exact Submodule.zero_mem _
  · exact Submodule.neg_mem _ (hmem 1)
  · exact Submodule.zero_mem _
  · exact Submodule.neg_mem _ (hmem 2)
  · exact hmem 1
  · exact Submodule.zero_mem _

lemma mul_zonalPolySubspace_le (k : Fin 4) (N : ℕ) {φ : SmoothSphereFn}
    (hφ : φ ∈ zonalPolySubspace N) :
    zonalBasisFactor k * φ ∈ zonalPolySubspace (N + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · intro ψ hψ
    apply Submodule.subset_span
    simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image]
    exact ⟨k, ψ, hψ, rfl⟩
  · simp [mul_zero]
  · intro x y _ _ hx hy
    rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

lemma mul_zonalPolySubspace_one_left (N : ℕ) {ψ φ : SmoothSphereFn}
    (hψ : ψ ∈ zonalPolySubspace 1) (hφ : φ ∈ zonalPolySubspace N) :
    ψ * φ ∈ zonalPolySubspace (N + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · intro w hw
    simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff] at hw
    rcases hw with ⟨k, _, rfl, rfl⟩
    rw [mul_one]
    exact mul_zonalPolySubspace_le k N hφ
  · simp [zero_mul]
  · intro x y _ _ hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- Every `SO(3)` generator `killL j` preserves the finite-dimensional polynomial subspace `V_N`. -/
lemma killL_mem_zonalPolySubspace (j : Fin 3) (N : ℕ) {f : SmoothSphereFn}
    (hf : f ∈ zonalPolySubspace N) :
    killL j f ∈ zonalPolySubspace N := by
  induction N generalizing f with
  | zero =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro w hw
      simp only [zonalPolySet, Set.mem_singleton_iff] at hw
      subst hw; rw [killL_one]; exact Submodule.zero_mem _
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  | succ N ih =>
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro w hw
      simp only [zonalPolySet, Set.mem_iUnion, Set.mem_image] at hw
      rcases hw with ⟨k, φ, hφ, rfl⟩
      rw [killL_mul]
      have hφ_mem : φ ∈ zonalPolySubspace N := Submodule.subset_span hφ
      have h1 : killL j (zonalBasisFactor k) * φ ∈ zonalPolySubspace (N + 1) :=
        mul_zonalPolySubspace_one_left N (killL_zonalBasisFactor_mem_span j k) hφ_mem
      have h2 : zonalBasisFactor k * killL j φ ∈ zonalPolySubspace (N + 1) :=
        mul_zonalPolySubspace_le k N (ih hφ_mem)
      exact Submodule.add_mem _ h1 h2
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma oneSubSphereLap_mem_zonalPolySubspace (N : ℕ) {f : SmoothSphereFn}
    (hf : f ∈ zonalPolySubspace N) :
    f - sphereLap f ∈ zonalPolySubspace N := by
  refine Submodule.sub_mem _ hf ?_
  rw [sphereLap_apply]
  exact Submodule.sum_mem _ fun j _ =>
    killL_mem_zonalPolySubspace j N (killL_mem_zonalPolySubspace j N hf)

/-- Unnormalized recursive zonal polynomial operator `B_N : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn`:
`B_0 f = (∫_{S²} f) • 1` and `B_{N+1} f = ∑_{k=0}^3 ω̃_k * B_N(ω̃_k * f)`. -/
def zonalUnnormOp : ℕ → SmoothSphereFn →ₗ[ℝ] SmoothSphereFn
  | 0 =>
    { toFun := fun f => (sphereIntegral f) • (1 : SmoothSphereFn)
      map_add' := fun f g => by
        change (sphereIntegralLM (f + g)) • (1 : SmoothSphereFn) = _
        rw [map_add, add_smul]; rfl
      map_smul' := fun c f => by
        change (sphereIntegralLM (c • f)) • (1 : SmoothSphereFn) = _
        rw [map_smul, smul_eq_mul, mul_smul]; rfl }
  | N + 1 =>
    ∑ k : Fin 4,
      (SmoothSphereFn.mulLeftLM (zonalBasisFactor k)).comp
        ((zonalUnnormOp N).comp (SmoothSphereFn.mulLeftLM (zonalBasisFactor k)))

/-- Normalized polynomial zonal smoothing operator
`T_N f = ((N + 1) / (2^N * ∫_{S²} 1)) • B_N f` on `SmoothSphereFn`. -/
noncomputable def zonalSmoothOp (N : ℕ) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  (((N : ℝ) + 1) / ((2 : ℝ) ^ N * sphereIntegral 1)) • zonalUnnormOp N

lemma zonalUnnormOp_mem_zonalPolySubspace (N : ℕ) (f : SmoothSphereFn) :
    zonalUnnormOp N f ∈ zonalPolySubspace N := by
  induction N generalizing f with
  | zero =>
    dsimp [zonalUnnormOp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))
  | succ N ih =>
    simp only [zonalUnnormOp, LinearMap.sum_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply]
    exact Submodule.sum_mem _ fun k _ => mul_zonalPolySubspace_le k N (ih _)

lemma zonalSmoothOp_mem_zonalPolySubspace (N : ℕ) (f : SmoothSphereFn) :
    zonalSmoothOp N f ∈ zonalPolySubspace N :=
  Submodule.smul_mem _ _ (zonalUnnormOp_mem_zonalPolySubspace N f)

/-- **Exact `SO(3)` Commutation `L_j (T_N f) = T_N (L_j f)`** for every `j ∈ Fin 3` and `N ∈ ℕ`. -/
theorem killL_zonalUnnormOp_comm (j : Fin 3) (N : ℕ) (f : SmoothSphereFn) :
    killL j (zonalUnnormOp N f) = zonalUnnormOp N (killL j f) := by
  induction N generalizing f with
  | zero =>
    dsimp [zonalUnnormOp]
    rw [map_smul, killL_one, smul_zero, sphereIntegral_killL_eq_zero, zero_smul]
  | succ N ih =>
    simp only [zonalUnnormOp, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply, map_add, killL_mul, ih]
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := killL_sphereOmega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · simp only [zonalBasisFactor, killL_one, h00, h01, h02,
        zero_mul, map_zero, mul_zero, neg_mul, map_neg, mul_neg, neg_one_smul]
      ring
    · simp only [zonalBasisFactor, killL_one, h10, h11, h12,
        zero_mul, map_zero, mul_zero, neg_mul, map_neg, mul_neg, neg_one_smul]
      ring
    · simp only [zonalBasisFactor, killL_one, h20, h21, h22,
        zero_mul, map_zero, mul_zero, neg_mul, map_neg, mul_neg, neg_one_smul]
      ring

theorem killL_zonalSmoothOp_comm (j : Fin 3) (N : ℕ) (f : SmoothSphereFn) :
    killL j (zonalSmoothOp N f) = zonalSmoothOp N (killL j f) := by
  simp only [zonalSmoothOp, LinearMap.smul_apply, map_smul, killL_zonalUnnormOp_comm]

lemma sphereLap_zonalSmoothOp_comm (N : ℕ) (f : SmoothSphereFn) :
    sphereLap (zonalSmoothOp N f) = zonalSmoothOp N (sphereLap f) := by
  simp only [sphereLap_apply, map_sum, killL_zonalSmoothOp_comm]

/-- `L²(S²)` symmetry of `zonalUnnormOp N` and `zonalSmoothOp N`. -/
lemma sphereIntegral_zonalUnnormOp_symm (N : ℕ) (f g : SmoothSphereFn) :
    sphereIntegral ((zonalUnnormOp N f) * g) = sphereIntegral (f * (zonalUnnormOp N g)) := by
  induction N generalizing f g with
  | zero =>
    dsimp [zonalUnnormOp]
    have h1 : ((sphereIntegral f) • (1 : SmoothSphereFn)) * g = (sphereIntegral f) • g := by
      rw [smul_mul_assoc, one_mul]
    have h2 : f * ((sphereIntegral g) • (1 : SmoothSphereFn)) = (sphereIntegral g) • f := by
      rw [mul_smul_comm, mul_one]
    rw [h1, h2]
    change sphereIntegralLM ((sphereIntegral f) • g) = sphereIntegralLM ((sphereIntegral g) • f)
    rw [map_smul, map_smul]; simp [mul_comm]
  | succ N ih =>
    simp only [zonalUnnormOp, LinearMap.sum_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply, Finset.sum_mul, mul_sum]
    change sphereIntegralLM _ = sphereIntegralLM _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sphereIntegralLM_apply]
    have ha1 : zonalBasisFactor k * zonalUnnormOp N (zonalBasisFactor k * f) * g =
        zonalUnnormOp N (zonalBasisFactor k * f) * (zonalBasisFactor k * g) := by ring
    have ha2 : f * (zonalBasisFactor k * zonalUnnormOp N (zonalBasisFactor k * g)) =
        (zonalBasisFactor k * f) * zonalUnnormOp N (zonalBasisFactor k * g) := by ring
    rw [ha1, ha2, ih]

lemma sphereIntegral_zonalSmoothOp_symm (N : ℕ) (f g : SmoothSphereFn) :
    sphereIntegral ((zonalSmoothOp N f) * g) = sphereIntegral (f * (zonalSmoothOp N g)) := by
  simp only [zonalSmoothOp, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
  change sphereIntegralLM _ = sphereIntegralLM _
  rw [map_smul, map_smul, sphereIntegralLM_apply, sphereIntegralLM_apply,
      sphereIntegral_zonalUnnormOp_symm]

/-- Normalized half-chord cosine kernel `u_{b, p}(q') = (1 + ∑_{a=0}^2 ω_a(b, p) ω_a(q')) / 2`. -/
def zonalCosine (b : Bool) (p : Pt2) : SmoothSphereFn :=
  (1 / 2 : ℝ) • (1 + ∑ a : Fin 3,
    ((SmoothSphereFn.sphereOmega a).chart b p) • SmoothSphereFn.sphereOmega a)

/-- Pointwise zonal probability kernel `K_{N, b, p}(q') = ((N + 1) / ∫_{S²} 1) u_{b, p}(q')^N`. -/
noncomputable def zonalKernel (N : ℕ) (b : Bool) (p : Pt2) : SmoothSphereFn :=
  (((N : ℝ) + 1) / sphereIntegral 1) • (zonalCosine b p) ^ N

lemma two_smul_zonalCosine (b : Bool) (p : Pt2) :
    (2 : ℝ) • zonalCosine b p =
      ∑ k : Fin 4, ((zonalBasisFactor k).chart b p) • zonalBasisFactor k := by
  ext b' p'
  simp [zonalCosine, zonalBasisFactor, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

lemma zonalUnnormOp_chart_eq (N : ℕ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (zonalUnnormOp N f).chart b p =
      sphereIntegral ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * f) := by
  induction N generalizing f with
  | zero =>
    simp [zonalUnnormOp]
  | succ N ih =>
    simp only [zonalUnnormOp, LinearMap.sum_apply, LinearMap.comp_apply,
      SmoothSphereFn.mulLeftLM_apply]
    have hsum_chart :
        (∑ k : Fin 4, zonalBasisFactor k * zonalUnnormOp N (zonalBasisFactor k * f)).chart b p =
        ∑ k : Fin 4, (zonalBasisFactor k).chart b p *
          (zonalUnnormOp N (zonalBasisFactor k * f)).chart b p := by
      simp [Fin.sum_univ_four]
    rw [hsum_chart]
    simp_rw [ih]
    have hpull :
        (∑ k : Fin 4, (zonalBasisFactor k).chart b p *
          sphereIntegral ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * (zonalBasisFactor k * f))) =
        sphereIntegralLM (∑ k : Fin 4, ((zonalBasisFactor k).chart b p) •
          ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * (zonalBasisFactor k * f))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]; rfl
    rw [hpull, sphereIntegralLM_apply]
    congr 1
    have hfactor :
        (∑ k : Fin 4, ((zonalBasisFactor k).chart b p) •
          ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * (zonalBasisFactor k * f))) =
        ((∑ k : Fin 4, ((zonalBasisFactor k).chart b p) • zonalBasisFactor k) *
          (((2 : ℝ) ^ N) • (zonalCosine b p) ^ N)) * f := by
      ext b' p'
      simp [Fin.sum_univ_four]
      ring
    rw [hfactor, ← two_smul_zonalCosine b p]
    ext b' p'
    simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.pow_chart,
      pow_succ]
    ring

lemma zonalSmoothOp_chart_eq (N : ℕ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (zonalSmoothOp N f).chart b p = sphereIntegral ((zonalKernel N b p) * f) := by
  simp only [zonalSmoothOp, LinearMap.smul_apply, SmoothSphereFn.smul_chart,
    zonalUnnormOp_chart_eq]
  change (((N : ℝ) + 1) / ((2 : ℝ) ^ N * sphereIntegral 1)) *
      sphereIntegralLM ((((2 : ℝ) ^ N) • (zonalCosine b p) ^ N) * f) =
    sphereIntegralLM ((zonalKernel N b p) * f)
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext b' p'
  simp only [zonalKernel, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]
  have h2 : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
  field_simp [h2, hV]

lemma zonalCosine_nonneg_and_one_sub (b : Bool) (p : Pt2) (b' : Bool) (p' : Pt2) :
    0 ≤ (zonalCosine b p).chart b' p' ∧
    (1 - zonalCosine b p).chart b' p' =
      (1 / 4 : ℝ) * ∑ a : Fin 3,
        ((SmoothSphereFn.sphereOmega a).chart b p -
         (SmoothSphereFn.sphereOmega a).chart b' p') ^ 2 := by
  have hv :
      ((SmoothSphereFn.sphereOmega 0).chart b p) ^ 2 +
      ((SmoothSphereFn.sphereOmega 1).chart b p) ^ 2 +
      ((SmoothSphereFn.sphereOmega 2).chart b p) ^ 2 = 1 := by
    have h := congrArg (fun g : SmoothSphereFn => g.chart b p) SmoothSphereFn.sphereOmega_sum_sq
    simpa [sq] using h
  have hw :
      ((SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
      ((SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
      ((SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2 = 1 := by
    have h := congrArg (fun g : SmoothSphereFn => g.chart b' p') SmoothSphereFn.sphereOmega_sum_sq
    simpa [sq] using h
  constructor
  · simp only [zonalCosine, SmoothSphereFn.smul_chart, SmoothSphereFn.add_chart,
      SmoothSphereFn.one_chart, Fin.sum_univ_three]
    have hsum_sq :
        0 ≤ ((SmoothSphereFn.sphereOmega 0).chart b p + (SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
            ((SmoothSphereFn.sphereOmega 1).chart b p + (SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
            ((SmoothSphereFn.sphereOmega 2).chart b p + (SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2 :=
      by positivity
    linarith
  · simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.one_chart, zonalCosine,
      SmoothSphereFn.smul_chart, SmoothSphereFn.add_chart, Fin.sum_univ_three]
    linear_combination -(1 / 4 : ℝ) * hv - (1 / 4 : ℝ) * hw

lemma zonalKernel_nonneg (N : ℕ) (b : Bool) (p : Pt2) (b' : Bool) (p' : Pt2) :
    0 ≤ (zonalKernel N b p).chart b' p' := by
  simp only [zonalKernel, SmoothSphereFn.smul_chart, SmoothSphereFn.pow_chart]
  have hV : 0 < sphereIntegral 1 := sphereIntegral_one_pos
  have hu : 0 ≤ (zonalCosine b p).chart b' p' := (zonalCosine_nonneg_and_one_sub b p b' p').1
  positivity

lemma sphereLap_zonalCosine_pow_succ (b : Bool) (p : Pt2) (n : ℕ) :
    sphereLap ((zonalCosine b p) ^ (n + 1)) =
      ((n : ℝ) + 1) • (((n : ℝ) + 1) • (zonalCosine b p) ^ n -
        ((n : ℝ) + 2) • (zonalCosine b p) ^ (n + 1)) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := killL_sphereOmega
  have hlap_u : sphereLap (zonalCosine b p) = 1 - (2 : ℝ) • zonalCosine b p := by
    simp only [zonalCosine, sphereLap_apply, Fin.sum_univ_three, map_smul, map_add,
      killL_one, h00, h01, h02, h10, h11, h12, h20, h21, h22, map_neg, smul_zero, smul_neg]
    ext b' p'
    simp; ring
  have hgrad_u :
      (∑ j : Fin 3, (killL j (zonalCosine b p)) ^ 2) =
      zonalCosine b p * (1 - zonalCosine b p) := by
    have hv :
        ((SmoothSphereFn.sphereOmega 0).chart b p) ^ 2 +
        ((SmoothSphereFn.sphereOmega 1).chart b p) ^ 2 +
        ((SmoothSphereFn.sphereOmega 2).chart b p) ^ 2 = 1 := by
      have h := congrArg (fun g : SmoothSphereFn => g.chart b p) SmoothSphereFn.sphereOmega_sum_sq
      simpa [sq] using h
    ext b' p'
    have hw :
        ((SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
        ((SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
        ((SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2 = 1 := by
      have h := congrArg (fun g : SmoothSphereFn => g.chart b' p') SmoothSphereFn.sphereOmega_sum_sq
      simpa [sq] using h
    have hvw :
        (((SmoothSphereFn.sphereOmega 0).chart b p) ^ 2 +
         ((SmoothSphereFn.sphereOmega 1).chart b p) ^ 2 +
         ((SmoothSphereFn.sphereOmega 2).chart b p) ^ 2) *
        (((SmoothSphereFn.sphereOmega 0).chart b' p') ^ 2 +
         ((SmoothSphereFn.sphereOmega 1).chart b' p') ^ 2 +
         ((SmoothSphereFn.sphereOmega 2).chart b' p') ^ 2) = 1 := by
      rw [hv, hw]; norm_num
    simp only [zonalCosine, Fin.sum_univ_three, map_smul, map_add,
      killL_one, h00, h01, h02, h10, h11, h12, h20, h21, h22, smul_zero, smul_neg,
      SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
      SmoothSphereFn.pow_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.neg_chart,
      SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart]
    linear_combination (1 / 4 : ℝ) * hvw
  cases n with
  | zero =>
    simp only [Nat.zero_eq, zero_add, pow_one, pow_zero, Nat.cast_zero, one_smul, hlap_u]
  | succ k =>
    have h2 : ∀ j : Fin 3,
        killL j (killL j ((zonalCosine b p) ^ (k + 2))) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) •
          ((zonalCosine b p) ^ k * (killL j (zonalCosine b p)) ^ 2) +
        ((k : ℝ) + 2) •
          ((zonalCosine b p) ^ (k + 1) * killL j (killL j (zonalCosine b p))) := by
      intro j
      rw [killL_pow_succ j (zonalCosine b p) (k + 1), map_smul,
          killL_mul, killL_pow_succ j (zonalCosine b p) k]
      ext b' p'
      simp [Nat.cast_succ, sq]
      ring
    rw [sphereLap_apply]
    simp_rw [h2]
    have hsum_eq :
        (∑ j : Fin 3,
          ((((k : ℝ) + 2) * ((k : ℝ) + 1)) •
            ((zonalCosine b p) ^ k * (killL j (zonalCosine b p)) ^ 2) +
          ((k : ℝ) + 2) •
            ((zonalCosine b p) ^ (k + 1) * killL j (killL j (zonalCosine b p))))) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) •
          ((zonalCosine b p) ^ k * ∑ j : Fin 3, (killL j (zonalCosine b p)) ^ 2) +
        ((k : ℝ) + 2) •
          ((zonalCosine b p) ^ (k + 1) * sphereLap (zonalCosine b p)) := by
      ext b' p'
      simp [sphereLap_apply, Fin.sum_univ_three]
      ring
    rw [hsum_eq, hgrad_u, hlap_u]
    ext b' p'
    simp [Nat.cast_succ, pow_succ]
    ring

/-- **Exact Telescoping Identity for Zonal Polynomial Operators**:
`T_n f - T_{n+1} f = -(1 / ((n + 1)(n + 2))) • T_{n+1} (Δ_γ f)` — wait: let's check sign:
`Δ_γ(u^{n+1}) = (n + 1)((n + 1) u^n - (n + 2) u^{n+1})`, so
`T_n f - T_{n+1} f = (1 / ((n + 1)(n + 2))) • T_{n+1} (Δ_γ f)`. -/
theorem zonalSmoothOp_telescoping (n : ℕ) (f : SmoothSphereFn) :
    zonalSmoothOp n f - zonalSmoothOp (n + 1) f =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • zonalSmoothOp (n + 1) (sphereLap f) := by
  ext b p
  simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, zonalSmoothOp_chart_eq]
  rw [← sphereIntegral_sphereLap_symm (zonalKernel (n + 1) b p) f]
  have hker :
      zonalKernel n b p - zonalKernel (n + 1) b p =
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • sphereLap (zonalKernel (n + 1) b p) := by
    simp only [zonalKernel, Nat.cast_succ, map_smul, sphereLap_zonalCosine_pow_succ]
    have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    ext b' p'
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    field_simp [hV, hn1, hn2]
    ring
  change sphereIntegralLM ((zonalKernel n b p) * f) -
      sphereIntegralLM ((zonalKernel (n + 1) b p) * f) =
    (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      sphereIntegralLM ((sphereLap (zonalKernel (n + 1) b p)) * f)
  rw [← map_sub, ← sub_mul, hker, smul_mul_assoc, map_smul, smul_eq_mul]

/-- **Mass Normalization `T_N 1 = 1` for All `N ∈ ℕ`** (zero trig integration!). -/
theorem zonalSmoothOp_one (N : ℕ) : zonalSmoothOp N 1 = 1 := by
  induction N with
  | zero =>
    ext b p
    simp only [zonalSmoothOp, Nat.cast_zero, zero_add, pow_zero, one_mul,
      LinearMap.smul_apply, zonalUnnormOp, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
    have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
    rw [div_mul_cancel₀ 1 hV, one_smul]
  | succ n ih =>
    have htel := zonalSmoothOp_telescoping n 1
    rw [sphereLap_one, map_zero, smul_zero, sub_eq_zero] at htel
    rw [← htel, ih]

/-- Pointwise Jensen inequality `(T_N f)² ≤ T_N (f²)` on `S²`. -/
lemma sq_zonalSmoothOp_le (N : ℕ) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    ((zonalSmoothOp N f).chart b p) ^ 2 ≤ (zonalSmoothOp N (f * f)).chart b p := by
  let B : ℝ := (zonalSmoothOp N f).chart b p
  let C : ℝ := (zonalSmoothOp N (f * f)).chart b p
  have h1 : sphereIntegral (zonalKernel N b p * 1) = 1 := by
    rw [← zonalSmoothOp_chart_eq N 1 b p, zonalSmoothOp_one]; rfl
  rw [mul_one] at h1
  let g : SmoothSphereFn := f - B • (1 : SmoothSphereFn)
  have hnn : 0 ≤ sphereIntegral (zonalKernel N b p * (g * g)) := by
    refine sphereIntegral_nonneg fun b' p' => mul_nonneg (zonalKernel_nonneg N b p b' p') ?_
    simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _
  have hexp :
      zonalKernel N b p * (g * g) =
        zonalKernel N b p * (f * f) - ((2 * B) • (zonalKernel N b p * f)) +
        (B ^ 2) • zonalKernel N b p := by
    ext b' p'; simp [g]; ring
  rw [hexp] at hnn
  have hlin :
      sphereIntegral (zonalKernel N b p * (f * f) - ((2 * B) • (zonalKernel N b p * f)) +
        (B ^ 2) • zonalKernel N b p) =
      C - 2 * B * B + B ^ 2 * 1 := by
    change sphereIntegralLM _ = _
    rw [map_add, map_sub, map_smul, map_smul]
    simp only [sphereIntegralLM_apply, smul_eq_mul, h1]
    dsimp [B, C]
    rw [zonalSmoothOp_chart_eq, zonalSmoothOp_chart_eq]
  linarith

/-- **`H^s(S²)` Contraction `⟨T_N f, T_N f⟩_s ≤ ⟨f, f⟩_s` for All `s, N ∈ ℕ`**. -/
theorem sphereSobolevInner_zonalSmoothOp_le (s N : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s (zonalSmoothOp N f) (zonalSmoothOp N f) ≤
      sphereSobolevInner s f f := by
  induction s generalizing f with
  | zero =>
    simp only [sphereSobolevInner]
    have hpt : sphereIntegral ((zonalSmoothOp N f) * (zonalSmoothOp N f)) ≤
        sphereIntegral (zonalSmoothOp N (f * f)) := by
      have hdiff : 0 ≤ sphereIntegral
          (zonalSmoothOp N (f * f) - (zonalSmoothOp N f) * (zonalSmoothOp N f)) := by
        refine sphereIntegral_nonneg fun b p => ?_
        have h := sq_zonalSmoothOp_le N f b p
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart]
        linarith
      have hsub : sphereIntegral (zonalSmoothOp N (f * f) - (zonalSmoothOp N f) * (zonalSmoothOp N f)) =
          sphereIntegral (zonalSmoothOp N (f * f)) -
            sphereIntegral ((zonalSmoothOp N f) * (zonalSmoothOp N f)) :=
        map_sub sphereIntegralLM _ _
      linarith
    have hmass : sphereIntegral (zonalSmoothOp N (f * f)) = sphereIntegral (f * f) := by
      rw [← mul_one (zonalSmoothOp N (f * f)), sphereIntegral_zonalSmoothOp_symm,
          zonalSmoothOp_one, mul_one]
    linarith
  | succ s ih =>
    simp only [sphereSobolevInner, killL_zonalSmoothOp_comm]
    refine add_le_add (ih f) (Finset.sum_le_sum fun j _ => ih (killL j f))

lemma one_sub_zonalCosine_same_chart (b : Bool) (q₁ q₂ : Pt2) :
    (1 - zonalCosine b q₁).chart b q₂ =
      ((q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2) / ((1 + normSq2 q₁) * (1 + normSq2 q₂)) := by
  have h1 : 1 + normSq2 q₁ ≠ 0 := one_add_normSq2_ne_zero q₁
  have h2 : 1 + normSq2 q₂ ≠ 0 := one_add_normSq2_ne_zero q₂
  cases b <;>
    (simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.one_chart, zonalCosine,
       SmoothSphereFn.smul_chart, SmoothSphereFn.add_chart, Fin.sum_univ_three]
     dsimp [SmoothSphereFn.sphereOmega, poleSign]
     apply eq_of_sub_eq_zero
     field_simp [h1, h2]
     unfold normSq2; ring)

lemma mem_box2_of_normSq2_le_four {q : Pt2} (hq : normSq2 q ≤ 4) :
    q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
  unfold normSq2 at hq
  exact ⟨⟨by nlinarith [sq_nonneg q.2], by nlinarith [sq_nonneg q.2]⟩,
         ⟨by nlinarith [sq_nonneg q.1], by nlinarith [sq_nonneg q.1]⟩⟩

lemma norm_pt2_sq_le_sum_sq (q₁ q₂ : Pt2) :
    ‖q₁ - q₂‖ ^ 2 ≤ (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2 := by
  have hdef : ‖q₁ - q₂‖ = max |q₁.1 - q₂.1| |q₁.2 - q₂.2| := rfl
  rw [hdef]
  rcases le_total |q₁.1 - q₂.1| |q₁.2 - q₂.2| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg (q₁.1 - q₂.1)]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg (q₁.2 - q₂.2)]

lemma exists_sq_sub_le_one_sub_zonalCosine (f : SmoothSphereFn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b b' : Bool) (p p' : Pt2),
      normSq2 p ≤ 2 → normSq2 p' ≤ 2 →
        (f.chart b p - f.chart b' p') ^ 2 ≤
          C * (1 - zonalCosine b p).chart b' p' := by
  let K : Set Pt2 := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_conv : Convex ℝ K := (convex_Icc (-2 : ℝ) 2).prod (convex_Icc (-2 : ℝ) 2)
  have hdf_cont : ∀ b : Bool, Continuous (fun q : Pt2 => ‖fderiv ℝ (f.chart b) q‖) := fun b =>
    ((f.smooth b).continuous_fderiv (by simp [smoothOrder])).norm
  obtain ⟨L_t, hL_t⟩ := hK_cpt.exists_bound_of_continuousOn (hdf_cont true).continuousOn
  obtain ⟨L_f, hL_f⟩ := hK_cpt.exists_bound_of_continuousOn (hdf_cont false).continuousOn
  obtain ⟨B_t, hB_t⟩ := hK_cpt.exists_bound_of_continuousOn (f.continuous_chart true).continuousOn
  obtain ⟨B_f, hB_f⟩ := hK_cpt.exists_bound_of_continuousOn (f.continuous_chart false).continuousOn
  let L : ℝ := max 0 (max L_t L_f)
  let B : ℝ := max 0 (max B_t B_f)
  have hL_nn : 0 ≤ L := le_max_left 0 _
  have hB_nn : 0 ≤ B := le_max_left 0 _
  have hL_bound : ∀ (b : Bool), ∀ q ∈ K, ‖fderiv ℝ (f.chart b) q‖ ≤ L := by
    intro b q hq
    cases b
    · have h1 := hL_f q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_right L_t L_f).trans (le_max_right 0 _))
    · have h1 := hL_t q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left L_t L_f).trans (le_max_right 0 _))
  have hB_bound : ∀ (b : Bool), ∀ q ∈ K, |f.chart b q| ≤ B := by
    intro b q hq
    cases b
    · have h1 := hB_f q hq
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_right B_t B_f).trans (le_max_right 0 _))
    · have h1 := hB_t q hq
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left B_t B_f).trans (le_max_right 0 _))
  have hlip : ∀ (b : Bool) {q₁ q₂ : Pt2}, q₁ ∈ K → q₂ ∈ K →
      (f.chart b q₁ - f.chart b q₂) ^ 2 ≤
        L ^ 2 * ((q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2) := by
    intro b q₁ q₂ hq₁ hq₂
    have hmvt : ‖f.chart b q₁ - f.chart b q₂‖ ≤ L * ‖q₁ - q₂‖ :=
      hK_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => f.differentiable_chart b z) (fun z hz => hL_bound b z hz) hq₂ hq₁
    rw [Real.norm_eq_abs] at hmvt
    have hsq1 : (f.chart b q₁ - f.chart b q₂) ^ 2 ≤ (L * ‖q₁ - q₂‖) ^ 2 := by
      rw [← sq_abs (f.chart b q₁ - f.chart b q₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmvt 2
    refine hsq1.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_pt2_sq_le_sum_sq q₁ q₂) (sq_nonneg L)
  refine ⟨15 * L ^ 2 + 256 * B ^ 2, by positivity, ?_⟩
  intro b b' p p' hp hp'
  have hpK : p ∈ K := mem_box2_of_normSq2_le_four (by linarith)
  have hp'K : p' ∈ K := mem_box2_of_normSq2_le_four (by linarith)
  have hu_nn : 0 ≤ (1 - zonalCosine b p).chart b' p' := by
    rw [(zonalCosine_nonneg_and_one_sub b p b' p').2]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  by_cases hbb : b = b'
  · subst hbb
    have h1 := hlip b hpK hp'K
    have hsame := one_sub_zonalCosine_same_chart b p p'
    have hden_pos : 0 < (1 + normSq2 p) * (1 + normSq2 p') :=
      mul_pos (one_add_normSq2_pos p) (one_add_normSq2_pos p')
    have hden_le : (1 + normSq2 p) * (1 + normSq2 p') ≤ 15 := by
      nlinarith [normSq2_nonneg p, normSq2_nonneg p']
    have hmul : ((p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2) / ((1 + normSq2 p) * (1 + normSq2 p')) *
        ((1 + normSq2 p) * (1 + normSq2 p')) = (p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2 :=
      div_mul_cancel₀ _ (ne_of_gt hden_pos)
    rw [← hsame] at hmul
    have hdist_le : (p.1 - p'.1) ^ 2 + (p.2 - p'.2) ^ 2 ≤
        15 * (1 - zonalCosine b p).chart b p' := by nlinarith
    nlinarith [sq_nonneg L, sq_nonneg B]
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp at hbb ⊢
    subst hb'
    by_cases hlow : (1 / 4 : ℝ) ≤ normSq2 p'
    · have hne : normSq2 p' ≠ 0 := ne_of_gt (by linarith)
      let q₂ : Pt2 := stereoTransition2 p'
      have hq₂_norm : normSq2 q₂ ≤ 4 := by
        dsimp [q₂]
        rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p')]
        linarith
      have hq₂K : q₂ ∈ K := mem_box2_of_normSq2_le_four hq₂_norm
      have hf_tr : f.chart (!b) p' = f.chart b q₂ := by
        dsimp [q₂]
        have h := f.transition_bool (!b) hne
        simpa using h.symm
      have hu_tr : (1 - zonalCosine b p).chart (!b) p' = (1 - zonalCosine b p).chart b q₂ := by
        dsimp [q₂]
        have h := (1 - zonalCosine b p).transition_bool (!b) hne
        simpa using h.symm
      rw [hf_tr, hu_tr]
      have h1 := hlip b hpK hq₂K
      have hsame := one_sub_zonalCosine_same_chart b p q₂
      have hden_pos : 0 < (1 + normSq2 p) * (1 + normSq2 q₂) :=
        mul_pos (one_add_normSq2_pos p) (one_add_normSq2_pos q₂)
      have hden_le : (1 + normSq2 p) * (1 + normSq2 q₂) ≤ 15 := by
        nlinarith [normSq2_nonneg p, normSq2_nonneg q₂]
      have hmul : ((p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2) / ((1 + normSq2 p) * (1 + normSq2 q₂)) *
          ((1 + normSq2 p) * (1 + normSq2 q₂)) = (p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2 :=
        div_mul_cancel₀ _ (ne_of_gt hden_pos)
      rw [← hsame] at hmul
      have hdist_le : (p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2 ≤
          15 * (1 - zonalCosine b p).chart b q₂ := by nlinarith
      nlinarith [sq_nonneg L, sq_nonneg B]
    · have hlt : normSq2 p' < 1 / 4 := not_le.mp hlow
      have hu_eq := (zonalCosine_nonneg_and_one_sub b p (!b) p').2
      have hu_ge_z :
          (1 / 4 : ℝ) * ((SmoothSphereFn.sphereOmega 2).chart b p -
            (SmoothSphereFn.sphereOmega 2).chart (!b) p') ^ 2 ≤
          (1 - zonalCosine b p).chart (!b) p' := by
        rw [hu_eq, Fin.sum_univ_three]
        nlinarith [sq_nonneg ((SmoothSphereFn.sphereOmega 0).chart b p -
                    (SmoothSphereFn.sphereOmega 0).chart (!b) p'),
                   sq_nonneg ((SmoothSphereFn.sphereOmega 1).chart b p -
                    (SmoothSphereFn.sphereOmega 1).chart (!b) p')]
      have hz_gap :
          (1 / 16 : ℝ) ≤ ((SmoothSphereFn.sphereOmega 2).chart b p -
            (SmoothSphereFn.sphereOmega 2).chart (!b) p') ^ 2 := by
        have hd1 : 0 < 1 + normSq2 p := one_add_normSq2_pos p
        have hd2 : 0 < 1 + normSq2 p' := one_add_normSq2_pos p'
        have hr1 : (-1 / 3 : ℝ) ≤ (1 - normSq2 p) / (1 + normSq2 p) := by
          rw [le_div_iff₀ hd1]; linarith
        have hr2 : (3 / 5 : ℝ) ≤ (1 - normSq2 p') / (1 + normSq2 p') := by
          rw [le_div_iff₀ hd2]; linarith
        cases b <;>
          (dsimp [SmoothSphereFn.sphereOmega, poleSign]
           ring_nf at hr1 hr2 ⊢
           nlinarith)
      have hu_lb : (1 / 64 : ℝ) ≤ (1 - zonalCosine b p).chart (!b) p' := by linarith
      have hf1 : |f.chart b p| ≤ B := hB_bound b p hpK
      have hf2 : |f.chart (!b) p'| ≤ B := hB_bound (!b) p' hp'K
      have hdiff_abs : |f.chart b p - f.chart (!b) p'| ≤ 2 * B := by
        have htri := abs_sub (f.chart b p) (f.chart (!b) p')
        linarith
      have hdiff_sq : (f.chart b p - f.chart (!b) p') ^ 2 ≤ 4 * B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
        rw [sq_abs] at h
        linarith
      nlinarith [sq_nonneg L, sq_nonneg B]

lemma sphereIntegral_zonalKernel_one_sub_zonalCosine (M : ℕ) (b : Bool) (p : Pt2) :
    sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) = 1 / ((M : ℝ) + 2) := by
  have h1 : sphereIntegral (zonalKernel M b p) = 1 := by
    have h := zonalSmoothOp_chart_eq M 1 b p
    rw [zonalSmoothOp_one, mul_one] at h
    exact h.symm
  have h2 : sphereIntegral (zonalKernel (M + 1) b p) = 1 := by
    have h := zonalSmoothOp_chart_eq (M + 1) 1 b p
    rw [zonalSmoothOp_one, mul_one] at h
    exact h.symm
  have hrel :
      zonalKernel M b p * zonalCosine b p =
        (((M : ℝ) + 1) / ((M : ℝ) + 2)) • zonalKernel (M + 1) b p := by
    ext b' p'
    simp only [zonalKernel, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.pow_chart, Nat.cast_succ, pow_succ]
    have hV : sphereIntegral 1 ≠ 0 := ne_of_gt sphereIntegral_one_pos
    have hM2 : (M : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hM2' : (M : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hV, hM2, hM2']
    ring
  have hexp :
      zonalKernel M b p * (1 - zonalCosine b p) =
        zonalKernel M b p - (((M : ℝ) + 1) / ((M : ℝ) + 2)) • zonalKernel (M + 1) b p := by
    rw [mul_sub, mul_one, hrel]
  rw [hexp]
  change sphereIntegralLM _ = _
  rw [map_sub, map_smul, sphereIntegralLM_apply, sphereIntegralLM_apply, smul_eq_mul, h1, h2]
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hM2]; ring

/-- Individual `H^s(S²)` convergence `⟨T_M f - f, T_M f - f⟩_s ≤ D_{f, s} / (M + 2)` for fixed `f`. -/
lemma exists_zonalSmoothOp_sub_self_bound (s : ℕ) (f : SmoothSphereFn) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℕ,
      sphereSobolevInner s (zonalSmoothOp M f - f) (zonalSmoothOp M f - f) ≤
        D / ((M : ℝ) + 2) := by
  induction s generalizing f with
  | zero =>
    obtain ⟨C, hC_nn, hC⟩ := exists_sq_sub_le_one_sub_zonalCosine f
    refine ⟨sphereIntegral 1 * C, mul_nonneg (le_of_lt sphereIntegral_one_pos) hC_nn, fun M => ?_⟩
    simp only [sphereSobolevInner]
    have hpt : ∀ (b : Bool) (p : Pt2), normSq2 p ≤ 2 →
        ((zonalSmoothOp M f - f).chart b p) ^ 2 ≤ C / ((M : ℝ) + 2) := by
      intro b p hp
      let c : ℝ := f.chart b p
      let g : SmoothSphereFn := f - c • (1 : SmoothSphereFn)
      have hTg : (zonalSmoothOp M g).chart b p = (zonalSmoothOp M f - f).chart b p := by
        dsimp [g, c]
        rw [map_sub, map_smul, zonalSmoothOp_one]
        simp
      rw [← hTg]
      have hcs : ((zonalSmoothOp M g).chart b p) ^ 2 ≤ (zonalSmoothOp M (g * g)).chart b p :=
        sq_zonalSmoothOp_le M g b p
      refine hcs.trans ?_
      rw [zonalSmoothOp_chart_eq]
      have hrew : C / ((M : ℝ) + 2) =
          C * sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) := by
        rw [sphereIntegral_zonalKernel_one_sub_zonalCosine]; ring
      rw [hrew]
      have hpull : C * sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) -
          sphereIntegral (zonalKernel M b p * (g * g)) =
          sphereIntegral (C • (zonalKernel M b p * (1 - zonalCosine b p)) -
            zonalKernel M b p * (g * g)) := by
        change C * sphereIntegralLM _ - sphereIntegralLM _ = sphereIntegralLM _
        rw [map_sub, map_smul, smul_eq_mul]
      suffices hge : 0 ≤ C * sphereIntegral (zonalKernel M b p * (1 - zonalCosine b p)) -
          sphereIntegral (zonalKernel M b p * (g * g)) by linarith
      rw [hpull]
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b' _ => MeasureTheory.integral_nonneg fun p' => ?_
      by_cases hp' : normSq2 p' ≤ 2
      · refine mul_nonneg (mul_nonneg (psiStereo2_nonneg p') ?_)
          (le_of_lt (roundAreaWeight2_pos p'))
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.mul_chart, g, c, SmoothSphereFn.one_chart, mul_one]
        have hK_nn : 0 ≤ (zonalKernel M b p).chart b' p' := zonalKernel_nonneg M b p b' p'
        have hbd := hC b b' p p' hp hp'
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.one_chart] at hbd
        have hsym : (f.chart b' p' - f.chart b p) ^ 2 = (f.chart b p - f.chart b' p') ^ 2 := by ring
        rw [← sq, hsym]
        nlinarith
      · have hge2 : 2 ≤ normSq2 p' := le_of_not_ge hp'
        rw [psiStereo2_eq_zero_of_ge hge2]; simp
    have hint_le :
        sphereIntegral ((zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) ≤
        sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn)) := by
      suffices hnn : 0 ≤ sphereIntegral
          ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn) -
            (zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) by
        have hsub : sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn) -
            (zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) =
          sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn)) -
            sphereIntegral ((zonalSmoothOp M f - f) * (zonalSmoothOp M f - f)) :=
          map_sub sphereIntegralLM _ _
        linarith
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
      by_cases hp : normSq2 p ≤ 2
      · have h1 := hpt b p hp
        simp only [SmoothSphereFn.sub_chart, sq] at h1
        have h2 : 0 ≤ psiStereo2 p := psiStereo2_nonneg p
        have h3 : 0 ≤ roundAreaWeight2 p := le_of_lt (roundAreaWeight2_pos p)
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.one_chart, SmoothSphereFn.mul_chart, mul_one]
        exact mul_nonneg (mul_nonneg h2 (by linarith)) h3
      · rw [psiStereo2_eq_zero_of_ge (le_of_not_ge hp)]; simp
    have hrhs : sphereIntegral ((C / ((M : ℝ) + 2)) • (1 : SmoothSphereFn)) =
        (sphereIntegral 1 * C) / ((M : ℝ) + 2) := by
      change sphereIntegralLM _ = _
      rw [map_smul, sphereIntegralLM_apply, smul_eq_mul]; ring
    linarith
  | succ s ih =>
    obtain ⟨D₀, hD₀_nn, hD₀⟩ := ih f
    obtain ⟨D₁, hD₁_nn, hD₁⟩ := ih (killL 0 f)
    obtain ⟨D₂, hD₂_nn, hD₂⟩ := ih (killL 1 f)
    obtain ⟨D₃, hD₃_nn, hD₃⟩ := ih (killL 2 f)
    refine ⟨D₀ + D₁ + D₂ + D₃, by positivity, fun M => ?_⟩
    simp only [sphereSobolevInner, Fin.sum_univ_three, map_sub, killL_zonalSmoothOp_comm]
    have b0 := hD₀ M
    have b1 := hD₁ M
    have b2 := hD₂ M
    have b3 := hD₃ M
    have hsplit : (D₀ + D₁ + D₂ + D₃) / ((M : ℝ) + 2) =
        D₀ / ((M : ℝ) + 2) + D₁ / ((M : ℝ) + 2) + D₂ / ((M : ℝ) + 2) + D₃ / ((M : ℝ) + 2) := by
      ring
    linarith

lemma sqrt_sphereSobolevInner_triangle (s : ℕ) (u v : SmoothSphereFn) :
    Real.sqrt (sphereSobolevInner s (u + v) (u + v)) ≤
      Real.sqrt (sphereSobolevInner s u u) + Real.sqrt (sphereSobolevInner s v v) := by
  have hu := sphereSobolevInner_self_nonneg s u
  have hv := sphereSobolevInner_self_nonneg s v
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv,
      sphereSobolevInner_add_left, sphereSobolevInner_add_right, sphereSobolevInner_add_right,
      sphereSobolevInner_comm s v u]
  have hcs := sphereSobolevInner_cauchy_schwarz s u v
  have habs : sphereSobolevInner s u v ≤
      Real.sqrt (sphereSobolevInner s u u) * Real.sqrt (sphereSobolevInner s v v) := by
    rw [← Real.sqrt_mul hu]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  linarith

/-- Finite-horizon telescoping bound
`√⟨T_N f - T_{N+K} f, T_N f - T_{N+K} f⟩_s ≤ (1/(N+1) - 1/(N+K+1)) √⟨Δ_γ f, Δ_γ f⟩_s`. -/
lemma sqrt_sphereSobolevInner_zonalSmoothOp_telescoping (s N K : ℕ) (f : SmoothSphereFn) :
    Real.sqrt (sphereSobolevInner s
      (zonalSmoothOp N f - zonalSmoothOp (N + K) f)
      (zonalSmoothOp N f - zonalSmoothOp (N + K) f)) ≤
    (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) *
      Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hsplit :
        zonalSmoothOp N f - zonalSmoothOp (N + (K + 1)) f =
        (zonalSmoothOp N f - zonalSmoothOp (N + K) f) +
        (zonalSmoothOp (N + K) f - zonalSmoothOp (N + K + 1) f) := by
      have : N + (K + 1) = N + K + 1 := by omega
      rw [this]; abel
    rw [hsplit]
    refine (sqrt_sphereSobolevInner_triangle s _ _).trans ?_
    have htel := zonalSmoothOp_telescoping (N + K) f
    rw [htel]
    let c : ℝ := 1 / ((((N + K : ℕ) : ℝ) + 1) * (((N + K : ℕ) : ℝ) + 2))
    have hc_pos : 0 ≤ c := by dsimp [c]; positivity
    have hterm :
        Real.sqrt (sphereSobolevInner s
          (c • zonalSmoothOp (N + K + 1) (sphereLap f))
          (c • zonalSmoothOp (N + K + 1) (sphereLap f))) ≤
        c * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by
      rw [sphereSobolevInner_smul_left, sphereSobolevInner_smul_right, ← mul_assoc, ← sq,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sphereSobolevInner_zonalSmoothOp_le s (N + K + 1) (sphereLap f)))
        hc_pos
    have hfrac :
        (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) + c =
        1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + ((K + 1 : ℕ) : ℝ) + 1) := by
      dsimp [c]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + (K : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (N : ℝ) + (K : ℝ) + 2 ≠ 0 := by positivity
      have h4 : (N : ℝ) + ((K : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
      ring
    calc Real.sqrt (sphereSobolevInner s (zonalSmoothOp N f - zonalSmoothOp (N + K) f) _) +
            Real.sqrt (sphereSobolevInner s (c • zonalSmoothOp (N + K + 1) (sphereLap f)) _)
        ≤ (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) *
            Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) +
          c * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) :=
          add_le_add ih hterm
      _ = ((1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + (K : ℝ) + 1)) + c) *
            Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by ring
      _ = (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + ((K + 1 : ℕ) : ℝ) + 1)) *
            Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by rw [hfrac]

/-- **Uniform Quantitative Zonal Polynomial Approximation Bound**:
For ALL `s, N ∈ ℕ` and ALL `f ∈ SmoothSphereFn` (uniformly in `f`!),
`⟨T_N f - f, T_N f - f⟩_s ≤ (4 / (N + 1)²) ⟨f, f⟩_{s+2}`. -/
theorem sphereSobolevInner_zonalSmoothOp_sub_le (s N : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f) ≤
      (4 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner (s + 2) f f := by
  have hsqrt_le :
      Real.sqrt (sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f)) ≤
        (1 / ((N : ℝ) + 1)) * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) := by
    obtain ⟨D, hD_nn, hD⟩ := exists_zonalSmoothOp_sub_self_bound s f
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (D / ε ^ 2)
    have hsplit :
        zonalSmoothOp N f - f =
        (zonalSmoothOp N f - zonalSmoothOp (N + K) f) + (zonalSmoothOp (N + K) f - f) := by
      abel
    calc Real.sqrt (sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f))
        ≤ Real.sqrt (sphereSobolevInner s
            (zonalSmoothOp N f - zonalSmoothOp (N + K) f)
            (zonalSmoothOp N f - zonalSmoothOp (N + K) f)) +
          Real.sqrt (sphereSobolevInner s
            (zonalSmoothOp (N + K) f - f)
            (zonalSmoothOp (N + K) f - f)) := by
            conv_lhs => rw [hsplit]
            exact sqrt_sphereSobolevInner_triangle s _ _
      _ ≤ (1 / ((N : ℝ) + 1)) * Real.sqrt (sphereSobolevInner s (sphereLap f) (sphereLap f)) +
          ε := by
          refine add_le_add ?_ ?_
          · refine (sqrt_sphereSobolevInner_zonalSmoothOp_telescoping s N K f).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hpos : 0 ≤ 1 / ((N : ℝ) + (K : ℝ) + 1) := by positivity
            linarith
          · refine (Real.sqrt_le_sqrt (hD (N + K))).trans ?_
            refine Real.sqrt_le_iff.mpr ⟨le_of_lt hε, ?_⟩
            have hden_pos : 0 < ((N + K : ℕ) : ℝ) + 2 := by positivity
            rw [div_le_iff₀ hden_pos]
            have hK_lt : D < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hK
            push_cast
            nlinarith [sq_pos_of_pos hε]
  have hsq :
      sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f) ≤
        (1 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner s (sphereLap f) (sphereLap f) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (sphereSobolevInner_self_nonneg s _), mul_pow,
        Real.sq_sqrt (sphereSobolevInner_self_nonneg s _)] at h1
    simpa [one_div] using h1
  have hlap_le :
      sphereSobolevInner s (sphereLap f) (sphereLap f) ≤ 4 * sphereSobolevInner (s + 2) f f := by
    have hrew : sphereLap f = f - (f - sphereLap f) := by abel
    have hsum_nn := sphereSobolevInner_self_nonneg s (f + (f - sphereLap f))
    have h1 : sphereSobolevInner s (f - (f - sphereLap f)) (f - (f - sphereLap f)) +
        sphereSobolevInner s (f + (f - sphereLap f)) (f + (f - sphereLap f)) =
        2 * sphereSobolevInner s f f + 2 * sphereSobolevInner s (f - sphereLap f) (f - sphereLap f) := by
      simp only [sphereSobolevInner_sub_left, sphereSobolevInner_sub_right,
        sphereSobolevInner_add_left, sphereSobolevInner_add_right]
      ring
    rw [sphereSobolevInner_oneSubLap_isometry s f f] at h1
    have hmono := sphereSobolevInner_mono (by omega : s ≤ s + 2) f
    rw [hrew]
    linarith
  calc sphereSobolevInner s (zonalSmoothOp N f - f) (zonalSmoothOp N f - f)
      ≤ (1 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner s (sphereLap f) (sphereLap f) := hsq
    _ ≤ (1 / ((N : ℝ) + 1) ^ 2) * (4 * sphereSobolevInner (s + 2) f f) :=
        mul_le_mul_of_nonneg_left hlap_le (by positivity)
    _ = (4 / ((N : ℝ) + 1) ^ 2) * sphereSobolevInner (s + 2) f f := by ring


/-! ### 3. Global `S²` Sobolev Hilbert Scale `SphereH s`, Rellich–Kondrachov Compactness, and Elliptic Shift -/

/-- Pre-Hilbert wrapper around `SmoothSphereFn` equipped with the `s`-th `SO(3)` Sobolev inner
product `sphereSobolevInner s`. -/
@[ext]
structure SpherePreH (s : ℕ) where
  /-- Underlying global smooth function on `S²`. -/
  val : SmoothSphereFn

namespace SpherePreH

instance (s : ℕ) : Zero (SpherePreH s) := ⟨⟨0⟩⟩
instance (s : ℕ) : Add (SpherePreH s) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance (s : ℕ) : Neg (SpherePreH s) := ⟨fun u => ⟨-u.val⟩⟩
instance (s : ℕ) : Sub (SpherePreH s) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance (s : ℕ) : SMul ℕ (SpherePreH s) := ⟨fun n u => ⟨n • u.val⟩⟩
instance (s : ℕ) : SMul ℤ (SpherePreH s) := ⟨fun z u => ⟨z • u.val⟩⟩
instance (s : ℕ) : SMul ℝ (SpherePreH s) := ⟨fun c u => ⟨c • u.val⟩⟩

@[simp] lemma zero_val (s : ℕ) : (0 : SpherePreH s).val = 0 := rfl
@[simp] lemma add_val (s : ℕ) (u v : SpherePreH s) : (u + v).val = u.val + v.val := rfl
@[simp] lemma neg_val (s : ℕ) (u : SpherePreH s) : (-u).val = -u.val := rfl
@[simp] lemma sub_val (s : ℕ) (u v : SpherePreH s) : (u - v).val = u.val - v.val := rfl
@[simp] lemma smul_val (s : ℕ) (c : ℝ) (u : SpherePreH s) : (c • u).val = c • u.val := rfl

instance (s : ℕ) : AddCommGroup (SpherePreH s) where
  add_assoc u v w := SpherePreH.ext (add_assoc u.val v.val w.val)
  zero_add u := SpherePreH.ext (zero_add u.val)
  add_zero u := SpherePreH.ext (add_zero u.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := SpherePreH.ext (zero_smul ℕ u.val)
  nsmul_succ n u := SpherePreH.ext (succ_nsmul u.val n)
  neg_add_cancel u := SpherePreH.ext (neg_add_cancel u.val)
  sub_eq_add_neg u v := SpherePreH.ext (sub_eq_add_neg u.val v.val)
  zsmul z u := ⟨z • u.val⟩
  zsmul_zero' u := SpherePreH.ext (zero_zsmul u.val)
  zsmul_succ' n u := SpherePreH.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := SpherePreH.ext (SubNegMonoid.zsmul_neg' n u.val)
  add_comm u v := SpherePreH.ext (add_comm u.val v.val)

instance (s : ℕ) : Module ℝ (SpherePreH s) where
  one_smul u := SpherePreH.ext (one_smul ℝ u.val)
  mul_smul a b u := SpherePreH.ext (mul_smul a b u.val)
  smul_zero a := SpherePreH.ext (smul_zero a)
  smul_add a u v := SpherePreH.ext (smul_add a u.val v.val)
  add_smul a b u := SpherePreH.ext (add_smul a b u.val)
  zero_smul u := SpherePreH.ext (zero_smul ℝ u.val)

/-- `InnerProductSpace.Core` structure on `SpherePreH s` from `sphereSobolevInner s`. -/
@[instance_reducible]
def innerCore (s : ℕ) : InnerProductSpace.Core ℝ (SpherePreH s) where
  inner u v := sphereSobolevInner s u.val v.val
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact sphereSobolevInner_comm s v.val u.val
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact sphereSobolevInner_self_nonneg s u.val
  add_left u v w := sphereSobolevInner_add_left s u.val v.val w.val
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial]
    exact sphereSobolevInner_smul_left s c u.val v.val
  definite u hu := SpherePreH.ext ((sphereSobolevInner_self_eq_zero_iff s u.val).mp hu)

noncomputable instance (s : ℕ) : NormedAddCommGroup (SpherePreH s) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SpherePreH s) _ _ _ (innerCore s)

noncomputable instance (s : ℕ) : InnerProductSpace ℝ (SpherePreH s) :=
  InnerProductSpace.ofCore (innerCore s).toCore

lemma inner_def (s : ℕ) (u v : SpherePreH s) :
    inner ℝ u v = sphereSobolevInner s u.val v.val := rfl

lemma norm_sq_eq (s : ℕ) (u : SpherePreH s) :
    ‖u‖ ^ 2 = sphereSobolevInner s u.val u.val := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

lemma norm_eq_sqrt (s : ℕ) (u : SpherePreH s) :
    ‖u‖ = Real.sqrt (sphereSobolevInner s u.val u.val) := by
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_eq]

/-- Linear packaging `SmoothSphereFn →ₗ[ℝ] SpherePreH s`. -/
def ofSmoothLM (s : ℕ) : SmoothSphereFn →ₗ[ℝ] SpherePreH s where
  toFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SpherePreH

/-- **Global `S²` Sobolev Hilbert Space `H^s(S²)` (`s ∈ ℕ`)**, defined as the uniform/metric
Hilbert-space completion of `(SmoothSphereFn, sphereSobolevInner s)`. -/
abbrev SphereH (s : ℕ) : Type :=
  UniformSpace.Completion (SpherePreH s)

/-- Canonical linear isometry `SpherePreH s →ₗᵢ[ℝ] SphereH s` with dense range. -/
noncomputable def preToSphereHLI (s : ℕ) : SpherePreH s →ₗᵢ[ℝ] SphereH s :=
  UniformSpace.Completion.toComplₗᵢ

/-- Canonical linear embedding `SmoothSphereFn →ₗ[ℝ] SphereH s` with dense range. -/
noncomputable def smoothToSphereHLM (s : ℕ) : SmoothSphereFn →ₗ[ℝ] SphereH s :=
  (preToSphereHLI s).toLinearMap.comp (SpherePreH.ofSmoothLM s)

/-- Shorthand coercion `SmoothSphereFn → SphereH s`. -/
noncomputable def smoothToSphereH (s : ℕ) (f : SmoothSphereFn) : SphereH s :=
  smoothToSphereHLM s f

@[simp] lemma smoothToSphereHLM_apply (s : ℕ) (f : SmoothSphereFn) :
    smoothToSphereHLM s f = smoothToSphereH s f := rfl

lemma smoothToSphereH_add (s : ℕ) (f g : SmoothSphereFn) :
    smoothToSphereH s (f + g) = smoothToSphereH s f + smoothToSphereH s g :=
  map_add (smoothToSphereHLM s) f g

lemma smoothToSphereH_sub (s : ℕ) (f g : SmoothSphereFn) :
    smoothToSphereH s (f - g) = smoothToSphereH s f - smoothToSphereH s g :=
  map_sub (smoothToSphereHLM s) f g

lemma smoothToSphereH_smul (s : ℕ) (c : ℝ) (f : SmoothSphereFn) :
    smoothToSphereH s (c • f) = c • smoothToSphereH s f :=
  map_smul (smoothToSphereHLM s) c f

@[simp] lemma smoothToSphereH_zero (s : ℕ) :
    smoothToSphereH s 0 = 0 :=
  map_zero (smoothToSphereHLM s)

lemma inner_smoothToSphereH (s : ℕ) (f g : SmoothSphereFn) :
    inner ℝ (smoothToSphereH s f) (smoothToSphereH s g) = sphereSobolevInner s f g := by
  unfold smoothToSphereH smoothToSphereHLM
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, SpherePreH.ofSmoothLM,
    LinearMap.coe_mk, AddHom.coe_mk, (preToSphereHLI s).inner_map_map]
  rfl

lemma norm_smoothToSphereH (s : ℕ) (f : SmoothSphereFn) :
    ‖smoothToSphereH s f‖ = Real.sqrt (sphereSobolevInner s f f) := by
  unfold smoothToSphereH smoothToSphereHLM
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, SpherePreH.ofSmoothLM,
    LinearMap.coe_mk, AddHom.coe_mk, (preToSphereHLI s).norm_map, SpherePreH.norm_eq_sqrt]

lemma norm_sq_smoothToSphereH (s : ℕ) (f : SmoothSphereFn) :
    ‖smoothToSphereH s f‖ ^ 2 = sphereSobolevInner s f f := by
  rw [norm_smoothToSphereH, Real.sq_sqrt (sphereSobolevInner_self_nonneg s f)]

lemma smoothToSphereH_injective (s : ℕ) : Function.Injective (smoothToSphereH s) := by
  intro f g hfg
  have h0 : ‖smoothToSphereH s (f - g)‖ ^ 2 = 0 := by
    rw [smoothToSphereH_sub, hfg, sub_self, norm_zero, sq, mul_zero]
  rw [norm_sq_smoothToSphereH, sphereSobolevInner_self_eq_zero_iff] at h0
  exact sub_eq_zero.mp h0

lemma denseRange_smoothToSphereH (s : ℕ) : DenseRange (smoothToSphereH s) := by
  have hd : DenseRange (UniformSpace.Completion.coe' : SpherePreH s → SphereH s) :=
    UniformSpace.Completion.denseRange_coe
  have hsurj : Function.Surjective (SpherePreH.mk : SmoothSphereFn → SpherePreH s) :=
    fun u => ⟨u.val, rfl⟩
  exact hd.comp hsurj.denseRange (UniformSpace.Completion.continuous_coe (SpherePreH s))

/-- Two continuous maps out of `SphereH s` into a Hausdorff space agree everywhere as soon as
they agree on `smoothToSphereH s f` for all `f ∈ SmoothSphereFn`. -/
lemma eq_of_smoothToSphereH_eq {F : Type*} [TopologicalSpace F] [T2Space F] {s : ℕ}
    {Φ₁ Φ₂ : SphereH s → F} (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (heq : ∀ f : SmoothSphereFn, Φ₁ (smoothToSphereH s f) = Φ₂ (smoothToSphereH s f)) :
    Φ₁ = Φ₂ :=
  (denseRange_smoothToSphereH s).equalizer h₁ h₂ (funext heq)

lemma clm_eq_of_smoothToSphereH_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ}
    {L₁ L₂ : SphereH s →L[ℝ] F}
    (heq : ∀ f : SmoothSphereFn, L₁ (smoothToSphereH s f) = L₂ (smoothToSphereH s f)) :
    L₁ = L₂ :=
  DFunLike.coe_injective (eq_of_smoothToSphereH_eq L₁.continuous L₂.continuous heq)

/-- If a continuous map `Φ : SphereH s → ℝ` is `≤ 0` on `smoothToSphereH s f` for all
`f ∈ SmoothSphereFn`, it is `≤ 0` on all of `SphereH s`. -/
lemma le_of_smoothToSphereH_le {s : ℕ} {Φ₁ Φ₂ : SphereH s → ℝ}
    (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (hle : ∀ f : SmoothSphereFn, Φ₁ (smoothToSphereH s f) ≤ Φ₂ (smoothToSphereH s f)) :
    ∀ u : SphereH s, Φ₁ u ≤ Φ₂ u := by
  have hcl : IsClosed {u : SphereH s | Φ₁ u ≤ Φ₂ u} := isClosed_le h₁ h₂
  have hsub : Set.range (smoothToSphereH s) ⊆ {u : SphereH s | Φ₁ u ≤ Φ₂ u} := by
    rintro _ ⟨f, rfl⟩; exact hle f
  have huniv : closure (Set.range (smoothToSphereH s)) = Set.univ :=
    (denseRange_smoothToSphereH s).closure_eq
  intro u
  have hmem : u ∈ closure (Set.range (smoothToSphereH s)) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hmem

/-- Universal continuous linear extension of an `ℝ`-linear operator
`T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn` satisfying
`⟨T f, T f⟩_r ≤ C² ⟨f, f⟩_s` (`C ≥ 0`) to `SphereH s →L[ℝ] SphereH r` with operator norm `≤ C`. -/
noncomputable def extendSmoothCLM (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f) :
    SphereH s →L[ℝ] SphereH r :=
  let valLM : SpherePreH s →ₗ[ℝ] SmoothSphereFn :=
    { toFun := SpherePreH.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T_pre_lin : SpherePreH s →ₗ[ℝ] SphereH r :=
    (smoothToSphereHLM r).comp (T.comp valLM)
  let T_pre : SpherePreH s →L[ℝ] SphereH r :=
    T_pre_lin.mkContinuous C fun u => by
      have hsq : ‖T_pre_lin u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        change ‖smoothToSphereH r (T u.val)‖ ^ 2 ≤ (C * ‖u‖) ^ 2
        rw [norm_sq_smoothToSphereH, mul_pow, SpherePreH.norm_sq_eq]
        exact hbound u.val
      have habs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hC (norm_nonneg u))] at habs
  T_pre.extend (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)

@[simp] lemma extendSmoothCLM_smooth (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f)
    (f : SmoothSphereFn) :
    extendSmoothCLM s r T C hC hbound (smoothToSphereH s f) = smoothToSphereH r (T f) := by
  unfold extendSmoothCLM
  dsimp only
  have hd : DenseRange (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s) :=
    UniformSpace.Completion.denseRange_coe
  have hui : IsUniformInducing (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s) :=
    UniformSpace.Completion.isUniformInducing_coe (SpherePreH s)
  have hcoe :
      smoothToSphereH s f =
      (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s) ⟨f⟩ := rfl
  rw [hcoe, ContinuousLinearMap.extend_eq _ hd hui]
  rfl

lemma norm_extendSmoothCLM_apply_le (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f)
    (u : SphereH s) :
    ‖extendSmoothCLM s r T C hC hbound u‖ ≤ C * ‖u‖ := by
  let L := extendSmoothCLM s r T C hC hbound
  refine le_of_smoothToSphereH_le (continuous_norm.comp L.continuous)
    (continuous_const.mul continuous_norm) (fun f => ?_) u
  dsimp [L]
  rw [extendSmoothCLM_smooth]
  have hsq : ‖smoothToSphereH r (T f)‖ ^ 2 ≤ (C * ‖smoothToSphereH s f‖) ^ 2 := by
    rw [norm_sq_smoothToSphereH, mul_pow, norm_sq_smoothToSphereH]
    exact hbound f
  have habs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hC (norm_nonneg _))] at habs

lemma opNorm_extendSmoothCLM_le (s r : ℕ) (T : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothSphereFn,
      sphereSobolevInner r (T f) (T f) ≤ C ^ 2 * sphereSobolevInner s f f) :
    ‖extendSmoothCLM s r T C hC hbound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (norm_extendSmoothCLM_apply_le s r T C hC hbound)

/-! #### Canonical Sobolev Embeddings `sphereIncl`, `killLH`, `sphereLapH`, and `oneSubSphereLapEquiv` -/

/-- Canonical continuous Sobolev inclusion `H^s(S²) →L[ℝ] H^r(S²)` for `r ≤ s`. -/
noncomputable def sphereIncl (s r : ℕ) (hrs : r ≤ s) : SphereH s →L[ℝ] SphereH r :=
  extendSmoothCLM s r LinearMap.id 1 zero_le_one fun f => by
    simpa using sphereSobolevInner_mono hrs f

@[simp] lemma sphereIncl_smooth (s r : ℕ) (hrs : r ≤ s) (f : SmoothSphereFn) :
    sphereIncl s r hrs (smoothToSphereH s f) = smoothToSphereH r f :=
  extendSmoothCLM_smooth s r LinearMap.id 1 zero_le_one _ f

lemma norm_sphereIncl_le (s r : ℕ) (hrs : r ≤ s) (u : SphereH s) :
    ‖sphereIncl s r hrs u‖ ≤ ‖u‖ := by
  unfold sphereIncl
  simpa using norm_extendSmoothCLM_apply_le s r LinearMap.id 1 zero_le_one _ u

lemma opNorm_sphereIncl_le (s r : ℕ) (hrs : r ≤ s) :
    ‖sphereIncl s r hrs‖ ≤ 1 :=
  opNorm_extendSmoothCLM_le s r LinearMap.id 1 zero_le_one _

@[simp] lemma sphereIncl_self (s : ℕ) :
    sphereIncl s s (le_refl s) = ContinuousLinearMap.id ℝ (SphereH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma sphereIncl_comp (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) :
    (sphereIncl r t htr).comp (sphereIncl s r hrs) = sphereIncl s t (htr.trans hrs) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

@[simp] lemma sphereIncl_comp_apply (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) (u : SphereH s) :
    sphereIncl r t htr (sphereIncl s r hrs u) = sphereIncl s t (htr.trans hrs) u := by
  rw [← ContinuousLinearMap.comp_apply, sphereIncl_comp]

/-- **Injectivity of `sphereIncl s r` for All `r ≤ s`**:
Proved via the duality identity `⟨u, g⟩_{r+1} = ⟨incl u, (1 - Δ_γ) g⟩_r` against dense smooth `g`. -/
theorem sphereIncl_injective (s r : ℕ) (hrs : r ≤ s) :
    Function.Injective (sphereIncl s r hrs) := by
  have hstep : ∀ m : ℕ, Function.Injective (sphereIncl (m + 1) m (Nat.le_succ m)) := by
    intro m u₁ u₂ hu_eq
    let u := u₁ - u₂
    have hu : sphereIncl (m + 1) m (Nat.le_succ m) u = 0 := by
      dsimp [u]; rw [map_sub, hu_eq, sub_self]
    have hshift : ∀ g : SmoothSphereFn,
        inner ℝ u (smoothToSphereH (m + 1) g) =
          inner ℝ (sphereIncl (m + 1) m (Nat.le_succ m) u)
            (smoothToSphereH m (g - sphereLap g)) := by
      intro g
      let Φ₁ : SphereH (m + 1) → ℝ := fun v => inner ℝ v (smoothToSphereH (m + 1) g)
      let Φ₂ : SphereH (m + 1) → ℝ := fun v =>
        inner ℝ (sphereIncl (m + 1) m (Nat.le_succ m) v) (smoothToSphereH m (g - sphereLap g))
      have h1 : Continuous Φ₁ := continuous_id.inner continuous_const
      have h2 : Continuous Φ₂ := (sphereIncl (m + 1) m _).continuous.inner continuous_const
      exact congrFun (eq_of_smoothToSphereH_eq h1 h2 fun f => by
        dsimp [Φ₁, Φ₂]
        rw [sphereIncl_smooth, inner_smoothToSphereH, inner_smoothToSphereH]
        exact sphereSobolevInner_succ_eq_right m f g) u
    have horth : ∀ v : SphereH (m + 1), inner ℝ u v = 0 := by
      let Ψ : SphereH (m + 1) → ℝ := fun v => inner ℝ u v
      have hΨ : Continuous Ψ := continuous_const.inner continuous_id
      intro v
      exact congrFun (eq_of_smoothToSphereH_eq hΨ continuous_const fun g => by
        dsimp [Ψ]
        rw [hshift g, hu, inner_zero_left]) v
    have hu0 : u = 0 := inner_self_eq_zero.mp (horth u)
    exact sub_eq_zero.mp hu0
  induction hrs with
  | refl =>
    intro u₁ u₂ h
    simpa [sphereIncl_self] using h
  | @step m hrm ih =>
    have hcomp : (sphereIncl (m + 1) r (Nat.le_succ_of_le hrm) : SphereH (m + 1) → SphereH r) =
        (sphereIncl m r hrm) ∘ (sphereIncl (m + 1) m (Nat.le_succ m)) := by
      rw [← ContinuousLinearMap.coe_comp, sphereIncl_comp]
    rw [hcomp]
    exact ih.comp (hstep m)

/-- Continuous Killing derivation `L_j : H^{s+1}(S²) →L[ℝ] H^s(S²)` (`j ∈ Fin 3`). -/
noncomputable def killLH (j : Fin 3) (s : ℕ) : SphereH (s + 1) →L[ℝ] SphereH s :=
  extendSmoothCLM (s + 1) s (killL j) 1 zero_le_one fun f => by
    simpa using sphereSobolevInner_killL_le_succ s j f

@[simp] lemma killLH_smooth (j : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    killLH j s (smoothToSphereH (s + 1) f) = smoothToSphereH s (killL j f) :=
  extendSmoothCLM_smooth (s + 1) s (killL j) 1 zero_le_one _ f

lemma norm_killLH_le (j : Fin 3) (s : ℕ) (u : SphereH (s + 1)) :
    ‖killLH j s u‖ ≤ ‖u‖ := by
  unfold killLH
  simpa using norm_extendSmoothCLM_apply_le (s + 1) s (killL j) 1 zero_le_one _ u

lemma killLH_comp_sphereIncl (j : Fin 3) (s r : ℕ) (hrs : r ≤ s) :
    (killLH j r).comp (sphereIncl (s + 1) (r + 1) (Nat.succ_le_succ hrs)) =
      (sphereIncl s r hrs).comp (killLH j s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

/-- All-order skew-symmetry `⟨L_j u, incl v⟩_s = -⟨incl u, L_j v⟩_s` for `u, v ∈ H^{s+1}(S²)`. -/
theorem inner_killLH_skew (j : Fin 3) (s : ℕ) (u v : SphereH (s + 1)) :
    inner ℝ (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) v) =
      -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) u) (killLH j s v) := by
  have h_smooth_v : ∀ g : SmoothSphereFn,
      inner ℝ (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) (smoothToSphereH (s + 1) g)) =
        -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) u)
          (killLH j s (smoothToSphereH (s + 1) g)) := by
    intro g
    let Φ₁ : SphereH (s + 1) → ℝ := fun w =>
      inner ℝ (killLH j s w) (sphereIncl (s + 1) s (Nat.le_succ s) (smoothToSphereH (s + 1) g))
    let Φ₂ : SphereH (s + 1) → ℝ := fun w =>
      -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) w) (killLH j s (smoothToSphereH (s + 1) g))
    refine congrFun (eq_of_smoothToSphereH_eq
      ((killLH j s).continuous.inner continuous_const)
      (((sphereIncl (s + 1) s _).continuous.inner continuous_const).neg) fun f => ?_) u
    dsimp [Φ₁, Φ₂]
    simp only [killLH_smooth, sphereIncl_smooth, inner_smoothToSphereH]
    exact sphereSobolevInner_killL_skew s j f g
  let Ψ₁ : SphereH (s + 1) → ℝ := fun w =>
    inner ℝ (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) w)
  let Ψ₂ : SphereH (s + 1) → ℝ := fun w =>
    -inner ℝ (sphereIncl (s + 1) s (Nat.le_succ s) u) (killLH j s w)
  exact congrFun (eq_of_smoothToSphereH_eq
    (continuous_const.inner (sphereIncl (s + 1) s _).continuous)
    ((continuous_const.inner (killLH j s).continuous).neg) h_smooth_v) v

/-- Norm decomposition `‖u‖_{H^{s+1}}² = ‖incl u‖_{H^s}² + ∑_{j=0}^2 ‖L_j u‖_{H^s}²` on `SphereH (s + 1)`. -/
theorem norm_sq_sphereH_succ (s : ℕ) (u : SphereH (s + 1)) :
    ‖u‖ ^ 2 = ‖sphereIncl (s + 1) s (Nat.le_succ s) u‖ ^ 2 +
      ∑ j : Fin 3, ‖killLH j s u‖ ^ 2 := by
  let Φ₁ : SphereH (s + 1) → ℝ := fun w => ‖w‖ ^ 2
  let Φ₂ : SphereH (s + 1) → ℝ := fun w =>
    ‖sphereIncl (s + 1) s (Nat.le_succ s) w‖ ^ 2 + ∑ j : Fin 3, ‖killLH j s w‖ ^ 2
  have h1 : Continuous Φ₁ := continuous_norm.pow 2
  have h2 : Continuous Φ₂ :=
    ((continuous_norm.comp (sphereIncl (s + 1) s _).continuous).pow 2).add
      (continuous_finsetSum _ fun j _ => (continuous_norm.comp (killLH j s).continuous).pow 2)
  exact congrFun (eq_of_smoothToSphereH_eq h1 h2 fun f => by
    dsimp [Φ₁, Φ₂]
    simp only [sphereIncl_smooth, killLH_smooth, norm_sq_smoothToSphereH]
    rfl) u

/-- Continuous spherical Laplacian `Δ_γ = ∑_{j=0}^2 L_j² : H^{s+2}(S²) →L[ℝ] H^s(S²)`. -/
noncomputable def sphereLapH (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  ∑ j : Fin 3, (killLH j s).comp (killLH j (s + 1))

@[simp] lemma sphereLapH_smooth (s : ℕ) (f : SmoothSphereFn) :
    sphereLapH s (smoothToSphereH (s + 2) f) = smoothToSphereH s (sphereLap f) := by
  rw [sphereLapH, sphereLap_apply, ← smoothToSphereHLM_apply s (∑ j : Fin 3, killL j (killL j f)),
      map_sum]
  simp

/-- Continuous elliptic shift `1 - Δ_γ : H^{s+2}(S²) →L[ℝ] H^s(S²)`. -/
noncomputable def oneSubSphereLapCLM (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  sphereIncl (s + 2) s (by omega) - sphereLapH s

@[simp] lemma oneSubSphereLapCLM_smooth (s : ℕ) (f : SmoothSphereFn) :
    oneSubSphereLapCLM s (smoothToSphereH (s + 2) f) = smoothToSphereH s (f - sphereLap f) := by
  simp [oneSubSphereLapCLM, smoothToSphereH_sub]

/-- **Exact Norm Isometry `‖(1 - Δ_γ) u‖_{H^s} = ‖u‖_{H^{s+2}}` on `SphereH (s + 2)`**. -/
theorem norm_oneSubSphereLapCLM (s : ℕ) (u : SphereH (s + 2)) :
    ‖oneSubSphereLapCLM s u‖ = ‖u‖ := by
  exact congrFun (eq_of_smoothToSphereH_eq
    (continuous_norm.comp (oneSubSphereLapCLM s).continuous)
    continuous_norm fun f => by
      have hsq : ‖oneSubSphereLapCLM s (smoothToSphereH (s + 2) f)‖ ^ 2 =
          ‖smoothToSphereH (s + 2) f‖ ^ 2 := by
        rw [oneSubSphereLapCLM_smooth, norm_sq_smoothToSphereH, norm_sq_smoothToSphereH,
            sphereSobolevInner_oneSubLap_isometry]
      have h := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h) u

/-- **Surjective Linear Isometry `(1 - Δ_γ) : SphereH (s + 2) ≃ₗᵢ[ℝ] SphereH s`**. -/
noncomputable def oneSubSphereLapLIE (s : ℕ) : SphereH (s + 2) ≃ₗᵢ[ℝ] SphereH s := by
  let L_iso : SphereH (s + 2) →ₗᵢ[ℝ] SphereH s :=
    { toLinearMap := (oneSubSphereLapCLM s).toLinearMap
      norm_map' := norm_oneSubSphereLapCLM s }
  refine LinearIsometryEquiv.ofSurjective L_iso ?_
  have hclosed : IsClosed (Set.range L_iso) := L_iso.isometry.isClosedEmbedding.isClosed_range
  have hdense_range : Dense (Set.range L_iso) := by
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (denseRange_smoothToSphereH s).closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨g, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖smoothToSphereH (s + 2) g‖) / ε)
    let T_fin : zonalPolySubspace N →ₗ[ℝ] zonalPolySubspace N :=
      { toFun := fun x => ⟨x.1 - sphereLap x.1, oneSubSphereLap_mem_zonalPolySubspace N x.2⟩
        map_add' := fun x y => by ext; simp [map_add]; abel
        map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
    have hT_inj : Function.Injective T_fin := by
      intro x y hxy
      have hval : (x.1 - y.1) - sphereLap (x.1 - y.1) = 0 := by
        have h1 := congrArg Subtype.val hxy
        dsimp [T_fin] at h1
        rw [map_sub]
        ext b p; have h2 := congrArg (fun u => u.chart b p) h1; simp at h2 ⊢; linarith
      have hiso := sphereSobolevInner_oneSubLap_isometry 0 (x.1 - y.1) (x.1 - y.1)
      rw [hval, sphereSobolevInner_zero_left] at hiso
      have h0 := (sphereSobolevInner_self_eq_zero_iff 2 (x.1 - y.1)).mp hiso.symm
      exact Subtype.ext (sub_eq_zero.mp h0)
    have hT_surj : Function.Surjective T_fin :=
      LinearMap.injective_iff_surjective.mp hT_inj
    obtain ⟨⟨f_N, hf_N_mem⟩, hf_N_eq⟩ :=
      hT_surj ⟨zonalSmoothOp N g, zonalSmoothOp_mem_zonalPolySubspace N g⟩
    have hf_eq : f_N - sphereLap f_N = zonalSmoothOp N g := congrArg Subtype.val hf_N_eq
    refine ⟨L_iso (smoothToSphereH (s + 2) f_N), ⟨smoothToSphereH (s + 2) f_N, rfl⟩, ?_⟩
    have hL_val : L_iso (smoothToSphereH (s + 2) f_N) = smoothToSphereH s (zonalSmoothOp N g) := by
      change oneSubSphereLapCLM s (smoothToSphereH (s + 2) f_N) = _
      rw [oneSubSphereLapCLM_smooth, hf_eq]
    rw [hL_val, dist_eq_norm, ← smoothToSphereH_sub]
    have hbd_sq : ‖smoothToSphereH s (g - zonalSmoothOp N g)‖ ^ 2 ≤
        ((2 / ((N : ℝ) + 1)) * ‖smoothToSphereH (s + 2) g‖) ^ 2 := by
      have hneg : smoothToSphereH s (g - zonalSmoothOp N g) =
          -smoothToSphereH s (zonalSmoothOp N g - g) := by
        rw [smoothToSphereH_sub, smoothToSphereH_sub]; abel
      rw [hneg, norm_neg, norm_sq_smoothToSphereH, mul_pow, norm_sq_smoothToSphereH]
      have h1 := sphereSobolevInner_zonalSmoothOp_sub_le s N g
      have hfrac : (2 / ((N : ℝ) + 1)) ^ 2 = 4 / ((N : ℝ) + 1) ^ 2 := by
        rw [div_pow]; norm_num
      rw [hfrac]; exact h1
    have hbd := Real.sqrt_le_sqrt hbd_sq
    rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at hbd
    refine lt_of_le_of_lt hbd ?_
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    have hmul : 2 * ‖smoothToSphereH (s + 2) g‖ < (N : ℝ) * ε :=
      (div_lt_iff₀ hε).mp hN
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN1_pos]
    nlinarith
  intro y
  have hy : y ∈ Set.range L_iso := by
    rw [← hclosed.closure_eq, hdense_range.closure_eq]; trivial
  exact hy

/-- **Continuous Linear Equivalence `(1 - Δ_γ) : SphereH (s + 2) ≃L[ℝ] SphereH s`**. -/
noncomputable def oneSubSphereLapEquiv (s : ℕ) : SphereH (s + 2) ≃L[ℝ] SphereH s :=
  (oneSubSphereLapLIE s).toContinuousLinearEquiv

@[simp] lemma oneSubSphereLapEquiv_toCLM (s : ℕ) :
    (oneSubSphereLapEquiv s).toContinuousLinearMap = oneSubSphereLapCLM s := rfl

@[simp] lemma oneSubSphereLapEquiv_apply (s : ℕ) (u : SphereH (s + 2)) :
    oneSubSphereLapEquiv s u = oneSubSphereLapCLM s u := rfl

/-! #### Rellich–Kondrachov Compactness `IsCompactOperator (sphereIncl s r)` for All `r < s` -/

/-- Any continuous linear operator between real normed spaces whose range is contained in a
finite-dimensional submodule is compact. -/
lemma isCompactOperator_of_mem_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (W : Submodule ℝ F) [FiniteDimensional ℝ W]
    (hW : ∀ x : E, T x ∈ W) :
    IsCompactOperator T := by
  let T₀ : E →L[ℝ] W := T.codRestrict W hW
  have hcpt : IsCompactOperator T₀ := by
    have hiff := isCompactOperator_iff_isCompact_closure_image_closedBall T₀.toLinearMap zero_lt_one
    change IsCompactOperator T₀ ↔ _ at hiff
    rw [hiff]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : W) (‖T₀‖ * 1))
      isClosed_closure ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (T₀.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg T₀))
  exact hcpt.clm_comp W.subtypeL

/-- Extended polynomial zonal smoothing operator `T_N : H^{s+2}(S²) →L[ℝ] H^s(S²)`. -/
noncomputable def zonalSmoothOpH (s N : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  extendSmoothCLM (s + 2) s (zonalSmoothOp N) 1 zero_le_one fun f => by
    simpa using (sphereSobolevInner_zonalSmoothOp_le s N f).trans
      (sphereSobolevInner_mono (by omega : s ≤ s + 2) f)

@[simp] lemma zonalSmoothOpH_smooth (s N : ℕ) (f : SmoothSphereFn) :
    zonalSmoothOpH s N (smoothToSphereH (s + 2) f) = smoothToSphereH s (zonalSmoothOp N f) :=
  extendSmoothCLM_smooth (s + 2) s (zonalSmoothOp N) 1 zero_le_one _ f

lemma isCompactOperator_zonalSmoothOpH (s N : ℕ) :
    IsCompactOperator (zonalSmoothOpH s N) := by
  let W : Submodule ℝ (SphereH s) :=
    (Submodule.map (smoothToSphereHLM s) (zonalPolySubspace N))
  have : FiniteDimensional ℝ W := Module.Finite.map (zonalPolySubspace N) (smoothToSphereHLM s)
  have hW_closed : IsClosed (W : Set (SphereH s)) := W.closed_of_finiteDimensional
  refine isCompactOperator_of_mem_finiteDimensional (zonalSmoothOpH s N) W ?_
  intro u
  change u ∈ (zonalSmoothOpH s N) ⁻¹' (W : Set (SphereH s))
  have hcl : IsClosed ((zonalSmoothOpH s N) ⁻¹' (W : Set (SphereH s))) :=
    hW_closed.preimage (zonalSmoothOpH s N).continuous
  have hsub : Set.range (smoothToSphereH (s + 2)) ⊆
      (zonalSmoothOpH s N) ⁻¹' (W : Set (SphereH s)) := by
    rintro _ ⟨f, rfl⟩
    simp only [Set.mem_preimage, zonalSmoothOpH_smooth, SetLike.mem_coe]
    exact Submodule.mem_map_of_mem (zonalSmoothOp_mem_zonalPolySubspace N f)
  have huniv : closure (Set.range (smoothToSphereH (s + 2))) = Set.univ :=
    (denseRange_smoothToSphereH (s + 2)).closure_eq
  have hmem : u ∈ closure (Set.range (smoothToSphereH (s + 2))) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hmem

lemma isCompactOperator_of_norm_sub_tendsto_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℕ → E →L[ℝ] F} {L : E →L[ℝ] F}
    (htend : Filter.Tendsto (fun n => ‖T n - L‖) Filter.atTop (𝓝 (0 : ℝ)))
    (hcpt : ∀ n : ℕ, IsCompactOperator (T n)) :
    IsCompactOperator L :=
  isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr htend)
    (Filter.Eventually.of_forall hcpt)

lemma isCompactOperator_sphereIncl_add_two (s : ℕ) :
    IsCompactOperator (sphereIncl (s + 2) s (by omega)) := by
  have hdiff : ∀ N : ℕ,
      ‖zonalSmoothOpH s N - sphereIncl (s + 2) s (by omega)‖ ≤ 2 / ((N : ℝ) + 1) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine le_of_smoothToSphereH_le
      (continuous_norm.comp (zonalSmoothOpH s N - sphereIncl (s + 2) s _).continuous)
      (continuous_const.mul continuous_norm) (fun f => ?_) u
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [_root_.sub_apply, zonalSmoothOpH_smooth, sphereIncl_smooth, ← smoothToSphereH_sub]
    have hsq : ‖smoothToSphereH s (zonalSmoothOp N f - f)‖ ^ 2 ≤
        ((2 / ((N : ℝ) + 1)) * ‖smoothToSphereH (s + 2) f‖) ^ 2 := by
      rw [norm_sq_smoothToSphereH, mul_pow, norm_sq_smoothToSphereH]
      have hfrac : (2 / ((N : ℝ) + 1)) ^ 2 = 4 / ((N : ℝ) + 1) ^ 2 := by
        rw [div_pow]; norm_num
      rw [hfrac]
      exact sphereSobolevInner_zonalSmoothOp_sub_le s N f
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
         Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at h
  set L : SphereH (s + 2) →L[ℝ] SphereH s := sphereIncl (s + 2) s (by omega)
  let F : ℕ → SphereH (s + 2) →L[ℝ] SphereH s := fun N => zonalSmoothOpH s N
  have htend : Filter.Tendsto (fun N : ℕ => ‖F N - L‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (F N - L))]
    refine lt_of_le_of_lt (hdiff N) ?_
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hN1_pos]
    have h1 : 2 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    nlinarith
  exact isCompactOperator_of_norm_sub_tendsto_zero htend (isCompactOperator_zonalSmoothOpH s)

/-- Log-convex Sobolev interpolation `‖incl_{s+2, s+1} u‖² ≤ ‖incl_{s+2, s} u‖ * ‖u‖` on `SphereH (s + 2)`. -/
theorem norm_sphereIncl_interp (s : ℕ) (u : SphereH (s + 2)) :
    ‖sphereIncl (s + 2) (s + 1) (by omega) u‖ ^ 2 ≤
      ‖sphereIncl (s + 2) s (by omega) u‖ * ‖u‖ := by
  refine le_of_smoothToSphereH_le
    ((continuous_norm.comp (sphereIncl (s + 2) (s + 1) _).continuous).pow 2)
    ((continuous_norm.comp (sphereIncl (s + 2) s _).continuous).mul continuous_norm)
    (fun f => ?_) u
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
  rw [sphereIncl_smooth, sphereIncl_smooth, norm_sq_smoothToSphereH,
      norm_smoothToSphereH, norm_smoothToSphereH]
  rw [← Real.sqrt_mul (sphereSobolevInner_self_nonneg s f)]
  have h := Real.sqrt_le_sqrt (sphereSobolevInner_interp s f)
  rwa [Real.sqrt_sq (sphereSobolevInner_self_nonneg (s + 1) f)] at h

lemma isCompactOperator_sphereIncl_succ (m : ℕ) :
    IsCompactOperator (sphereIncl (m + 1) m (Nat.le_succ m)) := by
  have hge1 : ∀ r : ℕ, IsCompactOperator (sphereIncl (r + 2) (r + 1) (by omega)) := by
    intro r
    have hiff := isCompactOperator_iff_isCompact_closure_image_closedBall
      (sphereIncl (r + 2) (r + 1) (by omega)).toLinearMap zero_lt_one
    change IsCompactOperator (sphereIncl (r + 2) (r + 1) (by omega)) ↔ _ at hiff
    rw [hiff]
    refine IsSeqCompact.isCompact fun x hx => ?_
    have hcpt2 : IsCompact (closure ((sphereIncl (r + 2) r (by omega)) ''
        Metric.closedBall (0 : SphereH (r + 2)) 1)) := by
      have h2 := isCompactOperator_sphereIncl_add_two r
      have hiff2 := isCompactOperator_iff_isCompact_closure_image_closedBall
        (sphereIncl (r + 2) r (by omega)).toLinearMap zero_lt_one
      change IsCompactOperator (sphereIncl (r + 2) r (by omega)) ↔ _ at hiff2
      exact hiff2.mp h2
    have happrox : ∀ n : ℕ, ∃ w : SphereH (r + 2),
        w ∈ Metric.closedBall 0 1 ∧
        dist (x n) (sphereIncl (r + 2) (r + 1) (by omega) w) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hx n) _ hpos
      exact ⟨w, hw, hy⟩
    choose w hw_ball hw_dist using happrox
    have hw_im : ∀ n : ℕ, sphereIncl (r + 2) r (by omega) (w n) ∈
        closure ((sphereIncl (r + 2) r (by omega)) '' Metric.closedBall 0 1) :=
      fun n => subset_closure ⟨w n, hw_ball n, rfl⟩
    obtain ⟨z₀, _, φ, hφ_mono, hφ_tend⟩ := hcpt2.isSeqCompact hw_im
    have hφ_cauchy0 : CauchySeq (fun k => sphereIncl (r + 2) r (by omega) (w (φ k))) :=
      hφ_tend.cauchySeq
    have hφ_cauchy1 : CauchySeq (fun k => sphereIncl (r + 2) (r + 1) (by omega) (w (φ k))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ_pos : 0 < ε ^ 2 / 2 := by positivity
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hφ_cauchy0 (ε ^ 2 / 2) hδ_pos
      refine ⟨K, fun k₁ hk₁ k₂ hk₂ => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      have hnorm_diff : ‖w (φ k₁) - w (φ k₂)‖ ≤ 2 := by
        have h1 : ‖w (φ k₁)‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw_ball (φ k₁)
        have h2 : ‖w (φ k₂)‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw_ball (φ k₂)
        calc ‖w (φ k₁) - w (φ k₂)‖ ≤ ‖w (φ k₁)‖ + ‖w (φ k₂)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      have hint := norm_sphereIncl_interp r (w (φ k₁) - w (φ k₂))
      have hd0 : ‖sphereIncl (r + 2) r (by omega) (w (φ k₁) - w (φ k₂))‖ < ε ^ 2 / 2 := by
        rw [map_sub, ← dist_eq_norm]
        exact hK k₁ hk₁ k₂ hk₂
      have hsq_lt : ‖sphereIncl (r + 2) (r + 1) (by omega) (w (φ k₁) - w (φ k₂))‖ ^ 2 < ε ^ 2 := by
        by_cases hw0 : ‖w (φ k₁) - w (φ k₂)‖ = 0
        · have hsub0 : w (φ k₁) - w (φ k₂) = 0 := norm_eq_zero.mp hw0
          rw [hsub0, map_zero, norm_zero]; nlinarith [sq_pos_of_pos hε]
        · have hw_pos : 0 < ‖w (φ k₁) - w (φ k₂)‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
          calc ‖sphereIncl (r + 2) (r + 1) (by omega) (w (φ k₁) - w (φ k₂))‖ ^ 2
              ≤ ‖sphereIncl (r + 2) r (by omega) (w (φ k₁) - w (φ k₂))‖ *
                  ‖w (φ k₁) - w (φ k₂)‖ := hint
            _ < (ε ^ 2 / 2) * ‖w (φ k₁) - w (φ k₂)‖ :=
                mul_lt_mul_of_pos_right hd0 hw_pos
            _ ≤ (ε ^ 2 / 2) * 2 :=
                mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
            _ = ε ^ 2 := by ring
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hε)] at hsqrt
    obtain ⟨y₁, hy₁_tend⟩ := cauchySeq_tendsto_of_complete hφ_cauchy1
    have hx_tend : Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 y₁) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hy₁_tend (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
      have hk2 : K₂ ≤ φ k := ((le_max_right K₁ K₂).trans hk).trans (hφ_mono.id_le k)
      have hd1 := hw_dist (φ k)
      have hd2 := hK₁ k hk1
      have hbound1 : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
        have hpos : 0 < (φ k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 2 < (K₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₂
        have h2 : (K₂ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hk2
        nlinarith
      calc dist (x (φ k)) y₁
          ≤ dist (x (φ k)) (sphereIncl (r + 2) (r + 1) (by omega) (w (φ k))) +
            dist (sphereIncl (r + 2) (r + 1) (by omega) (w (φ k))) y₁ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_trans hd1 hbound1) hd2
        _ = ε := add_halves ε
    have hy₁_mem : y₁ ∈ closure ((sphereIncl (r + 2) (r + 1) (by omega)) ''
        Metric.closedBall 0 1) :=
      isClosed_closure.mem_of_tendsto hx_tend (Filter.Eventually.of_forall fun k => hx (φ k))
    exact ⟨y₁, hy₁_mem, φ, hφ_mono, hx_tend⟩
  cases m with
  | zero =>
    have hfactor :
        sphereIncl 1 0 (by omega) =
          (oneSubSphereLapCLM 0).comp
            ((sphereIncl 3 2 (by omega)).comp (oneSubSphereLapEquiv 1).symm.toContinuousLinearMap) := by
      have hcomm :
          (oneSubSphereLapCLM 0).comp (sphereIncl 3 2 (by omega)) =
            (sphereIncl 1 0 (by omega)).comp (oneSubSphereLapCLM 1) := by
        apply clm_eq_of_smoothToSphereH_eq
        intro f; simp
      ext u
      simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (oneSubSphereLapCLM 0),
        hcomm, ContinuousLinearEquiv.coe_coe]
      rw [← oneSubSphereLapEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hfactor]
    have hc1 : IsCompactOperator
        ((sphereIncl 3 2 (by omega)).comp (oneSubSphereLapEquiv 1).symm.toContinuousLinearMap) :=
      (hge1 1).comp_clm (oneSubSphereLapEquiv 1).symm.toContinuousLinearMap
    exact hc1.clm_comp (oneSubSphereLapCLM 0)
  | succ r => exact hge1 r

/-- **Full Rellich–Kondrachov Compactness Theorem on `S²`**:
For all `r < s`, `sphereIncl s r : SphereH s →L[ℝ] SphereH r` is a compact operator. -/
theorem isCompactOperator_sphereIncl {r s : ℕ} (hrs : r < s) :
    IsCompactOperator (sphereIncl s r (le_of_lt hrs)) := by
  have hcomp : sphereIncl s r (le_of_lt hrs) =
      (sphereIncl (r + 1) r (Nat.le_succ r)).comp (sphereIncl s (r + 1) hrs) :=
    (sphereIncl_comp s (r + 1) r hrs (Nat.le_succ r)).symm
  rw [hcomp]
  exact (isCompactOperator_sphereIncl_succ r).comp_clm (sphereIncl s (r + 1) hrs)

/-! #### `R_π` Half-Turn Involution and Parity Subspaces `SphereEvenH s` / `SphereOddH s` -/

/-- Isometric half-turn involution `R_π : SphereH s →L[ℝ] SphereH s`. -/
noncomputable def halfTurnCLM (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  extendSmoothCLM s s SmoothSphereFn.halfTurnLinear 1 zero_le_one fun f => by
    rw [sphereSobolevInner_halfTurnLinear]; linarith

@[simp] lemma halfTurnCLM_smooth (s : ℕ) (f : SmoothSphereFn) :
    halfTurnCLM s (smoothToSphereH s f) = smoothToSphereH s (SmoothSphereFn.halfTurnLinear f) :=
  extendSmoothCLM_smooth s s SmoothSphereFn.halfTurnLinear 1 zero_le_one _ f

@[simp] lemma halfTurnCLM_comp_self (s : ℕ) :
    (halfTurnCLM s).comp (halfTurnCLM s) = ContinuousLinearMap.id ℝ (SphereH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

@[simp] lemma halfTurnCLM_involutive (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (halfTurnCLM s u) = u := by
  rw [← ContinuousLinearMap.comp_apply, halfTurnCLM_comp_self]; rfl

/-- `R_π` half-turn equivalence `SphereH s ≃L[ℝ] SphereH s`. -/
noncomputable def halfTurnEquiv (s : ℕ) : SphereH s ≃L[ℝ] SphereH s :=
  ContinuousLinearEquiv.equivOfInverse (halfTurnCLM s) (halfTurnCLM s)
    (halfTurnCLM_involutive s) (halfTurnCLM_involutive s)

/-- Orthogonal `R_π`-even projection `P_+ = (1 + R_π) / 2 : SphereH s →L[ℝ] SphereH s`. -/
noncomputable def evenProjH (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (SphereH s) + halfTurnCLM s)

/-- Orthogonal `R_π`-odd projection `P_- = (1 - R_π) / 2 : SphereH s →L[ℝ] SphereH s`. -/
noncomputable def oddProjH (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (SphereH s) - halfTurnCLM s)

lemma evenProjH_add_oddProjH (s : ℕ) (u : SphereH s) :
    evenProjH s u + oddProjH s u = u := by
  simp only [evenProjH, oddProjH, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, ContinuousLinearMap.id_apply]
  module

lemma halfTurnCLM_evenProjH (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (evenProjH s u) = evenProjH s u := by
  simp only [evenProjH, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.id_apply, map_smul, map_add, halfTurnCLM_involutive, add_comm]

lemma halfTurnCLM_oddProjH (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (oddProjH s u) = -oddProjH s u := by
  simp only [oddProjH, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, map_smul, map_sub, halfTurnCLM_involutive]
  module

/-- Closed `R_π`-even closed Hilbert subspace `{u ∈ SphereH s | R_π u = u}` (mode parity `m ∈ 2ℤ`). -/
noncomputable def SphereEvenSubmodule (s : ℕ) : Submodule ℝ (SphereH s) :=
  LinearMap.ker ((halfTurnCLM s - ContinuousLinearMap.id ℝ (SphereH s)).toLinearMap)

/-- Closed `R_π`-odd closed Hilbert subspace `{u ∈ SphereH s | R_π u = -u}` (mode parity `m ∈ 2ℤ + 1`). -/
noncomputable def SphereOddSubmodule (s : ℕ) : Submodule ℝ (SphereH s) :=
  LinearMap.ker ((halfTurnCLM s + ContinuousLinearMap.id ℝ (SphereH s)).toLinearMap)

/-- Type alias for the `R_π`-even `H^s(S²)` Banach/Hilbert space. -/
abbrev SphereEvenH (s : ℕ) : Type := ↥(SphereEvenSubmodule s)

/-- Type alias for the `R_π`-odd `H^s(S²)` Banach/Hilbert space. -/
abbrev SphereOddH (s : ℕ) : Type := ↥(SphereOddSubmodule s)

instance (s : ℕ) : CompleteSpace (SphereEvenH s) := by
  have hcl : IsClosed (SphereEvenSubmodule s : Set (SphereH s)) :=
    (halfTurnCLM s - ContinuousLinearMap.id ℝ (SphereH s)).isClosed_ker
  exact hcl.completeSpace_coe

instance (s : ℕ) : CompleteSpace (SphereOddH s) := by
  have hcl : IsClosed (SphereOddSubmodule s : Set (SphereH s)) :=
    (halfTurnCLM s + ContinuousLinearMap.id ℝ (SphereH s)).isClosed_ker
  exact hcl.completeSpace_coe

lemma mem_sphereEvenSubmodule_iff (s : ℕ) (u : SphereH s) :
    u ∈ SphereEvenSubmodule s ↔ halfTurnCLM s u = u := by
  simp [SphereEvenSubmodule, sub_eq_zero]

lemma mem_sphereOddSubmodule_iff (s : ℕ) (u : SphereH s) :
    u ∈ SphereOddSubmodule s ↔ halfTurnCLM s u = -u := by
  simp [SphereOddSubmodule, add_eq_zero_iff_eq_neg]

/-! #### 2D Rectangle Sobolev Embedding `H^{k+2}(S²) ↪ C^k((-2, 2)²)` and Pointwise Chart Evaluation -/

/-- Directional planar partial derivative (`true ↦ ∂_X`, `false ↦ ∂_Y`). -/
def pderivDir (d : Bool) : (Pt2 → ℝ) → (Pt2 → ℝ) :=
  if d then pderivX else pderivY

lemma contDiff_smooth_pderivDir (d : Bool) {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (pderivDir d g) := by
  cases d <;> dsimp [pderivDir]
  · exact contDiff_smooth_pderivY hg
  · exact contDiff_smooth_pderivX hg

lemma pderivDir_add (d : Bool) {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivDir d (fun q => f q + g q) p = pderivDir d f p + pderivDir d g p := by
  cases d <;> dsimp [pderivDir]
  · exact pderivY_add hf hg
  · exact pderivX_add hf hg

lemma pderivDir_mul (d : Bool) {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivDir d (fun q => f q * g q) p = pderivDir d f p * g p + f p * pderivDir d g p := by
  cases d <;> dsimp [pderivDir]
  · exact pderivY_mul hf hg
  · exact pderivX_mul hf hg

lemma pderivDir_finset_sum {ι : Type*} (d : Bool) (S : Finset ι) {F : ι → Pt2 → ℝ} {p : Pt2}
    (hF : ∀ i ∈ S, DifferentiableAt ℝ (F i) p) :
    pderivDir d (fun q => ∑ i ∈ S, F i q) p = ∑ i ∈ S, pderivDir d (F i) p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    cases d <;> simp [pderivDir, pderivX_const, pderivY_const]
  | @insert a S ha ih =>
    have hrew : (fun q => ∑ i ∈ insert a S, F i q) =
        fun q => F a q + ∑ i ∈ S, F i q := by
      ext q; exact Finset.sum_insert ha
    rw [hrew, pderivDir_add d (hF a (Finset.mem_insert_self a S))
        (DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Iterated planar partial derivative along a list of `X`/`Y` directions (`dirs : List Bool`). -/
def iterPDeriv : List Bool → (Pt2 → ℝ) → (Pt2 → ℝ)
  | [], g => g
  | d :: dirs, g => pderivDir d (iterPDeriv dirs g)

lemma contDiff_smooth_iterPDeriv (dirs : List Bool) {g : Pt2 → ℝ}
    (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (iterPDeriv dirs g) := by
  induction dirs with
  | nil => exact hg
  | cons d dirs ih => exact contDiff_smooth_pderivDir d ih

/-- Iterated `SO(3)` Killing word `L_{j₁} ⋯ L_{j_m} : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn`. -/
def killWordL : List (Fin 3) → SmoothSphereFn →ₗ[ℝ] SmoothSphereFn
  | [] => LinearMap.id
  | j :: α => (killL j).comp (killWordL α)

lemma sphereSobolevInner_killWordL_le (α : List (Fin 3)) (f : SmoothSphereFn) :
    sphereSobolevInner 0 (killWordL α f) (killWordL α f) ≤
      sphereSobolevInner α.length f f := by
  have hgen : ∀ (s : ℕ) (β : List (Fin 3)) (g : SmoothSphereFn),
      sphereSobolevInner s (killWordL β g) (killWordL β g) ≤
        sphereSobolevInner (s + β.length) g g := by
    intro s β
    induction β generalizing s with
    | nil => intro g; simp [killWordL]
    | cons j β ih =>
      intro g
      simp only [killWordL, LinearMap.comp_apply, List.length_cons]
      have h1 := sphereSobolevInner_killL_le_succ s j (killWordL β g)
      have h2 := ih (s + 1) g
      have hlen : s + 1 + β.length = s + (β.length + 1) := by omega
      rw [hlen] at h2
      exact h1.trans h2
  simpa using hgen 0 α f

/-- Smooth coefficient expressing `pderivDir d (u.chart b) p = ∑_{j=0}^2 killInvCoeff d b j p * (killL j u).chart b p`. -/
def killInvCoeff (d b : Bool) (j : Fin 3) (p : Pt2) : ℝ :=
  roundAreaWeight2 p * (if d then killVecX b j p else killVecY b j p)

lemma contDiff_killInvCoeff (d b : Bool) (j : Fin 3) :
    ContDiff ℝ smoothOrder (killInvCoeff d b j) := by
  unfold killInvCoeff
  cases d
  · exact contDiff_roundAreaWeight2.mul (contDiff_killVecY b j)
  · exact contDiff_roundAreaWeight2.mul (contDiff_killVecX b j)

lemma pderivDir_chart_eq_sum_killL (d b : Bool) (u : SmoothSphereFn) (p : Pt2) :
    pderivDir d (u.chart b) p =
      ∑ j : Fin 3, killInvCoeff d b j p * (killL j u).chart b p := by
  have ⟨hx, hy⟩ := sum_killVec_mul_killL u b p
  have hne1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  cases d <;> dsimp only [pderivDir, killInvCoeff, roundAreaWeight2]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (4 / (1 + normSq2 p) ^ 2) * ∑ j : Fin 3, killVecY b j p * (killL j u).chart b p =
        pderivY (u.chart b) p := by
      rw [hy]; field_simp [hne1]
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · simp only [↓reduceIte]
    have hmul : (4 / (1 + normSq2 p) ^ 2) * ∑ j : Fin 3, killVecX b j p * (killL j u).chart b p =
        pderivX (u.chart b) p := by
      rw [hx]; field_simp [hne1]
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Every iterated planar derivative `iterPDeriv dirs (u.chart b)` decomposes globally on `Pt2`
into a finite sum of `C^∞` coefficients times Killing words of length `≤ dirs.length`. -/
lemma exists_iterPDeriv_chart_killing_decomp (b : Bool) (dirs : List Bool) :
    ∃ (m : ℕ) (c : Fin m → Pt2 → ℝ) (α : Fin m → List (Fin 3)),
      (∀ i : Fin m, ContDiff ℝ smoothOrder (c i)) ∧
      (∀ i : Fin m, (α i).length ≤ dirs.length) ∧
      ∀ (u : SmoothSphereFn) (p : Pt2),
        iterPDeriv dirs (u.chart b) p =
          ∑ i : Fin m, c i p * (killWordL (α i) u).chart b p := by
  induction dirs with
  | nil =>
    refine ⟨1, fun _ _ => 1, fun _ => [], fun _ => contDiff_const, fun _ => le_rfl, fun u p => ?_⟩
    simp [iterPDeriv, killWordL]
  | cons d dirs ih =>
    obtain ⟨m, c, α, hc_sm, hα_len, h_eq⟩ := ih
    let m' : ℕ := m + m * 3
    let e : Fin m ⊕ (Fin m × Fin 3) ≃ Fin m' :=
      ((Equiv.refl (Fin m)).sumCongr finProdFinEquiv).trans finSumFinEquiv
    let c₀ : Fin m ⊕ (Fin m × Fin 3) → Pt2 → ℝ
      | Sum.inl i => pderivDir d (c i)
      | Sum.inr ⟨i, j⟩ => fun p => c i p * killInvCoeff d b j p
    let α₀ : Fin m ⊕ (Fin m × Fin 3) → List (Fin 3)
      | Sum.inl i => α i
      | Sum.inr ⟨i, j⟩ => j :: α i
    refine ⟨m', c₀ ∘ e.symm, α₀ ∘ e.symm, ?_, ?_, ?_⟩
    · intro k
      change ContDiff ℝ smoothOrder (c₀ (e.symm k))
      rcases h : e.symm k with i | ⟨i, j⟩ <;> dsimp [c₀]
      · exact contDiff_smooth_pderivDir d (hc_sm i)
      · exact (hc_sm i).mul (contDiff_killInvCoeff d b j)
    · intro k
      rcases h : e.symm k with i | ⟨i, j⟩ <;> simp only [Function.comp_apply, h, α₀, List.length_cons]
      · exact (hα_len i).trans (Nat.le_succ _)
      · exact Nat.succ_le_succ (hα_len i)
    · intro u p
      have hfun : iterPDeriv dirs (u.chart b) =
          fun q : Pt2 => ∑ i : Fin m, c i q * (killWordL (α i) u).chart b q :=
        funext (h_eq u)
      simp only [iterPDeriv]
      rw [hfun, pderivDir_finset_sum d Finset.univ (fun i _ =>
        ((hc_sm i).differentiable (by simp [smoothOrder]) p).fun_mul
          ((killWordL (α i) u).differentiable_chart b p))]
      have hsum_equiv :
          (∑ k : Fin m', (c₀ ∘ e.symm) k p * (killWordL ((α₀ ∘ e.symm) k) u).chart b p) =
          ∑ s : Fin m ⊕ (Fin m × Fin 3), c₀ s p * (killWordL (α₀ s) u).chart b p := by
        refine Equiv.sum_comp e.symm (fun s => c₀ s p * (killWordL (α₀ s) u).chart b p)
      rw [hsum_equiv, Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp only [c₀, α₀, killWordL, LinearMap.comp_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderivDir_mul d ((hc_sm i).differentiable (by simp [smoothOrder]) p)
            ((killWordL (α i) u).differentiable_chart b p),
          pderivDir_chart_eq_sum_killL d b (killWordL (α i) u) p, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring

/-- Local `L²([-3, 3]²)` chart control by global `L²(S²)` norm:
`∫_{[-3, 3]²} (u.chart b p)² dp ≤ 100 * ⟨u, u⟩_0`. -/
lemma integral_box3_chart_sq_le (b : Bool) (u : SmoothSphereFn) :
    (∫ p in Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, (u.chart b p) ^ 2
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) ≤
      100 * sphereSobolevInner 0 u u := by
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  let A_big : Set Pt2 := {p : Pt2 | (1 / 3 : ℝ) < normSq2 p ∧ normSq2 p < 19}
  let A_img : Set Pt2 := {q : Pt2 | (1 / 19 : ℝ) < normSq2 q ∧ normSq2 q < 3}
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hA_big_open : IsOpen A_big :=
    (isOpen_lt continuous_const differentiable_normSq2.continuous).inter
      (isOpen_lt differentiable_normSq2.continuous continuous_const)
  have hA_img_open : IsOpen A_img :=
    (isOpen_lt continuous_const differentiable_normSq2.continuous).inter
      (isOpen_lt differentiable_normSq2.continuous continuous_const)
  have hw_lb : ∀ p ∈ B3, (1 : ℝ) ≤ 100 * roundAreaWeight2 p := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    unfold roundAreaWeight2 normSq2; dsimp
    have hxy : x ^ 2 + y ^ 2 ≤ 18 := by nlinarith
    have hden : 0 < (1 + (x ^ 2 + y ^ 2)) ^ 2 := by positivity
    have hden_le : (1 + (x ^ 2 + y ^ 2)) ^ 2 ≤ 400 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    rw [mul_div_assoc', le_div_iff₀ hden]
    linarith
  have hpart_le : ∀ p ∈ B3,
      (u.chart b p) ^ 2 ≤
        100 * (psiStereo2 p * (u * u).chart b p * roundAreaWeight2 p) +
        100 * Set.indicator A_big
          (fun q => psiStereo2 (stereoTransition2 q) * (u.chart b q) ^ 2 * roundAreaWeight2 q) p := by
    intro p hp
    have hw := hw_lb p hp
    have hnorm_lt19 : normSq2 p < 19 := by
      rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      unfold normSq2; nlinarith
    by_cases hlow : normSq2 p ≤ 1 / 2
    · have hpsi1 : psiStereo2 p = 1 := psiStereo2_eq_one_of_le hlow
      have hind_nn : 0 ≤ Set.indicator A_big
          (fun q => psiStereo2 (stereoTransition2 q) * (u.chart b q) ^ 2 * roundAreaWeight2 q) p :=
        Set.indicator_nonneg (fun q _ => mul_nonneg
          (mul_nonneg (psiStereo2_nonneg _) (sq_nonneg _))
          (le_of_lt (roundAreaWeight2_pos q))) p
      simp only [SmoothSphereFn.mul_chart, hpsi1, one_mul, sq] at hind_nn ⊢
      nlinarith [mul_self_nonneg (u.chart b p)]
    · have hgt : (1 / 2 : ℝ) < normSq2 p := not_le.mp hlow
      have hmem : p ∈ A_big := ⟨by linarith, hnorm_lt19⟩
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      have hsum := psiStereo2_partition hne
      rw [Set.indicator_of_mem hmem]
      simp only [SmoothSphereFn.mul_chart]
      have hcomb :
          100 * (psiStereo2 p * (u.chart b p * u.chart b p) * roundAreaWeight2 p) +
          100 * (psiStereo2 (stereoTransition2 p) * (u.chart b p) ^ 2 * roundAreaWeight2 p) =
          (100 * roundAreaWeight2 p) * (psiStereo2 p + psiStereo2 (stereoTransition2 p)) *
            (u.chart b p) ^ 2 := by ring
      rw [hcomb, hsum, mul_one]
      nlinarith [sq_nonneg (u.chart b p)]
  let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have : μ.IsAddHaarMeasure := inferInstance
  let g₁ : Pt2 → ℝ := fun p => psiStereo2 p * (u * u).chart b p * roundAreaWeight2 p
  let g₂_raw : Pt2 → ℝ := fun p =>
    psiStereo2 (stereoTransition2 p) * (u.chart b p) ^ 2 * roundAreaWeight2 p
  have hg₁_int : Integrable g₁ μ := integrable_psiStereo2_chart (u * u) b
  have hg₂_int_A : IntegrableOn g₂_raw A_big μ := by
    have hcont : ContinuousOn g₂_raw A_big := by
      refine ((contDiff_psiStereo2.continuous.comp_continuousOn ?_).mul
        ((u.continuous_chart b).pow 2).continuousOn).mul
        contDiff_roundAreaWeight2.continuous.continuousOn
      exact (contDiffOn_stereoTransition2 fun q hq => ne_of_gt (by linarith [hq.1])).continuousOn
    have hbdd_A : IsCompact (Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub : A_big ⊆ Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5 := by
      rintro ⟨x, y⟩ ⟨_, hlt⟩
      unfold normSq2 at hlt; dsimp at hlt
      exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
             ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩
    have hbound_cont : ContinuousOn (fun p : Pt2 => (u.chart b p) ^ 2 * roundAreaWeight2 p)
        (Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5) :=
      (((u.continuous_chart b).pow 2).mul contDiff_roundAreaWeight2.continuous).continuousOn
    obtain ⟨M, hM⟩ := hbdd_A.exists_bound_of_continuousOn hbound_cont
    have hmaj_int : IntegrableOn (fun _ : Pt2 => max M 0) A_big μ :=
      MeasureTheory.integrableOn_const
        (hs := ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hsub) hbdd_A.measure_lt_top))
    refine hmaj_int.mono' (hcont.aestronglyMeasurable hA_big_open.measurableSet) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hA_big_open.measurableSet] with p hp
    dsimp [g₂_raw]
    have hpsi_le1 : |psiStereo2 (stereoTransition2 p)| ≤ 1 := by
      rw [abs_of_nonneg (psiStereo2_nonneg _)]
      exact psiStereo2_le_one _
    have h1 := hM p (hsub hp)
    rw [Real.norm_eq_abs] at h1
    rw [mul_assoc, abs_mul]
    calc |psiStereo2 (stereoTransition2 p)| * |(u.chart b p) ^ 2 * roundAreaWeight2 p|
        ≤ 1 * max M 0 := mul_le_mul hpsi_le1 (h1.trans (le_max_left M 0)) (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hg₂_ind_int : Integrable (Set.indicator A_big g₂_raw) μ :=
    (MeasureTheory.integrable_indicator_iff hA_big_open.measurableSet).mpr hg₂_int_A
  have hB3_meas : MeasurableSet B3 := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have hu_int_B3 : IntegrableOn (fun p : Pt2 => (u.chart b p) ^ 2) B3 μ :=
    ((u.continuous_chart b).pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hstep1 :
      (∫ p in B3, (u.chart b p) ^ 2 ∂μ) ≤
      100 * (∫ p : Pt2, g₁ p ∂μ) + 100 * (∫ p in A_big, g₂_raw p ∂μ) := by
    have hle_B3 :
        (∫ p in B3, (u.chart b p) ^ 2 ∂μ) ≤
        ∫ p in B3, (100 * g₁ p + 100 * Set.indicator A_big g₂_raw p) ∂μ := by
      refine MeasureTheory.setIntegral_mono_on hu_int_B3
        ((hg₁_int.const_mul 100).add (hg₂_ind_int.const_mul 100)).integrableOn hB3_meas hpart_le
    have hle_univ :
        (∫ p in B3, (100 * g₁ p + 100 * Set.indicator A_big g₂_raw p) ∂μ) ≤
        ∫ p : Pt2, (100 * g₁ p + 100 * Set.indicator A_big g₂_raw p) ∂μ := by
      refine MeasureTheory.setIntegral_le_integral
        ((hg₁_int.const_mul 100).add (hg₂_ind_int.const_mul 100))
        (Filter.Eventually.of_forall fun p => ?_)
      have h1 : 0 ≤ g₁ p := mul_nonneg (mul_nonneg (psiStereo2_nonneg p)
        (by simp [SmoothSphereFn.mul_chart, mul_self_nonneg])) (le_of_lt (roundAreaWeight2_pos p))
      have h2 : 0 ≤ Set.indicator A_big g₂_raw p := Set.indicator_nonneg (fun q _ =>
        mul_nonneg (mul_nonneg (psiStereo2_nonneg _) (sq_nonneg _))
          (le_of_lt (roundAreaWeight2_pos q))) p
      dsimp only [Pi.zero_apply]
      linarith
    rw [MeasureTheory.integral_add (hg₁_int.const_mul 100) (hg₂_ind_int.const_mul 100),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_indicator hA_big_open.measurableSet] at hle_univ
    exact hle_B3.trans hle_univ
  have himg2 : stereoTransition2 '' A_big = A_img := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
      refine ⟨?_, ?_⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.1]
    · intro hq
      have hne : normSq2 q ≠ 0 := ne_of_gt (by linarith [hq.1])
      refine ⟨stereoTransition2 q, ⟨?_, ?_⟩, stereoTransition2_involutive hne⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.1]
  have hinj2 : Set.InjOn stereoTransition2 A_big := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hne₁ : normSq2 p₁ ≠ 0 := ne_of_gt (by linarith [hp₁.1])
    have hne₂ : normSq2 p₂ ≠ 0 := ne_of_gt (by linarith [hp₂.1])
    rw [← stereoTransition2_involutive hne₁, heq, stereoTransition2_involutive hne₂]
  let g₁_opp : Pt2 → ℝ := fun q => psiStereo2 q * (u * u).chart (!b) q * roundAreaWeight2 q
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := μ) hA_big_open.measurableSet (f := stereoTransition2)
    (f' := stereoTransition2CLM)
    (fun p hp => (hasFDerivAt_stereoTransition2 (ne_of_gt (by linarith [hp.1]))).hasFDerivWithinAt)
    hinj2 g₁_opp
  rw [himg2] at hjac
  have hjac_eq : (∫ p in A_big, g₂_raw p ∂μ) = ∫ q in A_img, g₁_opp q ∂μ := by
    rw [hjac]
    refine MeasureTheory.setIntegral_congr_fun hA_big_open.measurableSet fun p hp => ?_
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
    dsimp [g₂_raw, g₁_opp, smul_eq_mul]
    rw [abs_det_stereoTransition2CLM hne]
    have htr := u.transition_bool b hne
    simp only [SmoothSphereFn.mul_chart, htr, ← sq]
    have hw_tr :
        (1 / (normSq2 p) ^ 2) * roundAreaWeight2 (stereoTransition2 p) = roundAreaWeight2 p := by
      unfold roundAreaWeight2
      rw [normSq2_stereoTransition2 hne]
      have hd1 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_normSq2_ne_zero p)
      have hd2 : (1 + 1 / normSq2 p) ^ 2 ≠ 0 := by
        have : 0 < normSq2 p := by linarith [hp.1]
        positivity
      have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp2 hd2) hd1]
      field_simp [hne]; ring
    linear_combination (psiStereo2 (stereoTransition2 p) * (u.chart b p) ^ 2) * hw_tr.symm
  have hstep2 : (∫ q in A_img, g₁_opp q ∂μ) ≤ ∫ q : Pt2, g₁_opp q ∂μ := by
    refine MeasureTheory.setIntegral_le_integral (integrable_psiStereo2_chart (u * u) (!b))
      (Filter.Eventually.of_forall fun q => ?_)
    exact mul_nonneg (mul_nonneg (psiStereo2_nonneg q)
      (by simp [SmoothSphereFn.mul_chart, mul_self_nonneg])) (le_of_lt (roundAreaWeight2_pos q))
  have hsum_int :
      (∫ p : Pt2, g₁ p ∂μ) + (∫ q : Pt2, g₁_opp q ∂μ) = sphereSobolevInner 0 u u := by
    unfold sphereSobolevInner sphereIntegral
    cases b <;> simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true]
    · exact add_comm _ _
    · rfl
  linarith

/-- Local `L²([-3, 3]²)` bound for arbitrary iterated planar derivatives of `u.chart b`. -/
lemma exists_integral_box3_iterPDeriv_sq_le (b : Bool) (dirs : List Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothSphereFn,
      (∫ p in Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, (iterPDeriv dirs (u.chart b) p) ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) ≤
      C * sphereSobolevInner dirs.length u u := by
  obtain ⟨m, c, α, hc_sm, hα_len, h_eq⟩ := exists_iterPDeriv_chart_killing_decomp b dirs
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hB3_meas : MeasurableSet B3 := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have h_cbdd : ∀ i : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ B3, (c i p) ^ 2 ≤ M := by
    intro i
    obtain ⟨M₀, hM₀⟩ := hB3_cpt.exists_bound_of_continuousOn ((hc_sm i).continuous.pow 2).continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun p hp => ?_⟩
    have h1 := hM₀ p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose M hM_nn hM using h_cbdd
  let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
  refine ⟨100 * (m : ℝ) * ∑ i : Fin m, M i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hM_nn i), fun u => ?_⟩
  have hpt : ∀ p ∈ B3,
      (iterPDeriv dirs (u.chart b) p) ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, M i * ((killWordL (α i) u).chart b p) ^ 2 := by
    intro p hp
    rw [h_eq u p]
    let a : Fin m → ℝ := fun i => c i p * (killWordL (α i) u).chart b p
    have hcs : (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
      have h0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : (∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2) =
          2 * (m : ℝ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
        have h1 : ∀ i : Fin m, (∑ j : Fin m, (a i - a j) ^ 2) =
            (m : ℝ) * (a i) ^ 2 - a i * (2 * ∑ j : Fin m, a j) + ∑ j : Fin m, (a j) ^ 2 := by
          intro i
          have hsub : ∀ j : Fin m, (a i - a j) ^ 2 =
              (a i) ^ 2 - a i * (2 * a j) + (a j) ^ 2 := fun j => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg m))
    dsimp [a]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hM i p hp) (sq_nonneg _)
  have hint_lhs : IntegrableOn (fun p => (iterPDeriv dirs (u.chart b) p) ^ 2) B3 μ :=
    ((contDiff_smooth_iterPDeriv dirs (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hint_term : ∀ i : Fin m,
      IntegrableOn (fun p => M i * ((killWordL (α i) u).chart b p) ^ 2) B3 μ := fun i =>
    ((contDiff_const.mul (((killWordL (α i) u).smooth b).pow 2)).continuous).continuousOn.integrableOn_compact hB3_cpt
  have hint_rhs : IntegrableOn
      (fun p => (m : ℝ) * ∑ i : Fin m, M i * ((killWordL (α i) u).chart b p) ^ 2) B3 μ := by
    have hsum : IntegrableOn (fun p => ∑ i : Fin m, M i * ((killWordL (α i) u).chart b p) ^ 2) B3 μ := by
      change Integrable _ (μ.restrict B3)
      exact integrable_finsetSum _ fun i _ => hint_term i
    exact hsum.const_mul (m : ℝ)
  have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs hB3_meas hpt
  refine hmono.trans ?_
  rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun i _ => hint_term i]
  have hsum_le :
      ∑ i : Fin m, (∫ p in B3, M i * ((killWordL (α i) u).chart b p) ^ 2 ∂μ) ≤
      ∑ i : Fin m, M i * (100 * sphereSobolevInner dirs.length u u) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hM_nn i)
    calc (∫ p in B3, ((killWordL (α i) u).chart b p) ^ 2 ∂μ)
        ≤ 100 * sphereSobolevInner 0 (killWordL (α i) u) (killWordL (α i) u) :=
          integral_box3_chart_sq_le b (killWordL (α i) u)
      _ ≤ 100 * sphereSobolevInner (α i).length u u :=
          mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_le (α i) u) (by norm_num)
      _ ≤ 100 * sphereSobolevInner dirs.length u u :=
          mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (hα_len i) u) (by norm_num)
  calc (m : ℝ) * ∑ i : Fin m, (∫ p in B3, M i * ((killWordL (α i) u).chart b p) ^ 2 ∂μ)
      ≤ (m : ℝ) * ∑ i : Fin m, M i * (100 * sphereSobolevInner dirs.length u u) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg m)
    _ = (100 * (m : ℝ) * ∑ i : Fin m, M i) * sphereSobolevInner dirs.length u u := by
        rw [← Finset.sum_mul]; ring

/-- 1D smooth box cutoff `χ₁(t)` equal to `1` on `[-2, 2]` and `0` on `(-∞, -5/2] ∪ [5/2, ∞)`. -/
noncomputable def boxCutoff1 (t : ℝ) : ℝ :=
  Real.smoothTransition (5 - 2 * t) * Real.smoothTransition (2 * t + 5)

/-- 2D smooth box cutoff `χ₂(x, y) = χ₁(x) χ₁(y)` equal to `1` on `[-2, 2]²` and `0` outside `(-5/2, 5/2)²`. -/
noncomputable def boxCutoff2 (p : Pt2) : ℝ :=
  boxCutoff1 p.1 * boxCutoff1 p.2

lemma contDiff_boxCutoff1 : ContDiff ℝ smoothOrder boxCutoff1 := by
  unfold boxCutoff1
  exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))

lemma contDiff_boxCutoff2 : ContDiff ℝ smoothOrder boxCutoff2 :=
  (contDiff_boxCutoff1.comp contDiff_fst).mul (contDiff_boxCutoff1.comp contDiff_snd)

lemma boxCutoff1_eq_one {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : boxCutoff1 t = 1 := by
  unfold boxCutoff1
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.2]),
      Real.smoothTransition.one_of_one_le (by linarith [ht.1]), one_mul]

lemma boxCutoff1_eq_zero_of_le {t : ℝ} (ht : t ≤ -5 / 2) : boxCutoff1 t = 0 := by
  unfold boxCutoff1
  rw [Real.smoothTransition.zero_of_nonpos (show 2 * t + 5 ≤ 0 by linarith), mul_zero]

lemma boxCutoff2_eq_one {p : Pt2} (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    boxCutoff2 p = 1 := by
  unfold boxCutoff2
  rw [boxCutoff1_eq_one hp.1, boxCutoff1_eq_one hp.2, one_mul]

/-- 2D rectangle FTC + Cauchy–Schwarz inequality: for any `C^∞` function `G : Pt2 → ℝ` supported
inside `{x > -5/2 ∧ y > -5/2}`, `|G(p)|² ≤ 36 * ∫_{[-3, 3]²} (∂_Y ∂_X G)²` for all `p ∈ [-2, 2]²`. -/
lemma sq_le_36_mul_integral_box3_pderivY_pderivX_sq {G : Pt2 → ℝ}
    (hG_sm : ContDiff ℝ smoothOrder G)
    (hG_left : ∀ p : Pt2, p.1 ≤ -5 / 2 → G p = 0)
    (hG_bot : ∀ p : Pt2, p.2 ≤ -5 / 2 → G p = 0)
    {p₀ : Pt2} (hp₀ : p₀ ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    (G p₀) ^ 2 ≤
      36 * ∫ p in Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, (pderivY (pderivX G) p) ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hdX_bot : ∀ x : ℝ, pderivX G (x, -3) = 0 := by
    intro x
    have hopen : IsOpen {q : Pt2 | q.2 < -5 / 2} := isOpen_lt continuous_snd continuous_const
    have hev : G =ᶠ[𝓝 (x, (-3 : ℝ))] fun _ : Pt2 => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by norm_num : ((x, (-3 : ℝ)) : Pt2).2 < -5 / 2)] with q hq
      exact hG_bot q (le_of_lt hq)
    unfold pderivX
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hdiffG : Differentiable ℝ G := hG_sm.differentiable (by simp [smoothOrder])
  have hdiffGX : Differentiable ℝ (pderivX G) :=
    (contDiff_smooth_pderivX hG_sm).differentiable (by simp [smoothOrder])
  have hcontGXY : Continuous (pderivY (pderivX G)) :=
    (contDiff_smooth_pderivY (contDiff_smooth_pderivX hG_sm)).continuous
  have hftc1 : G p₀ = ∫ x in (-3 : ℝ)..p₀.1, pderivX G (x, p₀.2) := by
    have hcont : Continuous (fun x : ℝ => pderivX G (x, p₀.2)) :=
      (contDiff_smooth_pderivX hG_sm).continuous.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_pderivX (hdiffG (x, p₀.2)))
      (hcont.intervalIntegrable _ _)]
    rw [hG_left (-3, p₀.2) (by dsimp; norm_num), sub_zero]
  have hftc2 : ∀ x : ℝ, pderivX G (x, p₀.2) =
      ∫ y in (-3 : ℝ)..p₀.2, pderivY (pderivX G) (x, y) := by
    intro x
    have hcont : Continuous (fun y : ℝ => pderivY (pderivX G) (x, y)) :=
      hcontGXY.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_pderivY (hdiffGX (x, y)))
      (hcont.intervalIntegrable _ _)]
    rw [hdX_bot x, sub_zero]
  have h1d_cs : ∀ {b : ℝ} {φ : ℝ → ℝ}, -3 ≤ b → b ≤ 3 → Continuous φ →
      (∫ t in (-3 : ℝ)..b, φ t) ^ 2 ≤ 6 * ∫ t in Icc (-3 : ℝ) 3, (φ t) ^ 2 := by
    intro b φ hb1 hb2 hφ
    have hint_sq_all : IntegrableOn (fun t => (φ t) ^ 2) (Icc (-3 : ℝ) 3) :=
      (hφ.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    by_cases hbeq : b = -3
    · subst hbeq
      rw [intervalIntegral.integral_same, sq, mul_zero]
      exact mul_nonneg (by norm_num) (MeasureTheory.setIntegral_nonneg measurableSet_Icc
        fun t _ => sq_nonneg (φ t))
    · have hgt : -3 < b := lt_of_le_of_ne hb1 (Ne.symm hbeq)
      let L : ℝ := b - (-3)
      have hL_pos : 0 < L := by dsimp [L]; linarith
      have hL_le6 : L ≤ 6 := by dsimp [L]; linarith
      let I : ℝ := ∫ t in (-3 : ℝ)..b, φ t
      have hnn : 0 ≤ ∫ t in (-3 : ℝ)..b, (φ t - I / L) ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hgt) fun t _ => sq_nonneg _
      let f₁ : ℝ → ℝ := fun s => (φ s) ^ 2
      let f₂ : ℝ → ℝ := fun s => (-2 * (I / L)) * φ s
      let f₃ : ℝ → ℝ := fun _ => (I / L) ^ 2
      have hexp : ∀ t : ℝ, (φ t - I / L) ^ 2 = f₁ t + (f₂ t + f₃ t) := fun t => by
        dsimp [f₁, f₂, f₃]; ring
      have hi1 : IntervalIntegrable f₁ volume (-3) b :=
        (hφ.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable f₂ volume (-3) b :=
        (hφ.const_mul _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable f₃ volume (-3) b :=
        continuous_const.intervalIntegrable _ _
      simp_rw [hexp] at hnn
      rw [intervalIntegral.integral_add hi1 (hi2.add hi3),
          intervalIntegral.integral_add hi2 hi3] at hnn
      dsimp only [f₁, f₂, f₃] at hnn
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul] at hnn
      have hsimp : (-2 * (I / L)) * I + L * (I / L) ^ 2 = -(I ^ 2 / L) := by
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        field_simp [hL_ne]; ring
      change 0 ≤ (∫ t in (-3 : ℝ)..b, (φ t) ^ 2) + ((-2 * (I / L)) * I + L * (I / L) ^ 2) at hnn
      rw [hsimp] at hnn
      have hI_le : I ^ 2 ≤ L * ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := by
        have hdiv : I ^ 2 / L ≤ ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := by linarith
        rwa [div_le_iff₀ hL_pos, mul_comm] at hdiv
      have hsub_int : (∫ t in (-3 : ℝ)..b, (φ t) ^ 2) ≤ ∫ t in Icc (-3 : ℝ) 3, (φ t) ^ 2 := by
        rw [intervalIntegral.integral_of_le hb1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_mono_set hint_sq_all
          (Filter.Eventually.of_forall fun t => sq_nonneg (φ t))
          (Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hb2⟩)
      have hint_nn : 0 ≤ ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 :=
        intervalIntegral.integral_nonneg hb1 fun t _ => sq_nonneg _
      calc I ^ 2 ≤ L * ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := hI_le
        _ ≤ 6 * ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := mul_le_mul_of_nonneg_right hL_le6 hint_nn
        _ ≤ 6 * ∫ t in Icc (-3 : ℝ) 3, (φ t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsub_int (by norm_num)
  have hp1_lo : -3 ≤ p₀.1 := by linarith [hp₀.1.1]
  have hp1_hi : p₀.1 ≤ 3 := by linarith [hp₀.1.2]
  have hp2_lo : -3 ≤ p₀.2 := by linarith [hp₀.2.1]
  have hp2_hi : p₀.2 ≤ 3 := by linarith [hp₀.2.2]
  have houter := h1d_cs (φ := fun x : ℝ => pderivX G (x, p₀.2)) hp1_lo hp1_hi
    ((contDiff_smooth_pderivX hG_sm).continuous.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => p₀.2)))
  rw [← hftc1] at houter
  have hinner : ∀ x : ℝ,
      (pderivX G (x, p₀.2)) ^ 2 ≤ 6 * ∫ y in Icc (-3 : ℝ) 3, (pderivY (pderivX G) (x, y)) ^ 2 := by
    intro x
    rw [hftc2 x]
    exact h1d_cs hp2_lo hp2_hi (hcontGXY.comp (continuous_const.prodMk continuous_id))
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hGXY_int : IntegrableOn (fun p : Pt2 => (pderivY (pderivX G) p) ^ 2) B3
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hcontGXY.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hprod_int : Integrable (fun p : Pt2 => (pderivY (pderivX G) p) ^ 2)
      (((volume : Measure ℝ).restrict (Icc (-3 : ℝ) 3)).prod
        ((volume : Measure ℝ).restrict (Icc (-3 : ℝ) 3))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hGXY_int
  have hprod_eq :
      (∫ x in Icc (-3 : ℝ) 3, ∫ y in Icc (-3 : ℝ) 3, (pderivY (pderivX G) (x, y)) ^ 2) =
      ∫ p in B3, (pderivY (pderivX G) p) ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    dsimp [B3]
    rw [← MeasureTheory.Measure.prod_restrict]
    exact (MeasureTheory.integral_prod (fun p : Pt2 => (pderivY (pderivX G) p) ^ 2) hprod_int).symm
  have hRHS_int : IntegrableOn
      (fun x : ℝ => 6 * ∫ y in Icc (-3 : ℝ) 3, (pderivY (pderivX G) (x, y)) ^ 2)
      (Icc (-3 : ℝ) 3) :=
    (hprod_int.integral_prod_left).const_mul 6
  have hLHS_int : IntegrableOn (fun x : ℝ => (pderivX G (x, p₀.2)) ^ 2) (Icc (-3 : ℝ) 3) :=
    (((contDiff_smooth_pderivX hG_sm).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hmono := MeasureTheory.setIntegral_mono_on hLHS_int hRHS_int measurableSet_Icc
    (fun x _ => hinner x)
  rw [MeasureTheory.integral_const_mul, hprod_eq] at hmono
  linarith

/-- **2D Sobolev Embedding Bound on `[-2, 2]²`**:
For every chart `b : Bool` and every partial-derivative multi-index `dirs : List Bool`,
there exists `C ≥ 0` such that for all `u ∈ SmoothSphereFn` and all `p ∈ [-2, 2]²`,
`|iterPDeriv dirs (u.chart b) p| ≤ C * ‖smoothToSphereH (dirs.length + 2) u‖`. -/
theorem exists_iterPDeriv_box2_sobolev_bound (b : Bool) (dirs : List Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothSphereFn), ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      |iterPDeriv dirs (u.chart b) p| ≤
        C * ‖smoothToSphereH (dirs.length + 2) u‖ := by
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hB3_meas : MeasurableSet B3 := (isClosed_Icc.prod isClosed_Icc).measurableSet
  obtain ⟨M00, hM00⟩ := hB3_cpt.exists_bound_of_continuousOn
    ((contDiff_smooth_pderivY (contDiff_smooth_pderivX contDiff_boxCutoff2)).continuous.pow 2).continuousOn
  obtain ⟨M10, hM10⟩ := hB3_cpt.exists_bound_of_continuousOn
    ((contDiff_smooth_pderivY contDiff_boxCutoff2).continuous.pow 2).continuousOn
  obtain ⟨M01, hM01⟩ := hB3_cpt.exists_bound_of_continuousOn
    ((contDiff_smooth_pderivX contDiff_boxCutoff2).continuous.pow 2).continuousOn
  obtain ⟨M11, hM11⟩ := hB3_cpt.exists_bound_of_continuousOn
    (contDiff_boxCutoff2.continuous.pow 2).continuousOn
  let K_cut : ℝ := max 0 (max (max M00 M10) (max M01 M11))
  have hK_nn : 0 ≤ K_cut := le_max_left 0 _
  obtain ⟨C00, hC00_nn, hC00⟩ := exists_integral_box3_iterPDeriv_sq_le b dirs
  obtain ⟨C10, hC10_nn, hC10⟩ := exists_integral_box3_iterPDeriv_sq_le b (true :: dirs)
  obtain ⟨C01, hC01_nn, hC01⟩ := exists_integral_box3_iterPDeriv_sq_le b (false :: dirs)
  obtain ⟨C11, hC11_nn, hC11⟩ := exists_integral_box3_iterPDeriv_sq_le b (false :: true :: dirs)
  let C_tot : ℝ := 36 * (4 * K_cut * (C00 + C10 + C01 + C11))
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  refine ⟨Real.sqrt C_tot, Real.sqrt_nonneg _, fun u p₀ hp₀ => ?_⟩
  let g : Pt2 → ℝ := iterPDeriv dirs (u.chart b)
  have hg_sm : ContDiff ℝ smoothOrder g := contDiff_smooth_iterPDeriv dirs (u.smooth b)
  let G : Pt2 → ℝ := fun p => boxCutoff2 p * g p
  have hG_sm : ContDiff ℝ smoothOrder G := contDiff_boxCutoff2.mul hg_sm
  have hG_p₀ : G p₀ = g p₀ := by dsimp [G]; rw [boxCutoff2_eq_one hp₀, one_mul]
  have hftc := sq_le_36_mul_integral_box3_pderivY_pderivX_sq hG_sm
    (fun p hp => by dsimp [G, boxCutoff2]; rw [boxCutoff1_eq_zero_of_le hp]; ring)
    (fun p hp => by dsimp [G, boxCutoff2]; rw [boxCutoff1_eq_zero_of_le hp]; ring)
    hp₀
  rw [hG_p₀] at hftc
  have hleib : ∀ p : Pt2,
      pderivY (pderivX G) p =
        pderivY (pderivX boxCutoff2) p * g p +
        pderivY boxCutoff2 p * iterPDeriv (true :: dirs) (u.chart b) p +
        pderivX boxCutoff2 p * iterPDeriv (false :: dirs) (u.chart b) p +
        boxCutoff2 p * iterPDeriv (false :: true :: dirs) (u.chart b) p := by
    intro p
    have hd_c : Differentiable ℝ boxCutoff2 :=
      contDiff_boxCutoff2.differentiable (by simp [smoothOrder])
    have hd_cX : Differentiable ℝ (pderivX boxCutoff2) :=
      (contDiff_smooth_pderivX contDiff_boxCutoff2).differentiable (by simp [smoothOrder])
    have hd_g : Differentiable ℝ g := hg_sm.differentiable (by simp [smoothOrder])
    have hd_gX : Differentiable ℝ (pderivX g) :=
      (contDiff_smooth_pderivX hg_sm).differentiable (by simp [smoothOrder])
    have hGX : pderivX G = fun q => pderivX boxCutoff2 q * g q + boxCutoff2 q * pderivX g q := by
      ext q; exact pderivX_mul (hd_c q) (hd_g q)
    rw [hGX, pderivY_add ((hd_cX p).fun_mul (hd_g p)) ((hd_c p).fun_mul (hd_gX p)),
        pderivY_mul (hd_cX p) (hd_g p), pderivY_mul (hd_c p) (hd_gX p)]
    dsimp [g, iterPDeriv, pderivDir]
    ring
  let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hpt_sq : ∀ p ∈ B3,
      (pderivY (pderivX G) p) ^ 2 ≤
        4 * K_cut * ((g p) ^ 2 +
          (iterPDeriv (true :: dirs) (u.chart b) p) ^ 2 +
          (iterPDeriv (false :: dirs) (u.chart b) p) ^ 2 +
          (iterPDeriv (false :: true :: dirs) (u.chart b) p) ^ 2) := by
    intro p hp
    rw [hleib p]
    have h00 : (pderivY (pderivX boxCutoff2) p) ^ 2 ≤ K_cut := by
      have h1 := hM00 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_left M00 M10).trans (le_max_left _ _)).trans (le_max_right 0 _))
    have h10 : (pderivY boxCutoff2 p) ^ 2 ≤ K_cut := by
      have h1 := hM10 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_right M00 M10).trans (le_max_left _ _)).trans (le_max_right 0 _))
    have h01 : (pderivX boxCutoff2 p) ^ 2 ≤ K_cut := by
      have h1 := hM01 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_left M01 M11).trans (le_max_right _ _)).trans (le_max_right 0 _))
    have h11 : (boxCutoff2 p) ^ 2 ≤ K_cut := by
      have h1 := hM11 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_right M01 M11).trans (le_max_right _ _)).trans (le_max_right 0 _))
    let a₁ := pderivY (pderivX boxCutoff2) p * g p
    let a₂ := pderivY boxCutoff2 p * iterPDeriv (true :: dirs) (u.chart b) p
    let a₃ := pderivX boxCutoff2 p * iterPDeriv (false :: dirs) (u.chart b) p
    let a₄ := boxCutoff2 p * iterPDeriv (false :: true :: dirs) (u.chart b) p
    have h4sq : (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
                 sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
    refine h4sq.trans ?_
    have hb1 : a₁ ^ 2 ≤ K_cut * (g p) ^ 2 := by
      dsimp [a₁]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h00 (sq_nonneg _)
    have hb2 : a₂ ^ 2 ≤ K_cut * (iterPDeriv (true :: dirs) (u.chart b) p) ^ 2 := by
      dsimp [a₂]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
    have hb3 : a₃ ^ 2 ≤ K_cut * (iterPDeriv (false :: dirs) (u.chart b) p) ^ 2 := by
      dsimp [a₃]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h01 (sq_nonneg _)
    have hb4 : a₄ ^ 2 ≤ K_cut * (iterPDeriv (false :: true :: dirs) (u.chart b) p) ^ 2 := by
      dsimp [a₄]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
    linarith
  let q₀₀ : Pt2 → ℝ := fun q => (g q) ^ 2
  let q₁₀ : Pt2 → ℝ := fun q => (iterPDeriv (true :: dirs) (u.chart b) q) ^ 2
  let q₀₁ : Pt2 → ℝ := fun q => (iterPDeriv (false :: dirs) (u.chart b) q) ^ 2
  let q₁₁ : Pt2 → ℝ := fun q => (iterPDeriv (false :: true :: dirs) (u.chart b) q) ^ 2
  have hi_lhs : IntegrableOn (fun p => (pderivY (pderivX G) p) ^ 2) B3 μ :=
    ((contDiff_smooth_pderivY (contDiff_smooth_pderivX hG_sm)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi00 : IntegrableOn q₀₀ B3 μ :=
    (hg_sm.continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi10 : IntegrableOn q₁₀ B3 μ :=
    ((contDiff_smooth_iterPDeriv (true :: dirs) (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi01 : IntegrableOn q₀₁ B3 μ :=
    ((contDiff_smooth_iterPDeriv (false :: dirs) (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi11 : IntegrableOn q₁₁ B3 μ :=
    ((contDiff_smooth_iterPDeriv (false :: true :: dirs) (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi00_10 : IntegrableOn (fun p => q₀₀ p + q₁₀ p) B3 μ := hi00.add hi10
  have hi00_10_01 : IntegrableOn (fun p => (q₀₀ p + q₁₀ p) + q₀₁ p) B3 μ := hi00_10.add hi01
  have hi_sum : IntegrableOn (fun p => ((q₀₀ p + q₁₀ p) + q₀₁ p) + q₁₁ p) B3 μ :=
    hi00_10_01.add hi11
  have hi_rhs : IntegrableOn
      (fun p => 4 * K_cut * (((q₀₀ p + q₁₀ p) + q₀₁ p) + q₁₁ p)) B3 μ :=
    hi_sum.const_mul (4 * K_cut)
  have hint_mono := MeasureTheory.setIntegral_mono_on hi_lhs hi_rhs hB3_meas (fun p hp => by
    dsimp only [q₀₀, q₁₀, q₀₁, q₁₁]; exact hpt_sq p hp)
  rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hi00_10_01 hi11,
      MeasureTheory.integral_add hi00_10 hi01,
      MeasureTheory.integral_add hi00 hi10] at hint_mono
  dsimp only [q₀₀, q₁₀, q₀₁, q₁₁] at hint_mono
  have hm00 : (∫ p in B3, (g p) ^ 2 ∂μ) ≤ C00 * sphereSobolevInner (dirs.length + 2) u u :=
    (hC00 u).trans (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (by omega) u) hC00_nn)
  have hm10 : (∫ p in B3, (iterPDeriv (true :: dirs) (u.chart b) p) ^ 2 ∂μ) ≤
      C10 * sphereSobolevInner (dirs.length + 2) u u :=
    (hC10 u).trans (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (by simp) u) hC10_nn)
  have hm01 : (∫ p in B3, (iterPDeriv (false :: dirs) (u.chart b) p) ^ 2 ∂μ) ≤
      C01 * sphereSobolevInner (dirs.length + 2) u u :=
    (hC01 u).trans (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (by simp) u) hC01_nn)
  have hm11 : (∫ p in B3, (iterPDeriv (false :: true :: dirs) (u.chart b) p) ^ 2 ∂μ) ≤
      C11 * sphereSobolevInner (dirs.length + 2) u u :=
    hC11 u
  have hsq_final : (g p₀) ^ 2 ≤ C_tot * sphereSobolevInner (dirs.length + 2) u u := by
    dsimp [C_tot]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hC_tot_nn, ← norm_smoothToSphereH] at hsqrt
  exact hsqrt

/-- Fixed uniform constant `sobolevBox2Const b dirs ≥ 0` bounding `|iterPDeriv dirs (u.chart b) p|`
on `[-2, 2]²` by `sobolevBox2Const b dirs * ‖smoothToSphereH (dirs.length + 2) u‖`. -/
noncomputable def sobolevBox2Const (b : Bool) (dirs : List Bool) : ℝ :=
  (exists_iterPDeriv_box2_sobolev_bound b dirs).choose

lemma sobolevBox2Const_nonneg (b : Bool) (dirs : List Bool) :
    0 ≤ sobolevBox2Const b dirs :=
  (exists_iterPDeriv_box2_sobolev_bound b dirs).choose_spec.1

lemma abs_iterPDeriv_le_sobolevBox2Const (b : Bool) (dirs : List Bool)
    (u : SmoothSphereFn) {p : Pt2} (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    |iterPDeriv dirs (u.chart b) p| ≤
      sobolevBox2Const b dirs * ‖smoothToSphereH (dirs.length + 2) u‖ :=
  (exists_iterPDeriv_box2_sobolev_bound b dirs).choose_spec.2 u p hp

/-- Linear functional `u ↦ iterPDeriv dirs (u.chart b) p` on `SmoothSphereFn`. -/
def iterPDerivEvalLM (dirs : List Bool) (b : Bool) (p : Pt2) : SmoothSphereFn →ₗ[ℝ] ℝ := by
  induction dirs generalizing p with
  | nil =>
    exact
      { toFun := fun u => u.chart b p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  | cons d dirs _ =>
    exact
      { toFun := fun u => iterPDeriv (d :: dirs) (u.chart b) p
        map_add' := fun u₁ u₂ => by
          have hadd_sm : ∀ (dirs' : List Bool) (q : Pt2),
              iterPDeriv dirs' ((u₁ + u₂).chart b) q =
                iterPDeriv dirs' (u₁.chart b) q + iterPDeriv dirs' (u₂.chart b) q := by
            intro dirs'
            induction dirs' with
            | nil => intro q; rfl
            | cons d' ds ih =>
              intro q
              simp only [iterPDeriv]
              have hfun : iterPDeriv ds ((u₁ + u₂).chart b) =
                  fun z => iterPDeriv ds (u₁.chart b) z + iterPDeriv ds (u₂.chart b) z :=
                funext ih
              rw [hfun]
              exact pderivDir_add d'
                ((contDiff_smooth_iterPDeriv ds (u₁.smooth b)).differentiable (by simp [smoothOrder]) q)
                ((contDiff_smooth_iterPDeriv ds (u₂.smooth b)).differentiable (by simp [smoothOrder]) q)
          exact hadd_sm (d :: dirs) p
        map_smul' := fun c u => by
          have hsmul_sm : ∀ (dirs' : List Bool) (q : Pt2),
              iterPDeriv dirs' ((c • u).chart b) q =
                c * iterPDeriv dirs' (u.chart b) q := by
            intro dirs'
            induction dirs' with
            | nil => intro q; rfl
            | cons d' ds ih =>
              intro q
              simp only [iterPDeriv, RingHom.id_apply, smul_eq_mul]
              have hfun : iterPDeriv ds ((c • u).chart b) =
                  fun z => c * iterPDeriv ds (u.chart b) z :=
                funext ih
              rw [hfun]
              have hm := pderivDir_mul d' (differentiableAt_const c)
                ((contDiff_smooth_iterPDeriv ds (u.smooth b)).differentiable (by simp [smoothOrder]) q)
              have hc0 : pderivDir d' (fun _ : Pt2 => c) q = 0 := by
                cases d' <;> simp [pderivDir, pderivX_const, pderivY_const]
              rw [hc0, zero_mul, zero_add] at hm
              exact hm
          simpa using hsmul_sm (d :: dirs) p }

@[simp] lemma iterPDerivEvalLM_apply (dirs : List Bool) (b : Bool) (p : Pt2) (u : SmoothSphereFn) :
    iterPDerivEvalLM dirs b p u = iterPDeriv dirs (u.chart b) p := by
  cases dirs <;> rfl

/-- Continuous linear evaluation functional `u ↦ (∂^{dirs} u_b)(p)` on `SphereH s`
for `dirs.length + 2 ≤ s` and `p ∈ [-2, 2]²`. -/
noncomputable def evalIterPDerivCLM (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (b : Bool) (p : Pt2) (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    SphereH s →L[ℝ] ℝ :=
  let valLM : SpherePreH (dirs.length + 2) →ₗ[ℝ] SmoothSphereFn :=
    { toFun := SpherePreH.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let preLM : SpherePreH (dirs.length + 2) →ₗ[ℝ] ℝ :=
    (iterPDerivEvalLM dirs b p).comp valLM
  let preCLM : SpherePreH (dirs.length + 2) →L[ℝ] ℝ :=
    preLM.mkContinuous (sobolevBox2Const b dirs) fun u => by
      rw [Real.norm_eq_abs]
      have hval : preLM u = iterPDeriv dirs (u.val.chart b) p := by
        dsimp [preLM, valLM]; simp
      rw [hval]
      have h1 := abs_iterPDeriv_le_sobolevBox2Const b dirs u.val hp
      have hnorm : ‖smoothToSphereH (dirs.length + 2) u.val‖ = ‖u‖ :=
        (preToSphereHLI (dirs.length + 2)).norm_map u
      rwa [hnorm] at h1
  let baseCLM : SphereH (dirs.length + 2) →L[ℝ] ℝ :=
    preCLM.extend
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2))
  baseCLM.comp (sphereIncl s (dirs.length + 2) hs)

@[simp] lemma evalIterPDerivCLM_smooth (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (b : Bool) (p : Pt2) (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) (f : SmoothSphereFn) :
    evalIterPDerivCLM s dirs hs b p hp (smoothToSphereH s f) =
      iterPDeriv dirs (f.chart b) p := by
  unfold evalIterPDerivCLM
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [sphereIncl_smooth]
  have hd : DenseRange
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2)) :=
    UniformSpace.Completion.denseRange_coe
  have hui : IsUniformInducing
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2)) :=
    UniformSpace.Completion.isUniformInducing_coe _
  have hcoe : smoothToSphereH (dirs.length + 2) f =
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2)) ⟨f⟩ := rfl
  rw [hcoe, ContinuousLinearMap.extend_eq _ hd hui]
  simp

lemma abs_evalIterPDerivCLM_le (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (b : Bool) (p : Pt2) (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) (u : SphereH s) :
    |evalIterPDerivCLM s dirs hs b p hp u| ≤ sobolevBox2Const b dirs * ‖u‖ := by
  let L := evalIterPDerivCLM s dirs hs b p hp
  refine le_of_smoothToSphereH_le (continuous_abs.comp L.continuous)
    (continuous_const.mul continuous_norm) (fun f => ?_) u
  dsimp [L]
  rw [evalIterPDerivCLM_smooth]
  refine (abs_iterPDeriv_le_sobolevBox2Const b dirs f hp).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sobolevBox2Const_nonneg b dirs)
  rw [← sphereIncl_smooth s (dirs.length + 2) hs f]
  exact norm_sphereIncl_le s (dirs.length + 2) hs (smoothToSphereH s f)

/-- Global two-chart pointwise evaluation `evalChartH s hs u b p` of `u ∈ SphereH s` (`s ≥ 2`),
defined directly by `evalIterPDerivCLM s [] hs b p` on `[-2, 2]²` (which contains `stereoDisk2 4`)
and by stereographic transition into `[-2, 2]²` outside `[-2, 2]²`. -/
noncomputable def evalChartH (s : ℕ) (hs : 2 ≤ s) (u : SphereH s) (b : Bool) (p : Pt2) : ℝ :=
  by
    classical
    exact if hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 then
      evalIterPDerivCLM s [] hs b p hp u
    else
      have hp_gt4 : 4 < normSq2 p := by
        by_contra hle
        exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      have htr_mem : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
        apply mem_box2_of_normSq2_le_four
        rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
        linarith
      evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_mem u

lemma evalChartH_eq_box (s : ℕ) (hs : 2 ≤ s) (u : SphereH s) (b : Bool)
    {p : Pt2} (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    evalChartH s hs u b p = evalIterPDerivCLM s [] hs b p hp u := by
  unfold evalChartH
  split_ifs with h
  · rfl
  · exact absurd hp h

@[simp] lemma evalChartH_smooth (s : ℕ) (hs : 2 ≤ s) (f : SmoothSphereFn)
    (b : Bool) (p : Pt2) :
    evalChartH s hs (smoothToSphereH s f) b p = f.chart b p := by
  unfold evalChartH
  split_ifs with hp
  · simp [iterPDeriv]
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle
      exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    rw [evalIterPDerivCLM_smooth]
    dsimp [iterPDeriv]
    exact f.transition_bool b hne

lemma evalChartH_transition (s : ℕ) (hs : 2 ≤ s) (u : SphereH s)
    {p : Pt2} (hp1 : (1 / 4 : ℝ) ≤ normSq2 p) (hp2 : normSq2 p ≤ 4) :
    evalChartH s hs u false (stereoTransition2 p) = evalChartH s hs u true p := by
  have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
  have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := mem_box2_of_normSq2_le_four hp2
  have htr_box : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
    apply mem_box2_of_normSq2_le_four
    rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
    linarith
  let L₁ := evalIterPDerivCLM s [] hs false (stereoTransition2 p) htr_box
  let L₂ := evalIterPDerivCLM s [] hs true p hp_box
  rw [evalChartH_eq_box s hs u false htr_box, evalChartH_eq_box s hs u true hp_box]
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by
      dsimp [L₁, L₂]
      rw [evalIterPDerivCLM_smooth, evalIterPDerivCLM_smooth]
      dsimp [iterPDeriv]
      exact f.transition p hne)) u

/-- Open interior square `(-2, 2)² ⊂ [-2, 2]²` containing `stereoDisk2 4 = {X² + Y² < 4}`. -/
def openBox2 : Set Pt2 := Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2

lemma isOpen_openBox2 : IsOpen openBox2 := isOpen_Ioo.prod isOpen_Ioo

lemma openBox2_subset_box2 : openBox2 ⊆ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma stereoDisk2_four_subset_openBox2 : stereoDisk2 4 ⊆ openBox2 := by
  rintro ⟨x, y⟩ hxy
  unfold stereoDisk2 normSq2 at hxy; dsimp at hxy
  have hx : x ^ 2 < 2 ^ 2 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 < 2 ^ 2 := by nlinarith [sq_nonneg x]
  rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hx hy
  exact ⟨abs_lt.mp hx, abs_lt.mp hy⟩

/-- Pointwise evaluation of `iterPDeriv dirs` on `openBox2` for `u ∈ SphereH s` (`dirs.length + 2 ≤ s`). -/
noncomputable def evalIterOpenBox (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (u : SphereH s) (b : Bool) (p : Pt2) : ℝ :=
  by
    classical
    exact if hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 then
      evalIterPDerivCLM s dirs hs b p hp u
    else 0

lemma exists_smooth_seq_tendsto_sphereH {s : ℕ} (u : SphereH s) :
    ∃ f : ℕ → SmoothSphereFn,
      Filter.Tendsto (fun n => smoothToSphereH s (f n)) Filter.atTop (𝓝 u) := by
  have happrox : ∀ n : ℕ, ∃ fn : SmoothSphereFn,
      dist (smoothToSphereH s fn) u < 1 / ((n : ℝ) + 1) := by
    intro n
    have huniv : closure (Set.range (smoothToSphereH s)) = Set.univ :=
      (denseRange_smoothToSphereH s).closure_eq
    have hu : u ∈ closure (Set.range (smoothToSphereH s)) := by rw [huniv]; trivial
    obtain ⟨_, ⟨fn, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hu (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨fn, by rwa [dist_comm]⟩
  choose f hf using happrox
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨N₀, fun n hn => (hf n).trans ?_⟩
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
  have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  nlinarith

/-- Classical `C^m` smoothness and exact Fréchet derivative identification of `evalIterOpenBox`
on `openBox2 = (-2, 2)²` whenever `m + dirs.length + 2 ≤ s`. -/
theorem hasFDerivAt_and_contDiffOn_evalIterOpenBox :
    (∀ (s : ℕ) (dirs : List Bool) (hs1 : dirs.length + 3 ≤ s)
        (u : SphereH s) (b : Bool), ∀ p ∈ openBox2,
      HasFDerivAt (evalIterOpenBox s dirs (by omega) u b)
        ((evalIterOpenBox s (true :: dirs) hs1 u b p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (evalIterOpenBox s (false :: dirs) hs1 u b p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
    (∀ (m : ℕ) (s : ℕ) (dirs : List Bool) (hsm : m + dirs.length + 2 ≤ s)
        (u : SphereH s) (b : Bool),
      ContDiffOn ℝ (m : WithTop ℕ∞) (evalIterOpenBox s dirs (by omega) u b) openBox2) := by
  have h_unif : ∀ (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
      (u : SphereH s) (b : Bool) (f : ℕ → SmoothSphereFn),
      Filter.Tendsto (fun n => smoothToSphereH s (f n)) Filter.atTop (𝓝 u) →
      TendstoUniformlyOn (fun n p => iterPDeriv dirs ((f n).chart b) p)
        (evalIterOpenBox s dirs hs u b) Filter.atTop openBox2 := by
    intro s dirs hs u b f hf_tend
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C := sobolevBox2Const b dirs + 1
    have hC_pos : 0 < C := by
      dsimp [C]; linarith [sobolevBox2Const_nonneg b dirs]
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hf_tend (ε / C) (div_pos hε hC_pos)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn p hp => ?_⟩
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := openBox2_subset_box2 hp
    have heval_eq : evalIterOpenBox s dirs hs u b p = evalIterPDerivCLM s dirs hs b p hp_box u := by
      unfold evalIterOpenBox
      split_ifs with h
      · rfl
      · exact absurd hp_box h
    rw [heval_eq, Real.dist_eq, ← evalIterPDerivCLM_smooth s dirs hs b p hp_box (f n),
        ← map_sub]
    have hbd := abs_evalIterPDerivCLM_le s dirs hs b p hp_box (u - smoothToSphereH s (f n))
    have hnorm_lt : ‖u - smoothToSphereH s (f n)‖ < ε / C := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hN₀ n hn
    calc |evalIterPDerivCLM s dirs hs b p hp_box (u - smoothToSphereH s (f n))|
        ≤ sobolevBox2Const b dirs * ‖u - smoothToSphereH s (f n)‖ := hbd
      _ ≤ C * ‖u - smoothToSphereH s (f n)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp [C]; linarith
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  have h_fderiv : ∀ (s : ℕ) (dirs : List Bool) (hs1 : dirs.length + 3 ≤ s)
      (u : SphereH s) (b : Bool), ∀ p ∈ openBox2,
      HasFDerivAt (evalIterOpenBox s dirs (by omega) u b)
        ((evalIterOpenBox s (true :: dirs) hs1 u b p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (evalIterOpenBox s (false :: dirs) hs1 u b p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro s dirs hs1 u b p hp
    obtain ⟨f, hf_tend⟩ := exists_smooth_seq_tendsto_sphereH u
    have hu0 := h_unif s dirs (by omega) u b f hf_tend
    have huX := h_unif s (true :: dirs) hs1 u b f hf_tend
    have huY := h_unif s (false :: dirs) hs1 u b f hf_tend
    let f' : ℕ → Pt2 → (Pt2 →L[ℝ] ℝ) := fun n q =>
      (iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let g' : Pt2 → (Pt2 →L[ℝ] ℝ) := fun q =>
      (evalIterOpenBox s (true :: dirs) hs1 u b q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (evalIterOpenBox s (false :: dirs) hs1 u b q) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hu_f' : TendstoUniformlyOn f' g' Filter.atTop openBox2 := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let B_clm : ℝ := ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ + ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ + 1
      have hB_pos : 0 < B_clm := by
        dsimp [B_clm]; positivity
      have hX_ev := Metric.tendstoUniformlyOn_iff.mp huX (ε / (2 * B_clm)) (by positivity)
      have hY_ev := Metric.tendstoUniformlyOn_iff.mp huY (ε / (2 * B_clm)) (by positivity)
      filter_upwards [hX_ev, hY_ev] with n hnX hnY q hq
      rw [dist_eq_norm]
      dsimp [f', g']
      have hrew :
          ((evalIterOpenBox s (true :: dirs) hs1 u b q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (evalIterOpenBox s (false :: dirs) hs1 u b q) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          ((iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (evalIterOpenBox s (true :: dirs) hs1 u b q -
            iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (evalIterOpenBox s (false :: dirs) hs1 u b q -
            iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        module
      rw [hrew]
      have hdX : |evalIterOpenBox s (true :: dirs) hs1 u b q -
          iterPDeriv (true :: dirs) ((f n).chart b) q| < ε / (2 * B_clm) := by
        simpa [Real.dist_eq] using hnX q hq
      have hdY : |evalIterOpenBox s (false :: dirs) hs1 u b q -
          iterPDeriv (false :: dirs) ((f n).chart b) q| < ε / (2 * B_clm) := by
        simpa [Real.dist_eq] using hnY q hq
      calc ‖(evalIterOpenBox s (true :: dirs) hs1 u b q -
              iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (evalIterOpenBox s (false :: dirs) hs1 u b q -
              iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
          ≤ |evalIterOpenBox s (true :: dirs) hs1 u b q -
              iterPDeriv (true :: dirs) ((f n).chart b) q| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            |evalIterOpenBox s (false :: dirs) hs1 u b q -
              iterPDeriv (false :: dirs) ((f n).chart b) q| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
                rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |evalIterOpenBox s (true :: dirs) hs1 u b q -
              iterPDeriv (true :: dirs) ((f n).chart b) q| * B_clm +
            |evalIterOpenBox s (false :: dirs) hs1 u b q -
              iterPDeriv (false :: dirs) ((f n).chart b) q| * B_clm := by
              refine add_le_add
                (mul_le_mul_of_nonneg_left (by dsimp [B_clm]; linarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ)]) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (by dsimp [B_clm]; linarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ ℝ)]) (abs_nonneg _))
        _ < (ε / (2 * B_clm)) * B_clm + (ε / (2 * B_clm)) * B_clm :=
              add_lt_add (mul_lt_mul_of_pos_right hdX hB_pos) (mul_lt_mul_of_pos_right hdY hB_pos)
        _ = ε := by
              have hne : B_clm ≠ 0 := ne_of_gt hB_pos
              field_simp [hne]; ring
    have hfn_deriv : ∀ (n : ℕ), ∀ q ∈ openBox2,
        HasFDerivAt (fun z => iterPDeriv dirs ((f n).chart b) z) (f' n q) q := by
      intro n q _
      have hd := (contDiff_smooth_iterPDeriv dirs ((f n).smooth b)).differentiable
        (by simp [smoothOrder]) q
      refine hd.hasFDerivAt.congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun v => ?_
      rw [fderiv_pt2_apply]
      simp [f', iterPDeriv, pderivDir]
      ring
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_openBox2 hu_f' hfn_deriv
      (fun q hq => hu0.tendsto_at hq) hp
  refine ⟨h_fderiv, ?_⟩
  intro m
  induction m with
  | zero =>
    intro s dirs hsm u b
    rw [Nat.cast_zero, contDiffOn_zero]
    obtain ⟨f, hf_tend⟩ := exists_smooth_seq_tendsto_sphereH u
    have hu0 := h_unif s dirs (by omega) u b f hf_tend
    exact hu0.continuousOn ((Filter.Eventually.of_forall fun n =>
      (contDiff_smooth_iterPDeriv dirs ((f n).smooth b)).continuous.continuousOn).frequently)
  | succ m ih =>
    intro s dirs hsm u b
    have hs1 : dirs.length + 3 ≤ s := by omega
    have hdiff_on : DifferentiableOn ℝ (evalIterOpenBox s dirs (by omega) u b) openBox2 :=
      fun q hq => (h_fderiv s dirs hs1 u b q hq).differentiableAt.differentiableWithinAt
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderivWithin hdiff_on (fun h => absurd h (by simp)) ?_
    have hfderiv_eq : Set.EqOn
        (fun q => fderivWithin ℝ (evalIterOpenBox s dirs (by omega) u b) openBox2 q)
        (fun q =>
          (evalIterOpenBox s (true :: dirs) hs1 u b q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (evalIterOpenBox s (false :: dirs) hs1 u b q) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        openBox2 := by
      intro q hq
      dsimp only
      rw [fderivWithin_of_isOpen isOpen_openBox2 hq]
      exact (h_fderiv s dirs hs1 u b q hq).fderiv
    refine ContDiffOn.congr ?_ hfderiv_eq
    have hcX : ContDiffOn ℝ (m : WithTop ℕ∞)
        (evalIterOpenBox s (true :: dirs) hs1 u b) openBox2 :=
      ih s (true :: dirs) (by simp; omega) u b
    have hcY : ContDiffOn ℝ (m : WithTop ℕ∞)
        (evalIterOpenBox s (false :: dirs) hs1 u b) openBox2 :=
      ih s (false :: dirs) (by simp; omega) u b
    exact (hcX.smul contDiffOn_const).add (hcY.smul contDiffOn_const)

/-- **`C^k` Classical Regularity of `evalChartH` on `stereoDisk2 4`**:
For every `u ∈ SphereH s` with `k + 2 ≤ s`, `evalChartH s _ u b` is `C^k` on `openBox2 = (-2, 2)²`
(and hence on `stereoDisk2 4 = {X² + Y² < 4}`). -/
theorem contDiffOn_evalChartH_openBox2 {k s : ℕ} (hks : k + 2 ≤ s)
    (u : SphereH s) (b : Bool) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (evalChartH s (by omega) u b) openBox2 := by
  have h1 := hasFDerivAt_and_contDiffOn_evalIterOpenBox.2 k s [] (by simpa using hks) u b
  refine h1.congr fun p hp => ?_
  have hp_box := openBox2_subset_box2 hp
  rw [evalChartH_eq_box s (by omega) u b hp_box]
  unfold evalIterOpenBox
  split_ifs with h
  · rfl
  · exact absurd hp_box h

theorem contDiffOn_evalChartH_stereoDisk2_four {k s : ℕ} (hks : k + 2 ≤ s)
    (u : SphereH s) (b : Bool) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (evalChartH s (by omega) u b) (stereoDisk2 4) :=
  (contDiffOn_evalChartH_openBox2 hks u b).mono stereoDisk2_four_subset_openBox2

/-- **Classical Killing-Derivative Identification on `openBox2` (`s ≥ 3`)**:
For every `u ∈ SphereH (s + 1)` with `2 ≤ s`, `j ∈ Fin 3`, `b : Bool`, and `p ∈ openBox2`,
`evalChartH s _ (killLH j s u) b p = killChart b j (evalChartH (s + 1) _ u b) p`. -/
theorem evalChartH_killLH_eq_killChart {s : ℕ} (hs : 2 ≤ s)
    (j : Fin 3) (u : SphereH (s + 1)) (b : Bool) {p : Pt2} (hp : p ∈ openBox2) :
    evalChartH s hs (killLH j s u) b p =
      killChart b j (evalChartH (s + 1) (by omega) u b) p := by
  have hp_box := openBox2_subset_box2 hp
  have hev : evalChartH (s + 1) (by omega) u b =ᶠ[𝓝 p]
      evalIterOpenBox (s + 1) [] (by simp; omega) u b := by
    filter_upwards [isOpen_openBox2.mem_nhds hp] with q hq
    have hq_box := openBox2_subset_box2 hq
    rw [evalChartH_eq_box _ _ _ _ hq_box]
    unfold evalIterOpenBox
    split_ifs with h
    · rfl
    · exact absurd hq_box h
  have hfderiv := hasFDerivAt_and_contDiffOn_evalIterOpenBox.1 (s + 1) [] (by simp; omega) u b p hp
  have hpX : pderivX (evalChartH (s + 1) (by omega) u b) p =
      evalIterPDerivCLM (s + 1) [true] (by simp; omega) b p hp_box u := by
    unfold pderivX
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, hfderiv.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
    unfold evalIterOpenBox
    split_ifs with h
    · rfl
    · exact absurd hp_box h
  have hpY : pderivY (evalChartH (s + 1) (by omega) u b) p =
      evalIterPDerivCLM (s + 1) [false] (by simp; omega) b p hp_box u := by
    unfold pderivY
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, hfderiv.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add]
    unfold evalIterOpenBox
    split_ifs with h
    · rfl
    · exact absurd hp_box h
  rw [evalChartH_eq_box s hs (killLH j s u) b hp_box, killChart, hpX, hpY]
  let L₁ : SphereH (s + 1) →L[ℝ] ℝ :=
    (evalIterPDerivCLM s [] hs b p hp_box).comp (killLH j s)
  let L₂ : SphereH (s + 1) →L[ℝ] ℝ :=
    (killVecX b j p) • evalIterPDerivCLM (s + 1) [true] (by simp; omega) b p hp_box +
    (killVecY b j p) • evalIterPDerivCLM (s + 1) [false] (by simp; omega) b p hp_box
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by
      dsimp [L₁, L₂]
      simp [iterPDeriv, pderivDir, killChart])) u

/-- **Pointwise Vanishing Criterion on `SphereH s` (`s ≥ 2`)**:
If `evalChartH s hs u b p = 0` for all `b : Bool` and all `p` with `normSq2 p < 2`, then `u = 0`. -/
theorem eq_zero_of_evalChartH_eq_zero {s : ℕ} (hs : 2 ≤ s) {u : SphereH s}
    (hzero : ∀ (b : Bool) (p : Pt2), normSq2 p < 2 → evalChartH s hs u b p = 0) :
    u = 0 := by
  apply sphereIncl_injective s 0 (Nat.zero_le s)
  rw [map_zero]
  suffices hnorm0 : ‖sphereIncl s 0 (Nat.zero_le s) u‖ = 0 from norm_eq_zero.mp hnorm0
  obtain ⟨f, hf_tend⟩ := exists_smooth_seq_tendsto_sphereH u
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let C0 : ℝ := max (sobolevBox2Const true []) (sobolevBox2Const false []) + 1
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    linarith [sobolevBox2Const_nonneg true [],
              le_max_left (sobolevBox2Const true []) (sobolevBox2Const false [])]
  let V : ℝ := sphereIntegral 1 + 1
  have hV_pos : 0 < V := by
    dsimp [V]; linarith [sphereIntegral_one_pos]
  let δ : ℝ := ε / (2 * (1 + C0 * Real.sqrt V))
  have hδ_pos : 0 < δ := by
    dsimp [δ]; positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hf_tend δ hδ_pos
  have hdist : ‖u - smoothToSphereH s (f N₀)‖ < δ := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hN₀ N₀ le_rfl
  have hfn_pt : ∀ (b : Bool) (p : Pt2), normSq2 p < 2 →
      |(f N₀).chart b p| ≤ C0 * δ := by
    intro b p hp
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 :=
      mem_box2_of_normSq2_le_four (by linarith)
    have h0 := hzero b p hp
    rw [evalChartH_eq_box s hs u b hp_box] at h0
    have heq : (f N₀).chart b p =
        evalIterPDerivCLM s [] hs b p hp_box (smoothToSphereH s (f N₀) - u) := by
      rw [map_sub, h0, sub_zero, evalIterPDerivCLM_smooth]; rfl
    rw [heq]
    have hbd := abs_evalIterPDerivCLM_le s [] hs b p hp_box (smoothToSphereH s (f N₀) - u)
    rw [norm_sub_rev] at hbd
    have hC_le : sobolevBox2Const b [] ≤ C0 := by
      dsimp [C0]
      cases b
      · linarith [le_max_right (sobolevBox2Const true []) (sobolevBox2Const false [])]
      · linarith [le_max_left (sobolevBox2Const true []) (sobolevBox2Const false [])]
    calc |evalIterPDerivCLM s [] hs b p hp_box (smoothToSphereH s (f N₀) - u)|
        ≤ sobolevBox2Const b [] * ‖u - smoothToSphereH s (f N₀)‖ := hbd
      _ ≤ C0 * ‖u - smoothToSphereH s (f N₀)‖ :=
          mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
      _ ≤ C0 * δ := mul_le_mul_of_nonneg_left (le_of_lt hdist) (le_of_lt hC0_pos)
  have hfn_L2 : ‖smoothToSphereH 0 (f N₀)‖ ≤ C0 * δ * Real.sqrt V := by
    have hsq : ‖smoothToSphereH 0 (f N₀)‖ ^ 2 ≤ (C0 * δ * Real.sqrt V) ^ 2 := by
      rw [norm_sq_smoothToSphereH, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hV_pos)]
      simp only [sphereSobolevInner]
      have hint_le :
          sphereIntegral ((f N₀) * (f N₀)) ≤
          sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn)) := by
        suffices hnn : 0 ≤ sphereIntegral
            (((C0 * δ) ^ 2) • (1 : SmoothSphereFn) - (f N₀) * (f N₀)) by
          have hsub : sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn) - (f N₀) * (f N₀)) =
              sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn)) -
                sphereIntegral ((f N₀) * (f N₀)) :=
            map_sub sphereIntegralLM _ _
          linarith
        unfold sphereIntegral
        refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
        by_cases hp : normSq2 p < 2
        · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hfn_pt b p hp) 2
          rw [sq_abs, sq] at h1
          simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
            SmoothSphereFn.one_chart, SmoothSphereFn.mul_chart, mul_one]
          exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) (by linarith))
            (le_of_lt (roundAreaWeight2_pos p))
        · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp
      have hrhs : sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn)) =
          (C0 * δ) ^ 2 * sphereIntegral 1 := by
        change sphereIntegralLM _ = _
        rw [map_smul, sphereIntegralLM_apply, smul_eq_mul]
      have hV_gt : sphereIntegral 1 ≤ V := by dsimp [V]; linarith
      nlinarith [sq_nonneg (C0 * δ)]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
  calc ‖sphereIncl s 0 (Nat.zero_le s) u‖
      ≤ ‖sphereIncl s 0 (Nat.zero_le s) (u - smoothToSphereH s (f N₀))‖ +
        ‖sphereIncl s 0 (Nat.zero_le s) (smoothToSphereH s (f N₀))‖ := by
        have hsplit : u = (u - smoothToSphereH s (f N₀)) + smoothToSphereH s (f N₀) := by abel
        conv_lhs => rw [hsplit]
        rw [map_add]
        exact norm_add_le _ _
    _ ≤ ‖u - smoothToSphereH s (f N₀)‖ + ‖smoothToSphereH 0 (f N₀)‖ := by
        rw [sphereIncl_smooth]
        exact add_le_add (norm_sphereIncl_le s 0 _ _) le_rfl
    _ ≤ δ + C0 * δ * Real.sqrt V := add_le_add (le_of_lt hdist) hfn_L2
    _ = ε / 2 := by
        dsimp [δ]
        have hne : (1 + C0 * Real.sqrt V) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ ε := by linarith

/-! #### Smooth Multipliers, All-Order Sobolev Banach Algebra (`s ≥ 3`), and Nonlinear Analytic Calculus -/

lemma banach_hasSum_of_norm_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → E} {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n : ℕ, ‖f n‖ ≤ g n) :
    HasSum f (∑' n : ℕ, f n) :=
  (Summable.of_norm_bounded hg h).hasSum

lemma banach_norm_tsum_le {E : Type*}
    [NormedAddCommGroup E] {f : ℕ → E} {g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n : ℕ, ‖f n‖ ≤ g n) :
    ‖∑' n : ℕ, f n‖ ≤ ∑' n : ℕ, g n := by
  have hfn : Summable (fun n : ℕ => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) h hg
  exact (norm_tsum_le_tsum_norm hfn).trans (Summable.tsum_le_tsum h hfn hg)

lemma banach_map_tsum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E} {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n : ℕ, ‖f n‖ ≤ g n)
    (L : E →L[ℝ] F) :
    L (∑' n : ℕ, f n) = ∑' n : ℕ, L (f n) :=
  (((Summable.of_norm_bounded hg h).hasSum).mapL L).tsum_eq.symm

lemma banach_tsum_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f₁ f₂ : ℕ → E} {g₁ g₂ : ℕ → ℝ}
    (hg₁ : Summable g₁) (h₁ : ∀ n : ℕ, ‖f₁ n‖ ≤ g₁ n)
    (hg₂ : Summable g₂) (h₂ : ∀ n : ℕ, ‖f₂ n‖ ≤ g₂ n) :
    (∑' n : ℕ, f₁ n) - (∑' n : ℕ, f₂ n) = ∑' n : ℕ, (f₁ n - f₂ n) :=
  (((Summable.of_norm_bounded hg₁ h₁).hasSum).sub
    ((Summable.of_norm_bounded hg₂ h₂).hasSum)).tsum_eq.symm

noncomputable def extendBilinCompletion {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) :
    E →L[ℝ] E →L[ℝ] E :=
  (B₀.mkContinuous C hB₀).extend ι

lemma extendBilinCompletion_eq {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (hd : DenseRange ι) (hui : IsUniformInducing ι)
    (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) (p : P) :
    extendBilinCompletion ι B₀ C hB₀ (ι p) = B₀ p := by
  unfold extendBilinCompletion
  rw [ContinuousLinearMap.extend_eq _ hd hui]
  rfl

lemma norm_extendBilinCompletion_le {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (hd : DenseRange ι) (hui : IsUniformInducing ι)
    (hnorm_ι : ∀ p : P, ‖ι p‖ = ‖p‖)
    (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) (u v : E) :
    ‖extendBilinCompletion ι B₀ C hB₀ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let B := extendBilinCompletion ι B₀ C hB₀
  have hop : ‖B u‖ ≤ C * ‖u‖ := by
    have hcl : IsClosed {w : E | ‖B w‖ ≤ C * ‖w‖} :=
      isClosed_le (continuous_norm.comp B.continuous) (continuous_const.mul continuous_norm)
    have hsub : Set.range ι ⊆ {w : E | ‖B w‖ ≤ C * ‖w‖} := by
      rintro _ ⟨p, rfl⟩
      change ‖B (ι p)‖ ≤ C * ‖ι p‖
      dsimp [B]
      rw [extendBilinCompletion_eq ι hd hui B₀ C hB₀ p, hnorm_ι p]
      exact hB₀ p
    have huniv : closure (Set.range ι) = Set.univ := hd.closure_eq
    have hu_mem : u ∈ closure (Set.range ι) := by rw [huniv]; trivial
    exact (closure_minimal hsub hcl) hu_mem
  calc ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ (C * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg v)

lemma clm_eq_of_dense_range {X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : X → E} (hd : DenseRange φ)
    {L₁ L₂ : E →L[ℝ] F} (h : ∀ x : X, L₁ (φ x) = L₂ (φ x)) :
    L₁ = L₂ := by
  ext u
  have hcl : IsClosed {w : E | L₁ w = L₂ w} := isClosed_eq L₁.continuous L₂.continuous
  have hsub : Set.range φ ⊆ {w : E | L₁ w = L₂ w} := by
    rintro _ ⟨x, rfl⟩; exact h x
  have huniv : closure (Set.range φ) = Set.univ := hd.closure_eq
  have hu : u ∈ closure (Set.range φ) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hu

lemma clm_bilin_eq_of_dense {X E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : X → E} (hdE : DenseRange φ)
    {ψ : X → F} (hdF : DenseRange ψ)
    {B₁ B₂ : E →L[ℝ] F →L[ℝ] G}
    (h : ∀ x y : X, B₁ (φ x) (ψ y) = B₂ (φ x) (ψ y)) :
    B₁ = B₂ :=
  clm_eq_of_dense_range hdE fun x => clm_eq_of_dense_range hdF (h x)

lemma banach_fixed_point_of_iter {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : E → E) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h0 : ‖T 0‖ ≤ C)
    (hlip : ∀ x y : E, ‖x‖ ≤ C / (1 - r) → ‖y‖ ≤ C / (1 - r) →
      ‖T x - T y‖ ≤ r * ‖x - y‖) :
    ∃ z : E, ‖z‖ ≤ C / (1 - r) ∧ T z = z := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h0
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let x : ℕ → E := fun n => Nat.iterate T n 0
  have hx_succ : ∀ n : ℕ, x (n + 1) = T (x n) := fun n =>
    Function.iterate_succ_apply' T n 0
  have hgeom_le : ∀ n : ℕ, C * (∑ k ∈ Finset.range n, r ^ k) ≤ C / (1 - r) := by
    intro n
    rw [le_div_iff₀ h1mr, mul_assoc, geom_sum_mul_neg]
    refine mul_le_of_le_one_right hC0 ?_
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  have hiter : ∀ n : ℕ,
      ‖x n‖ ≤ C * (∑ k ∈ Finset.range n, r ^ k) ∧
      ‖x (n + 1) - x n‖ ≤ C * r ^ n := by
    intro n
    induction n with
    | zero =>
      dsimp [x]
      simp only [Function.iterate_zero, id_eq, norm_zero, Finset.range_zero,
        Finset.sum_empty, mul_zero, le_rfl, true_and, Function.iterate_one, sub_zero,
        pow_zero, mul_one]
      exact h0
    | succ n ih =>
      obtain ⟨hxn, hdiff_n⟩ := ih
      have hxn1_sum : ‖x (n + 1)‖ ≤ C * (∑ k ∈ Finset.range (n + 1), r ^ k) := by
        have htri : ‖x (n + 1)‖ ≤ ‖x n‖ + ‖x (n + 1) - x n‖ := by
          simpa using norm_add_le (x n) (x (n + 1) - x n)
        calc ‖x (n + 1)‖ ≤ ‖x n‖ + ‖x (n + 1) - x n‖ := htri
          _ ≤ C * (∑ k ∈ Finset.range n, r ^ k) + C * r ^ n := add_le_add hxn hdiff_n
          _ = C * (∑ k ∈ Finset.range (n + 1), r ^ k) := by
              rw [Finset.sum_range_succ]; ring
      refine ⟨hxn1_sum, ?_⟩
      have hlhs : x (n + 1 + 1) - x (n + 1) = T (x (n + 1)) - T (x n) :=
        congrArg₂ (· - ·) (hx_succ (n + 1)) (hx_succ n)
      rw [hlhs]
      calc ‖T (x (n + 1)) - T (x n)‖
          ≤ r * ‖x (n + 1) - x n‖ :=
            hlip (x (n + 1)) (x n) (hxn1_sum.trans (hgeom_le (n + 1)))
              (hxn.trans (hgeom_le n))
        _ ≤ r * (C * r ^ n) := mul_le_mul_of_nonneg_left hdiff_n hr0
        _ = C * r ^ (n + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_geometric r C hr1 fun n => ?_
    rw [dist_comm, dist_eq_norm]
    exact (hiter n).2
  obtain ⟨z, hz_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_norm : ‖z‖ ≤ C / (1 - r) :=
    le_of_tendsto (continuous_norm.tendsto z |>.comp hz_tend)
      (Filter.Eventually.of_forall fun n => (hiter n).1.trans (hgeom_le n))
  refine ⟨z, hz_norm, ?_⟩
  suffices h0_dist : ‖T z - z‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp h0_dist)
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hz_tend (ε / 2) (half_pos hε)
  have hd0 : ‖x N₀ - z‖ < ε / 2 := by rw [← dist_eq_norm]; exact hN₀ N₀ le_rfl
  have hd1 : ‖x (N₀ + 1) - z‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hN₀ (N₀ + 1) (Nat.le_succ N₀)
  have hTz : ‖T z - x (N₀ + 1)‖ ≤ r * ‖z - x N₀‖ := by
    rw [hx_succ N₀]
    exact hlip z (x N₀) hz_norm ((hiter N₀).1.trans (hgeom_le N₀))
  rw [norm_sub_rev] at hd0
  calc ‖T z - z‖
      ≤ ‖T z - x (N₀ + 1)‖ + ‖x (N₀ + 1) - z‖ := by
        simpa using norm_add_le (T z - x (N₀ + 1)) (x (N₀ + 1) - z)
    _ ≤ r * ‖z - x N₀‖ + ‖x (N₀ + 1) - z‖ := add_le_add hTz le_rfl
    _ ≤ 1 * (ε / 2) + ε / 2 :=
        add_le_add (mul_le_mul (le_of_lt hr1) (le_of_lt hd0) (norm_nonneg _) zero_le_one)
          (le_of_lt hd1)
    _ = ε := by ring

/-- Pointwise reciprocal of a strictly positive `SmoothSphereFn`. -/
noncomputable def SmoothSphereFn.invOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) : SmoothSphereFn where
  chart b p := (a.chart b p)⁻¹
  smooth b := (a.smooth b).inv fun p => ne_of_gt (ha b p)
  transition p hp := by rw [a.transition p hp]

lemma SmoothSphereFn.mul_invOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) :
    a * a.invOfPos ha = 1 := by
  ext b p
  dsimp [SmoothSphereFn.invOfPos]
  exact mul_inv_cancel₀ (ne_of_gt (ha b p))

/-- Pointwise square root of a strictly positive `SmoothSphereFn`. -/
noncomputable def SmoothSphereFn.sqrtOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) : SmoothSphereFn where
  chart b p := Real.sqrt (a.chart b p)
  smooth b := contDiff_iff_contDiffAt.mpr fun p =>
    (a.smooth b).contDiffAt.sqrt (ne_of_gt (ha b p))
  transition p hp := by rw [a.transition p hp]

lemma SmoothSphereFn.sqrtOfPos_mul_self (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) :
    (a.sqrtOfPos ha) * (a.sqrtOfPos ha) = a := by
  ext b p
  dsimp [SmoothSphereFn.sqrtOfPos]
  exact Real.mul_self_sqrt (le_of_lt (ha b p))

lemma SmoothSphereFn.ofDiskSmooth_pos (f : Bool → Pt2 → ℝ)
    (hf_smooth : ∀ b : Bool, ContDiffOn ℝ smoothOrder (f b) (stereoDisk2 4))
    (hf_trans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      f false (stereoTransition2 p) = f true p)
    (hf_pos : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, 0 < f b p)
    (b : Bool) (p : Pt2) :
    0 < (SmoothSphereFn.ofDiskSmooth f hf_smooth hf_trans).chart b p := by
  by_cases hp : normSq2 p < 4
  · rw [SmoothSphereFn.ofDiskSmooth_eq_on_disk4 f hf_smooth hf_trans b hp]
    exact hf_pos b p hp
  · have hge : 4 ≤ normSq2 p := not_lt.mp hp
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have hpsi0 : psiStereo2 p = 0 := psiStereo2_eq_zero_of_ge (by linarith)
    have hτ_mem : stereoTransition2 p ∈ stereoDisk2 4 := by
      change normSq2 (stereoTransition2 p) < 4
      rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    dsimp [SmoothSphereFn.ofDiskSmooth]
    rw [hpsi0, zero_mul, zero_add, sub_zero, one_mul, ite_eq_right_iff.mpr fun h0 => absurd h0 hne]
    exact hf_pos (!b) (stereoTransition2 p) hτ_mem

lemma SmoothSphereFn.halfTurnLinear_mul (f g : SmoothSphereFn) :
    SmoothSphereFn.halfTurnLinear (f * g) =
      SmoothSphereFn.halfTurnLinear f * SmoothSphereFn.halfTurnLinear g := by
  ext b p; rfl

lemma sphereSobolevInner_add_self_le (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (f + g) (f + g) ≤
      2 * sphereSobolevInner s f f + 2 * sphereSobolevInner s g g := by
  have hsub : 0 ≤ sphereSobolevInner s (f - g) (f - g) :=
    sphereSobolevInner_self_nonneg s (f - g)
  have hadd_exp : sphereSobolevInner s (f + g) (f + g) =
      sphereSobolevInner s f f + 2 * sphereSobolevInner s f g + sphereSobolevInner s g g := by
    rw [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_add_right, sphereSobolevInner_comm s g f]
    ring
  have hsub_exp : sphereSobolevInner s (f - g) (f - g) =
      sphereSobolevInner s f f - 2 * sphereSobolevInner s f g + sphereSobolevInner s g g := by
    rw [sphereSobolevInner_sub_left, sphereSobolevInner_sub_right,
        sphereSobolevInner_sub_right, sphereSobolevInner_comm s g f]
    ring
  linarith

lemma exists_sphereSobolevInner_mul_smooth_le (s : ℕ) :
    ∀ a : SmoothSphereFn, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : SmoothSphereFn,
        sphereSobolevInner s (a * u) (a * u) ≤ C * sphereSobolevInner s u u := by
  induction s with
  | zero =>
    intro a
    let B2 : Set Pt2 := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
    have hB2_cpt : IsCompact B2 := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mt, hMt⟩ := hB2_cpt.exists_bound_of_continuousOn
      (((a.smooth true).continuous.pow 2).continuousOn)
    obtain ⟨Mf, hMf⟩ := hB2_cpt.exists_bound_of_continuousOn
      (((a.smooth false).continuous.pow 2).continuousOn)
    let M : ℝ := max 0 (max Mt Mf)
    have hM_nn : 0 ≤ M := le_max_left 0 _
    refine ⟨M, hM_nn, fun u => ?_⟩
    simp only [sphereSobolevInner]
    have hdiff_nn : 0 ≤ sphereIntegral (M • (u * u) - (a * u) * (a * u)) := by
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
      by_cases hp : normSq2 p < 2
      · have hp_box : p ∈ B2 := mem_box2_of_normSq2_le_four (by linarith)
        have ha_le : (a.chart b p) ^ 2 ≤ M := by
          cases b
          · have h1 := hMf p hp_box
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans ((le_max_right Mt Mf).trans (le_max_right 0 _))
          · have h1 := hMt p hp_box
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans ((le_max_left Mt Mf).trans (le_max_right 0 _))
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.mul_chart]
        have hpt : 0 ≤ M * (u.chart b p * u.chart b p) -
            a.chart b p * u.chart b p * (a.chart b p * u.chart b p) := by
          have : a.chart b p * u.chart b p * (a.chart b p * u.chart b p) =
              (a.chart b p) ^ 2 * (u.chart b p) ^ 2 := by ring
          rw [this]
          have : u.chart b p * u.chart b p = (u.chart b p) ^ 2 := by ring
          rw [this]
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha_le (sq_nonneg _))
        exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) hpt)
          (le_of_lt (roundAreaWeight2_pos p))
      · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp
    have hlin : sphereIntegral (M • (u * u) - (a * u) * (a * u)) =
        M * sphereIntegral (u * u) - sphereIntegral ((a * u) * (a * u)) := by
      change sphereIntegralLM _ = _
      rw [map_sub, map_smul, smul_eq_mul]; rfl
    linarith
  | succ s ih =>
    intro a
    obtain ⟨Ca, hCa_nn, hCa⟩ := ih a
    have hLj : ∀ j : Fin 3, ∃ Cj : ℝ, 0 ≤ Cj ∧
        ∀ u : SmoothSphereFn,
          sphereSobolevInner s ((killL j a) * u) ((killL j a) * u) ≤
            Cj * sphereSobolevInner s u u := fun j => ih (killL j a)
    choose Cj hCj_nn hCj using hLj
    let C_tot : ℝ := Ca + 2 * Ca + 2 * ∑ j : Fin 3, Cj j
    have hC_tot_nn : 0 ≤ C_tot := by
      dsimp [C_tot]
      have : 0 ≤ ∑ j : Fin 3, Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
      linarith
    refine ⟨C_tot, hC_tot_nn, fun u => ?_⟩
    simp only [sphereSobolevInner]
    have hsum_u_nn : 0 ≤ ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) :=
      Finset.sum_nonneg fun j _ => sphereSobolevInner_self_nonneg s _
    have hu_nn : 0 ≤ sphereSobolevInner s u u := sphereSobolevInner_self_nonneg s u
    have hsum_le :
        (∑ j : Fin 3, sphereSobolevInner s (killL j (a * u)) (killL j (a * u))) ≤
        (2 * ∑ j : Fin 3, Cj j) * sphereSobolevInner s u u +
        (2 * Ca) * ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) := by
      calc (∑ j : Fin 3, sphereSobolevInner s (killL j (a * u)) (killL j (a * u)))
          ≤ ∑ j : Fin 3, (2 * (Cj j * sphereSobolevInner s u u) +
              2 * (Ca * sphereSobolevInner s (killL j u) (killL j u))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [killL_mul]
            exact (sphereSobolevInner_add_self_le s _ _).trans
              (add_le_add
                (mul_le_mul_of_nonneg_left (hCj j u) (by norm_num))
                (mul_le_mul_of_nonneg_left (hCa (killL j u)) (by norm_num)))
        _ = (2 * ∑ j : Fin 3, Cj j) * sphereSobolevInner s u u +
            (2 * Ca) * ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
    have h0_le := hCa u
    have hCj_sum_nn : 0 ≤ ∑ j : Fin 3, Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
    dsimp [C_tot]
    nlinarith

/-- Continuous linear multiplier `u ↦ a * u` on `SphereH s` for any smooth `a : SmoothSphereFn`. -/
noncomputable def mulSmoothCLM (a : SmoothSphereFn) (s : ℕ) :
    SphereH s →L[ℝ] SphereH s :=
  let C := (exists_sphereSobolevInner_mul_smooth_le s a).choose
  have hC := (exists_sphereSobolevInner_mul_smooth_le s a).choose_spec
  extendSmoothCLM s s (LinearMap.mulLeft ℝ a) (Real.sqrt C) (Real.sqrt_nonneg C) fun u => by
    rw [Real.sq_sqrt hC.1]
    exact hC.2 u

@[simp] lemma mulSmoothCLM_smooth (a : SmoothSphereFn) (s : ℕ) (u : SmoothSphereFn) :
    mulSmoothCLM a s (smoothToSphereH s u) = smoothToSphereH s (a * u) := by
  unfold mulSmoothCLM
  exact extendSmoothCLM_smooth s s (LinearMap.mulLeft ℝ a) _ _ _ u

lemma evalChartH_mulSmoothCLM {s : ℕ} (hs : 2 ≤ s) (a : SmoothSphereFn)
    (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (mulSmoothCLM a s u) b p =
      a.chart b p * evalChartH s hs u b p := by
  by_cases hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · rw [evalChartH_eq_box s hs _ b hp, evalChartH_eq_box s hs u b hp]
    let L₁ : SphereH s →L[ℝ] ℝ := (evalIterPDerivCLM s [] hs b p hp).comp (mulSmoothCLM a s)
    let L₂ : SphereH s →L[ℝ] ℝ := (a.chart b p) • evalIterPDerivCLM s [] hs b p hp
    exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
      fun f => by dsimp [L₁, L₂]; simp [iterPDeriv])) u
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle; exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have htr_box : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    unfold evalChartH
    simp only [hp, ↓reduceDIte]
    let L₁ : SphereH s →L[ℝ] ℝ :=
      (evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_box).comp (mulSmoothCLM a s)
    let L₂ : SphereH s →L[ℝ] ℝ :=
      (a.chart b p) • evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_box
    exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
      fun f => by
        dsimp [L₁, L₂]
        simp only [_root_.smul_apply, mulSmoothCLM_smooth, evalIterPDerivCLM_smooth, iterPDeriv,
          SmoothSphereFn.mul_chart, a.transition_bool b hne, smul_eq_mul])) u

lemma killLH_mulSmoothCLM (j : Fin 3) (a : SmoothSphereFn) (s : ℕ) (u : SphereH (s + 1)) :
    killLH j s (mulSmoothCLM a (s + 1) u) =
      mulSmoothCLM (killL j a) s (sphereIncl (s + 1) s (Nat.le_succ s) u) +
      mulSmoothCLM a s (killLH j s u) := by
  let L₁ : SphereH (s + 1) →L[ℝ] SphereH s := (killLH j s).comp (mulSmoothCLM a (s + 1))
  let L₂ : SphereH (s + 1) →L[ℝ] SphereH s :=
    (mulSmoothCLM (killL j a) s).comp (sphereIncl (s + 1) s (Nat.le_succ s)) +
    (mulSmoothCLM a s).comp (killLH j s)
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by
      dsimp [L₁, L₂]
      simp [killL_mul, smoothToSphereH_add])) u

lemma halfTurnCLM_mulSmoothCLM (a : SmoothSphereFn) (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (mulSmoothCLM a s u) =
      mulSmoothCLM (SmoothSphereFn.halfTurnLinear a) s (halfTurnCLM s u) := by
  let L₁ : SphereH s →L[ℝ] SphereH s := (halfTurnCLM s).comp (mulSmoothCLM a s)
  let L₂ : SphereH s →L[ℝ] SphereH s :=
    (mulSmoothCLM (SmoothSphereFn.halfTurnLinear a) s).comp (halfTurnCLM s)
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by dsimp [L₁, L₂]; simp [SmoothSphereFn.halfTurnLinear_mul])) u

/-! #### Sobolev Banach Algebra `sphereMulCLM` on `SphereH s` (`s ≥ 3`) -/

/-- Uniform global `L^∞(S²)` Sobolev embedding constant `sphereSupConst ≥ 0`
controlling `|evalChartH s hs u b p| ≤ sphereSupConst * ‖u‖` for all `s ≥ 2`. -/
noncomputable def sphereSupConst : ℝ :=
  max (sobolevBox2Const true []) (sobolevBox2Const false [])

lemma sphereSupConst_nonneg : 0 ≤ sphereSupConst :=
  (sobolevBox2Const_nonneg true []).trans (le_max_left _ _)

lemma sobolevBox2Const_nil_le_sphereSupConst (b : Bool) :
    sobolevBox2Const b [] ≤ sphereSupConst := by
  unfold sphereSupConst
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma abs_evalChartH_le_sphereSupConst {s : ℕ} (hs : 2 ≤ s) (u : SphereH s)
    (b : Bool) (p : Pt2) :
    |evalChartH s hs u b p| ≤ sphereSupConst * ‖u‖ := by
  unfold evalChartH
  split_ifs with hp
  · exact (abs_evalIterPDerivCLM_le s [] hs b p hp u).trans
      (mul_le_mul_of_nonneg_right (sobolevBox2Const_nil_le_sphereSupConst b) (norm_nonneg u))
  · exact (abs_evalIterPDerivCLM_le s [] hs (!b) (stereoTransition2 p) _ u).trans
      (mul_le_mul_of_nonneg_right (sobolevBox2Const_nil_le_sphereSupConst (!b)) (norm_nonneg u))

lemma sphereSobolevInner_zero_mul_le (u v : SmoothSphereFn) :
    sphereSobolevInner 0 (u * v) (u * v) ≤
      sphereSupConst ^ 2 * sphereSobolevInner 2 u u * sphereSobolevInner 0 v v := by
  let M : ℝ := sphereSupConst ^ 2 * sphereSobolevInner 2 u u
  change sphereIntegral ((u * v) * (u * v)) ≤ M * sphereIntegral (v * v)
  suffices hnn : 0 ≤ sphereIntegral (M • (v * v) - (u * v) * (u * v)) by
    have hlin : sphereIntegral (M • (v * v) - (u * v) * (u * v)) =
        M * sphereIntegral (v * v) - sphereIntegral ((u * v) * (u * v)) := by
      change sphereIntegralLM _ = _
      rw [map_sub, map_smul, smul_eq_mul]; rfl
    linarith
  unfold sphereIntegral
  refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
  by_cases hp : normSq2 p < 2
  · have hu_abs : |u.chart b p| ≤ sphereSupConst * ‖smoothToSphereH 2 u‖ := by
      rw [← evalChartH_smooth 2 (by omega) u b p]
      exact abs_evalChartH_le_sphereSupConst (by omega) (smoothToSphereH 2 u) b p
    have hu_sq : (u.chart b p) ^ 2 ≤ M := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      rw [sq_abs, mul_pow, norm_sq_smoothToSphereH] at h1
      exact h1
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]
    have hpt : 0 ≤ M * (v.chart b p * v.chart b p) -
        u.chart b p * v.chart b p * (u.chart b p * v.chart b p) := by
      have hrew1 : u.chart b p * v.chart b p * (u.chart b p * v.chart b p) =
          (u.chart b p) ^ 2 * (v.chart b p) ^ 2 := by ring
      have hrew2 : v.chart b p * v.chart b p = (v.chart b p) ^ 2 := by ring
      rw [hrew1, hrew2]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _))
    exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) hpt)
      (le_of_lt (roundAreaWeight2_pos p))
  · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp

lemma sphereSobolevInner_killWordL_add_le (r : ℕ) (α : List (Fin 3)) (f : SmoothSphereFn) :
    sphereSobolevInner r (killWordL α f) (killWordL α f) ≤
      sphereSobolevInner (r + α.length) f f := by
  induction α generalizing r with
  | nil => simp [killWordL]
  | cons j α ih =>
    simp only [killWordL, LinearMap.comp_apply, List.length_cons]
    have h1 := sphereSobolevInner_killL_le_succ r j (killWordL α f)
    have h2 := ih (r + 1)
    have hlen : r + 1 + α.length = r + (α.length + 1) := by omega
    rw [hlen] at h2
    exact h1.trans h2

lemma sphereSobolevInner_killWord_mul_le {s : ℕ} (hs : 3 ≤ s) :
    ∀ (r : ℕ) (β γ : List (Fin 3)) (u v : SmoothSphereFn),
      r + β.length + γ.length ≤ s →
      sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
        ((killWordL β u) * (killWordL γ v)) ≤
        (13 : ℝ) ^ r * sphereSupConst ^ 2 *
          sphereSobolevInner s u u * sphereSobolevInner s v v := by
  intro r
  induction r with
  | zero =>
    intro β γ u v hlen
    simp only [pow_zero, one_mul]
    have hsplit : 2 + β.length ≤ s ∨ 2 + γ.length ≤ s := by omega
    rcases hsplit with hβ | hγ
    · calc sphereSobolevInner 0 ((killWordL β u) * (killWordL γ v))
            ((killWordL β u) * (killWordL γ v))
          ≤ sphereSupConst ^ 2 *
              sphereSobolevInner 2 (killWordL β u) (killWordL β u) *
              sphereSobolevInner 0 (killWordL γ v) (killWordL γ v) :=
            sphereSobolevInner_zero_mul_le _ _
        _ ≤ sphereSupConst ^ 2 *
              sphereSobolevInner (2 + β.length) u u *
              sphereSobolevInner (0 + γ.length) v v := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_add_le 2 β u) (sq_nonneg _))
              (sphereSobolevInner_killWordL_add_le 0 γ v)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ ≤ sphereSupConst ^ 2 * sphereSobolevInner s u u * sphereSobolevInner s v v := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono hβ u) (sq_nonneg _))
              (sphereSobolevInner_mono (by omega) v)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
    · rw [mul_comm (killWordL β u) (killWordL γ v)]
      calc sphereSobolevInner 0 ((killWordL γ v) * (killWordL β u))
            ((killWordL γ v) * (killWordL β u))
          ≤ sphereSupConst ^ 2 *
              sphereSobolevInner 2 (killWordL γ v) (killWordL γ v) *
              sphereSobolevInner 0 (killWordL β u) (killWordL β u) :=
            sphereSobolevInner_zero_mul_le _ _
        _ ≤ sphereSupConst ^ 2 *
              sphereSobolevInner (2 + γ.length) v v *
              sphereSobolevInner (0 + β.length) u u := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_add_le 2 γ v) (sq_nonneg _))
              (sphereSobolevInner_killWordL_add_le 0 β u)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ ≤ sphereSupConst ^ 2 * sphereSobolevInner s v v * sphereSobolevInner s u u := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono hγ v) (sq_nonneg _))
              (sphereSobolevInner_mono (by omega) u)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ = sphereSupConst ^ 2 * sphereSobolevInner s u u * sphereSobolevInner s v v := by ring
  | succ r ih =>
    intro β γ u v hlen
    let K : ℝ := (13 : ℝ) ^ r * sphereSupConst ^ 2 *
      sphereSobolevInner s u u * sphereSobolevInner s v v
    simp only [sphereSobolevInner]
    have h0 : sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
        ((killWordL β u) * (killWordL γ v)) ≤ K :=
      ih β γ u v (by omega)
    have hsum :
        (∑ j : Fin 3, sphereSobolevInner r
          (killL j ((killWordL β u) * (killWordL γ v)))
          (killL j ((killWordL β u) * (killWordL γ v)))) ≤ 12 * K := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          sphereSobolevInner r
            (killL j ((killWordL β u) * (killWordL γ v)))
            (killL j ((killWordL β u) * (killWordL γ v))) ≤ 4 * K := by
        intro j _
        rw [killL_mul]
        have h1 : sphereSobolevInner r
            ((killL j (killWordL β u)) * (killWordL γ v))
            ((killL j (killWordL β u)) * (killWordL γ v)) ≤ K :=
          ih (j :: β) γ u v (by simp; omega)
        have h2 : sphereSobolevInner r
            ((killWordL β u) * (killL j (killWordL γ v)))
            ((killWordL β u) * (killL j (killWordL γ v))) ≤ K :=
          ih β (j :: γ) u v (by simp; omega)
        have hadd := sphereSobolevInner_add_self_le r
          ((killL j (killWordL β u)) * (killWordL γ v))
          ((killWordL β u) * (killL j (killWordL γ v)))
        linarith
      calc (∑ j : Fin 3, sphereSobolevInner r
              (killL j ((killWordL β u) * (killWordL γ v)))
              (killL j ((killWordL β u) * (killWordL γ v))))
          ≤ ∑ _j : Fin 3, (4 * K) := Finset.sum_le_sum hterm
        _ = 12 * K := by simp; ring
    calc sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
            ((killWordL β u) * (killWordL γ v)) +
          ∑ j : Fin 3, sphereSobolevInner r
            (killL j ((killWordL β u) * (killWordL γ v)))
            (killL j ((killWordL β u) * (killWordL γ v)))
        ≤ K + 12 * K := add_le_add h0 hsum
      _ = (13 : ℝ) ^ (r + 1) * sphereSupConst ^ 2 *
            sphereSobolevInner s u u * sphereSobolevInner s v v := by
          dsimp [K]; rw [pow_succ]; ring

/-- Sobolev Banach-algebra constant `sphereAlgConst s ≥ 1` on `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereAlgConst (s : ℕ) : ℝ :=
  max 1 (Real.sqrt ((13 : ℝ) ^ s) * sphereSupConst)

lemma one_le_sphereAlgConst (s : ℕ) : 1 ≤ sphereAlgConst s :=
  le_max_left 1 _

lemma sphereAlgConst_pos (s : ℕ) : 0 < sphereAlgConst s :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereAlgConst s)

lemma norm_smoothToSphereH_mul_le {s : ℕ} (hs : 3 ≤ s) (u v : SmoothSphereFn) :
    ‖smoothToSphereH s (u * v)‖ ≤
      sphereAlgConst s * ‖smoothToSphereH s u‖ * ‖smoothToSphereH s v‖ := by
  have hsq : ‖smoothToSphereH s (u * v)‖ ^ 2 ≤
      (sphereAlgConst s * ‖smoothToSphereH s u‖ * ‖smoothToSphereH s v‖) ^ 2 := by
    rw [norm_sq_smoothToSphereH, mul_pow, mul_pow, norm_sq_smoothToSphereH,
        norm_sq_smoothToSphereH]
    have h0 := sphereSobolevInner_killWord_mul_le hs s [] [] u v (by simp)
    simp only [killWordL, LinearMap.id_apply] at h0
    have halg_sq : (13 : ℝ) ^ s * sphereSupConst ^ 2 ≤ (sphereAlgConst s) ^ 2 := by
      have h1 : Real.sqrt ((13 : ℝ) ^ s) * sphereSupConst ≤ sphereAlgConst s :=
        le_max_right 1 _
      have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) sphereSupConst_nonneg) h1 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right halg_sq (sphereSobolevInner_self_nonneg s u))
      (sphereSobolevInner_self_nonneg s v)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
       Real.sqrt_sq (mul_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg _))
         (norm_nonneg _))] at h

lemma opNorm_mulSmoothCLM_le {s : ℕ} (hs : 3 ≤ s) (u : SmoothSphereFn) :
    ‖mulSmoothCLM u s‖ ≤ sphereAlgConst s * ‖smoothToSphereH s u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg _)) fun v => ?_
  refine le_of_smoothToSphereH_le
    (continuous_norm.comp (mulSmoothCLM u s).continuous)
    (continuous_const.mul continuous_norm) (fun g => ?_) v
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [mulSmoothCLM_smooth]
  exact norm_smoothToSphereH_mul_le hs u g

/-- Continuous bilinear Banach-algebra multiplication on `SphereH s` for all `s ≥ 3`. -/
noncomputable def sphereMulPreLM (s : ℕ) :
    SpherePreH s →ₗ[ℝ] (SphereH s →L[ℝ] SphereH s) where
  toFun u := mulSmoothCLM u.val s
  map_add' u₁ u₂ := by
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp [SpherePreH.add_val, add_mul, smoothToSphereH_add]
  map_smul' c u := by
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp [SpherePreH.smul_val, smul_mul_assoc, smoothToSphereH_smul]

noncomputable def sphereMulCLM (s : ℕ) (hs : 3 ≤ s) :
    SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
  extendBilinCompletion
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    (sphereMulPreLM s) (sphereAlgConst s) fun u => by
      have h1 := opNorm_mulSmoothCLM_le hs u.val
      have hnorm : ‖smoothToSphereH s u.val‖ = ‖u‖ :=
        (preToSphereHLI s).norm_map u
      rwa [hnorm] at h1

lemma sphereMulCLM_smooth_left {s : ℕ} (hs : 3 ≤ s) (f : SmoothSphereFn) :
    sphereMulCLM s hs (smoothToSphereH s f) = mulSmoothCLM f s := by
  unfold sphereMulCLM
  exact extendBilinCompletion_eq
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)
    (sphereMulPreLM s) (sphereAlgConst s) _ ⟨f⟩

@[simp] lemma sphereMulCLM_smooth {s : ℕ} (hs : 3 ≤ s) (f g : SmoothSphereFn) :
    sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g) =
      smoothToSphereH s (f * g) := by
  rw [sphereMulCLM_smooth_left, mulSmoothCLM_smooth]

lemma sphereMulCLM_add_left {s : ℕ} (hs : 3 ≤ s) (u₁ u₂ v : SphereH s) :
    sphereMulCLM s hs (u₁ + u₂) v =
      sphereMulCLM s hs u₁ v + sphereMulCLM s hs u₂ v := by
  rw [map_add, _root_.add_apply]

lemma sphereMulCLM_sub_left {s : ℕ} (hs : 3 ≤ s) (u₁ u₂ v : SphereH s) :
    sphereMulCLM s hs (u₁ - u₂) v =
      sphereMulCLM s hs u₁ v - sphereMulCLM s hs u₂ v := by
  rw [map_sub, _root_.sub_apply]

lemma norm_sphereMulCLM_le {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    ‖sphereMulCLM s hs u v‖ ≤ sphereAlgConst s * ‖u‖ * ‖v‖ := by
  unfold sphereMulCLM
  exact norm_extendBilinCompletion_le
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)
    (fun p => (preToSphereHLI s).norm_map p)
    (sphereMulPreLM s) (sphereAlgConst s) _ u v

lemma sphereMulCLM_comm {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    sphereMulCLM s hs u v = sphereMulCLM s hs v u := by
  have heq : sphereMulCLM s hs = (sphereMulCLM s hs).flip :=
    clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
      fun f g => by
        change sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g) =
          sphereMulCLM s hs (smoothToSphereH s g) (smoothToSphereH s f)
        rw [sphereMulCLM_smooth, sphereMulCLM_smooth, mul_comm]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v

lemma sphereMulCLM_sq_sub_sq {s : ℕ} (hs : 3 ≤ s) (x y : SphereH s) :
    sphereMulCLM s hs x x - sphereMulCLM s hs y y =
      sphereMulCLM s hs (x + y) (x - y) := by
  rw [map_sub, sphereMulCLM_add_left, sphereMulCLM_add_left, sphereMulCLM_comm hs y x]
  abel

lemma sphereMulCLM_assoc {s : ℕ} (hs : 3 ≤ s) (u v w : SphereH s) :
    sphereMulCLM s hs (sphereMulCLM s hs u v) w =
      sphereMulCLM s hs u (sphereMulCLM s hs v w) := by
  have h1 : ∀ (f : SmoothSphereFn),
      ((sphereMulCLM s hs).flip w).comp (sphereMulCLM s hs (smoothToSphereH s f)) =
      (sphereMulCLM s hs (smoothToSphereH s f)).comp ((sphereMulCLM s hs).flip w) := by
    intro f
    have hfg : ∀ g : SmoothSphereFn,
        ((sphereMulCLM s hs).flip w) (sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g)) =
        sphereMulCLM s hs (smoothToSphereH s f) (((sphereMulCLM s hs).flip w) (smoothToSphereH s g)) := by
      intro g
      let L₁ : SphereH s →L[ℝ] SphereH s :=
        sphereMulCLM s hs (smoothToSphereH s (f * g))
      let L₂ : SphereH s →L[ℝ] SphereH s :=
        (sphereMulCLM s hs (smoothToSphereH s f)).comp (sphereMulCLM s hs (smoothToSphereH s g))
      have heq_w := congrFun (congrArg DFunLike.coe
        (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂) fun h => by
          dsimp [L₁, L₂]; simp [mul_assoc])) w
      simpa [L₁, L₂] using heq_w
    exact clm_eq_of_smoothToSphereH_eq hfg
  let B₁ : SphereH s →L[ℝ] SphereH s :=
    ((sphereMulCLM s hs).flip w).comp ((sphereMulCLM s hs).flip v)
  let B₂ : SphereH s →L[ℝ] SphereH s :=
    (sphereMulCLM s hs).flip (sphereMulCLM s hs v w)
  exact congrFun (congrArg DFunLike.coe
    (clm_eq_of_smoothToSphereH_eq (L₁ := B₁) (L₂ := B₂) fun f => by
      dsimp [B₁, B₂]
      exact congrFun (congrArg DFunLike.coe (h1 f)) v)) u

/-- Multiplicative identity `1 ∈ SphereH s`. -/
noncomputable def sphereOneH (s : ℕ) : SphereH s :=
  smoothToSphereH s 1

@[simp] lemma sphereMulCLM_one_left {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    sphereMulCLM s hs (sphereOneH s) u = u := by
  unfold sphereOneH
  rw [sphereMulCLM_smooth_left]
  exact congrFun (congrArg DFunLike.coe
    (clm_eq_of_smoothToSphereH_eq (L₁ := mulSmoothCLM 1 s)
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun g => by simp)) u

@[simp] lemma sphereMulCLM_one_right {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    sphereMulCLM s hs u (sphereOneH s) = u := by
  rw [sphereMulCLM_comm, sphereMulCLM_one_left]

lemma evalChartH_sphereOneH {s : ℕ} (hs : 2 ≤ s) (b : Bool) (p : Pt2) :
    evalChartH s hs (sphereOneH s) b p = 1 := by
  unfold sphereOneH
  rw [evalChartH_smooth]
  rfl

lemma evalChartH_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s)
    (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereMulCLM s hs u v) b p =
      evalChartH s (by omega) u b p * evalChartH s (by omega) v b p := by
  have hs_nil : ([] : List Bool).length + 2 ≤ s := by simp; omega
  have hbox_ev : ∀ (c : Bool) (q : Pt2) (hq : q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2),
      evalIterPDerivCLM s [] hs_nil c q hq (sphereMulCLM s hs u v) =
        evalIterPDerivCLM s [] hs_nil c q hq u *
          evalIterPDerivCLM s [] hs_nil c q hq v := by
    intro c q hq
    let ev := evalIterPDerivCLM s [] hs_nil c q hq
    let B₁ : SphereH s →L[ℝ] SphereH s →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) ℝ) ev).comp (sphereMulCLM s hs)
    let B₂ : SphereH s →L[ℝ] SphereH s →L[ℝ] ℝ :=
      ev.smulRight ev
    have heq := clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
      (B₁ := B₁) (B₂ := B₂) fun f g => by
        dsimp [B₁, B₂, ev]
        simp [iterPDeriv]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v
  unfold evalChartH
  split_ifs with hp
  · exact hbox_ev b p hp
  · exact hbox_ev (!b) (stereoTransition2 p) _

lemma halfTurnCLM_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    halfTurnCLM s (sphereMulCLM s hs u v) =
      sphereMulCLM s hs (halfTurnCLM s u) (halfTurnCLM s v) := by
  let B₁ : SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
    ((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) (SphereH s))
      (halfTurnCLM s)).comp (sphereMulCLM s hs)
  let B₂ : SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
    (((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) (SphereH s)).flip
      (halfTurnCLM s)).comp (sphereMulCLM s hs)).comp (halfTurnCLM s)
  have heq := clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
    (B₁ := B₁) (B₂ := B₂) fun f g => by
      dsimp [B₁, B₂]
      simp [SmoothSphereFn.halfTurnLinear_mul]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v

lemma killLH_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (j : Fin 3) (u v : SphereH (s + 1)) :
    killLH j s (sphereMulCLM (s + 1) (by omega) u v) =
      sphereMulCLM s hs (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) v) +
      sphereMulCLM s hs (sphereIncl (s + 1) s (Nat.le_succ s) u) (killLH j s v) := by
  let B₁ : SphereH (s + 1) →L[ℝ] SphereH (s + 1) →L[ℝ] SphereH s :=
    ((ContinuousLinearMap.compL ℝ (SphereH (s + 1)) (SphereH (s + 1)) (SphereH s))
      (killLH j s)).comp (sphereMulCLM (s + 1) (by omega))
  let B₂ : SphereH (s + 1) →L[ℝ] SphereH (s + 1) →L[ℝ] SphereH s :=
    (((ContinuousLinearMap.compL ℝ (SphereH (s + 1)) (SphereH s) (SphereH s)).flip
      (sphereIncl (s + 1) s (Nat.le_succ s))).comp (sphereMulCLM s hs)).comp (killLH j s) +
    (((ContinuousLinearMap.compL ℝ (SphereH (s + 1)) (SphereH s) (SphereH s)).flip
      (killLH j s)).comp (sphereMulCLM s hs)).comp (sphereIncl (s + 1) s (Nat.le_succ s))
  have heq := clm_bilin_eq_of_dense
    (denseRange_smoothToSphereH (s + 1)) (denseRange_smoothToSphereH (s + 1))
    (B₁ := B₁) (B₂ := B₂) fun f g => by
      dsimp [B₁, B₂]
      simp [killL_mul, smoothToSphereH_add]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v

/-- Algebra power `u^n` in `SphereH s` (`s ≥ 3`). -/
noncomputable def spherePow (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : ℕ → SphereH s
  | 0 => sphereOneH s
  | n + 1 => sphereMulCLM s hs u (spherePow s hs u n)

lemma norm_spherePow_succ_le {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) (n : ℕ) :
    ‖spherePow s hs u (n + 1)‖ ≤ (sphereAlgConst s) ^ n * ‖u‖ ^ (n + 1) := by
  induction n with
  | zero =>
    simp [spherePow]
  | succ n ih =>
    simp only [spherePow]
    calc ‖sphereMulCLM s hs u (sphereMulCLM s hs u (spherePow s hs u n))‖
        ≤ sphereAlgConst s * ‖u‖ * ‖spherePow s hs u (n + 1)‖ :=
          norm_sphereMulCLM_le hs u (spherePow s hs u (n + 1))
      _ ≤ sphereAlgConst s * ‖u‖ * ((sphereAlgConst s) ^ n * ‖u‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left ih
            (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg u))
      _ = (sphereAlgConst s) ^ (n + 1) * ‖u‖ ^ (n + 2) := by
          rw [pow_succ, pow_succ]; ring

lemma evalChartH_spherePow {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) (n : ℕ)
    (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (spherePow s hs u n) b p =
      (evalChartH s (by omega) u b p) ^ n := by
  induction n with
  | zero => simp [spherePow, evalChartH_sphereOneH]
  | succ n ih =>
    simp only [spherePow, evalChartH_sphereMulCLM, ih, pow_succ']

lemma spherePow_sub_eq {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    ∀ n : ℕ,
      spherePow s hs u n - spherePow s hs v n =
        sphereMulCLM s hs (u - v)
          (∑ k ∈ Finset.range n,
            sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n - 1 - k))) := by
  intro n
  induction n with
  | zero =>
    simp [spherePow]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_one, Nat.sub_zero, map_add]
    have hsplit :
        spherePow s hs u (n + 1) - spherePow s hs v (n + 1) =
          sphereMulCLM s hs u (spherePow s hs u n - spherePow s hs v n) +
          sphereMulCLM s hs (u - v) (spherePow s hs v n) := by
      simp only [spherePow]
      rw [map_sub, sphereMulCLM_sub_left]
      abel
    rw [hsplit, ih]
    congr 1
    · rw [← sphereMulCLM_assoc hs u (u - v),
          sphereMulCLM_comm hs u (u - v),
          sphereMulCLM_assoc hs (u - v) u]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) = n - 1 - k := by omega
      rw [hsub, ← sphereMulCLM_assoc hs u (spherePow s hs u k)]
      rfl
    · simp [spherePow]

lemma norm_spherePow_add_two_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s} {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (n : ℕ) :
    ‖spherePow s hs u (n + 2) - spherePow s hs v (n + 2)‖ ≤
      ((n : ℝ) + 2) * (sphereAlgConst s) ^ (n + 1) * R ^ n *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB1 : 1 ≤ B := one_le_sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  rw [spherePow_sub_eq hs u v (n + 2)]
  calc ‖sphereMulCLM s hs (u - v)
          (∑ k ∈ Finset.range (n + 2),
            sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n + 1 - k)))‖
      ≤ B * ‖u - v‖ *
          ‖∑ k ∈ Finset.range (n + 2),
            sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n + 1 - k))‖ :=
        norm_sphereMulCLM_le hs _ _
    _ ≤ B * ‖u - v‖ *
          ∑ k ∈ Finset.range (n + 2),
            ‖sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n + 1 - k))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _)
          (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
    _ ≤ B * ‖u - v‖ *
          ∑ _k ∈ Finset.range (n + 2), (B ^ n * R ^ n * (‖u‖ + ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
          (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
        have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [spherePow, sphereMulCLM_one_left, Nat.sub_zero]
          calc ‖spherePow s hs v (n + 1)‖
              ≤ B ^ n * ‖v‖ ^ (n + 1) := norm_spherePow_succ_le hs v n
            _ = B ^ n * ‖v‖ ^ n * ‖v‖ := by rw [pow_succ]; ring
            _ ≤ B ^ n * R ^ n * (‖u‖ + ‖v‖) := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv n)
                    (pow_nonneg (le_of_lt hB_pos) n))
                  (by linarith [norm_nonneg u]) (norm_nonneg v)
                  (mul_nonneg (pow_nonneg (le_of_lt hB_pos) n) (pow_nonneg hR n))
        · by_cases htop : k = n + 1
          · subst htop
            simp only [Nat.sub_self, spherePow, sphereMulCLM_one_right]
            calc ‖sphereMulCLM s hs u (spherePow s hs u n)‖
                ≤ B ^ n * ‖u‖ ^ (n + 1) := norm_spherePow_succ_le hs u n
              _ = B ^ n * ‖u‖ ^ n * ‖u‖ := by rw [pow_succ]; ring
              _ ≤ B ^ n * R ^ n * (‖u‖ + ‖v‖) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu n)
                      (pow_nonneg (le_of_lt hB_pos) n))
                    (by linarith [norm_nonneg v]) (norm_nonneg u)
                    (mul_nonneg (pow_nonneg (le_of_lt hB_pos) n) (pow_nonneg hR n))
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk_pos)
            have hm_pos : 0 < n + 1 - (k' + 1) := by omega
            obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm_pos)
            have hsum_idx : k' + (m' + 1) = n := by omega
            rw [hm']
            calc ‖sphereMulCLM s hs (spherePow s hs u (k' + 1)) (spherePow s hs v (m' + 1))‖
                ≤ B * ‖spherePow s hs u (k' + 1)‖ * ‖spherePow s hs v (m' + 1)‖ :=
                  norm_sphereMulCLM_le hs _ _
              _ ≤ B * (B ^ k' * ‖u‖ ^ (k' + 1)) * (B ^ m' * ‖v‖ ^ (m' + 1)) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left (norm_spherePow_succ_le hs u k') (le_of_lt hB_pos))
                    (norm_spherePow_succ_le hs v m')
                    (norm_nonneg _)
                    (mul_nonneg (le_of_lt hB_pos)
                      (mul_nonneg (pow_nonneg (le_of_lt hB_pos) k') (pow_nonneg (norm_nonneg u) _)))
              _ = B ^ (k' + (m' + 1)) * (‖u‖ ^ k' * ‖v‖ ^ (m' + 1)) * ‖u‖ := by
                  rw [pow_add, pow_add, pow_one, pow_succ]; ring
              _ ≤ B ^ n * R ^ n * (‖u‖ + ‖v‖) := by
                  rw [hsum_idx]
                  have hR_prod : ‖u‖ ^ k' * ‖v‖ ^ (m' + 1) ≤ R ^ n := by
                    calc ‖u‖ ^ k' * ‖v‖ ^ (m' + 1)
                        ≤ R ^ k' * R ^ (m' + 1) :=
                          mul_le_mul
                            (pow_le_pow_left₀ (norm_nonneg u) hu k')
                            (pow_le_pow_left₀ (norm_nonneg v) hv (m' + 1))
                            (pow_nonneg (norm_nonneg v) _)
                            (pow_nonneg hR k')
                      _ = R ^ n := by rw [← pow_add, hsum_idx]
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left hR_prod (pow_nonneg (le_of_lt hB_pos) n))
                    (by linarith [norm_nonneg v]) (norm_nonneg u)
                    (mul_nonneg (pow_nonneg (le_of_lt hB_pos) n) (pow_nonneg hR n))
    _ = ((n : ℝ) + 2) * B ^ (n + 1) * R ^ n * (‖u‖ + ‖v‖) * ‖u - v‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
            pow_succ]
        ring

/-! #### 1. Exponential `sphereExp` and Quadratic Taylor Remainder `sphereExpRem` -/

/-- Global exponential `exp_H(u) = ∑_{n=0}^∞ (n!)⁻¹ • u^n` in `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereExp (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • spherePow s hs u n

/-- Quadratic Taylor remainder `exp_H(u) - 1 - u = ∑_{n=0}^∞ ((n+2)!)⁻¹ • u^{n+2}` in `SphereH s`. -/
noncomputable def sphereExpRem (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • spherePow s hs u (n + 2)

lemma sphereExp_term_norm_le {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    ∃ g : ℕ → ℝ, Summable g ∧
      ∀ n : ℕ, ‖((n.factorial : ℝ)⁻¹) • spherePow s hs u n‖ ≤ g n := by
  let B := sphereAlgConst s
  refine ⟨fun n => ‖sphereOneH s‖ / (n.factorial : ℝ) + (B * ‖u‖) ^ n / (n.factorial : ℝ), ?_, ?_⟩
  · have h1 : Summable (fun n : ℕ => ‖sphereOneH s‖ * ((1 : ℝ) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial 1).mul_left ‖sphereOneH s‖
    simp only [one_pow, mul_div_assoc', mul_one] at h1
    exact h1.add (Real.summable_pow_div_factorial (B * ‖u‖))
  · intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    cases n with
    | zero =>
      simp [spherePow]
    | succ m =>
      have h1 := norm_spherePow_succ_le hs u m
      have hB1 : 1 ≤ B := one_le_sphereAlgConst s
      have hpow : B ^ m * ‖u‖ ^ (m + 1) ≤ (B * ‖u‖) ^ (m + 1) := by
        rw [mul_pow, pow_succ B]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (pow_nonneg (le_of_lt (sphereAlgConst_pos s)) m) hB1)
          (pow_nonneg (norm_nonneg u) _)
      have hnn : 0 ≤ ‖sphereOneH s‖ / ((m + 1).factorial : ℝ) := by positivity
      calc ((m + 1).factorial : ℝ)⁻¹ * ‖spherePow s hs u (m + 1)‖
          ≤ ((m + 1).factorial : ℝ)⁻¹ * (B * ‖u‖) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (h1.trans hpow) (by positivity)
        _ = (B * ‖u‖) ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [div_eq_inv_mul]
        _ ≤ ‖sphereOneH s‖ / ((m + 1).factorial : ℝ) +
              (B * ‖u‖) ^ (m + 1) / ((m + 1).factorial : ℝ) := by linarith

theorem evalChartH_sphereExp {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereExp s hs u) b p =
      Real.exp (evalChartH s (by omega) u b p) := by
  have hs_nil : ([] : List Bool).length + 2 ≤ s := by simp; omega
  obtain ⟨g, hg_sum, hg_bd⟩ := sphereExp_term_norm_le hs u
  have hbox_case : ∀ (c : Bool) (q : Pt2) (hq : q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2),
      evalIterPDerivCLM s [] hs_nil c q hq (sphereExp s hs u) =
        Real.exp (evalIterPDerivCLM s [] hs_nil c q hq u) := by
    intro c q hq
    unfold sphereExp
    rw [banach_map_tsum hg_sum hg_bd (evalIterPDerivCLM s [] hs_nil c q hq),
        Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1; ext n
    rw [map_smul, smul_eq_mul, ← evalChartH_eq_box s _ _ c hq,
        evalChartH_spherePow hs u n c q, evalChartH_eq_box s _ u c hq, div_eq_inv_mul]
  unfold evalChartH
  split_ifs with hp
  · exact hbox_case b p hp
  · exact hbox_case (!b) (stereoTransition2 p) _

theorem sphereExp_eq_one_add_add_rem {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    sphereExp s hs u = sphereOneH s + u + sphereExpRem s hs u := by
  obtain ⟨g, hg_sum, hg_bd⟩ := sphereExp_term_norm_le hs u
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • spherePow s hs u n) :=
    Summable.of_norm_bounded hg_sum hg_bd
  unfold sphereExp sphereExpRem
  rw [hsum.tsum_eq_zero_add, (summable_nat_add_iff 1).mpr hsum |>.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, spherePow,
    zero_add, Nat.factorial_one, sphereMulCLM_one_right]
  abel

theorem norm_sphereExpRem_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s} {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖sphereExpRem s hs u - sphereExpRem s hs v‖ ≤
      sphereAlgConst s * Real.exp (sphereAlgConst s * R) *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  obtain ⟨gu, hgu_sum, hgu_bd⟩ := sphereExp_term_norm_le hs u
  obtain ⟨gv, hgv_sum, hgv_bd⟩ := sphereExp_term_norm_le hs v
  have hgu2 : Summable (fun n : ℕ => gu (n + 2)) := (summable_nat_add_iff 2).mpr hgu_sum
  have hgv2 : Summable (fun n : ℕ => gv (n + 2)) := (summable_nat_add_iff 2).mpr hgv_sum
  unfold sphereExpRem
  rw [banach_tsum_sub hgu2 (fun n => hgu_bd (n + 2)) hgv2 (fun n => hgv_bd (n + 2))]
  let maj : ℕ → ℝ := fun n =>
    (B * (‖u‖ + ‖v‖) * ‖u - v‖) * ((B * R) ^ n / (n.factorial : ℝ))
  have hmaj_sum : Summable maj :=
    (Real.summable_pow_div_factorial (B * R)).mul_left (B * (‖u‖ + ‖v‖) * ‖u - v‖)
  have hterm : ∀ n : ℕ,
      ‖(((n + 2).factorial : ℝ)⁻¹) • spherePow s hs u (n + 2) -
       (((n + 2).factorial : ℝ)⁻¹) • spherePow s hs v (n + 2)‖ ≤ maj n := by
    intro n
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow := norm_spherePow_add_two_sub_le hs hR hu hv n
    have hfac : (((n + 2).factorial : ℝ)⁻¹) * ((n : ℝ) + 2) ≤ (n.factorial : ℝ)⁻¹ := by
      have h1 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
        push_cast; ring
      have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev]
      calc (n.factorial : ℝ)⁻¹ * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 2)⁻¹) * ((n : ℝ) + 2)
          = (n.factorial : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
            field_simp [ne_of_gt hn2_pos]
        _ ≤ (n.factorial : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hn1_ge1) (by positivity)
        _ = (n.factorial : ℝ)⁻¹ := mul_one _
    calc (((n + 2).factorial : ℝ)⁻¹) * ‖spherePow s hs u (n + 2) - spherePow s hs v (n + 2)‖
        ≤ (((n + 2).factorial : ℝ)⁻¹) *
            (((n : ℝ) + 2) * B ^ (n + 1) * R ^ n * (‖u‖ + ‖v‖) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((((n + 2).factorial : ℝ)⁻¹) * ((n : ℝ) + 2)) *
            (B * (B * R) ^ n * (‖u‖ + ‖v‖) * ‖u - v‖) := by
          rw [pow_succ', mul_pow]; ring
      _ ≤ (n.factorial : ℝ)⁻¹ * (B * (B * R) ^ n * (‖u‖ + ‖v‖) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_right hfac
            (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s))
              (pow_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) hR) n))
              (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg _))
      _ = maj n := by dsimp [maj]; rw [div_eq_inv_mul]; ring
  calc ‖∑' n : ℕ, ((((n + 2).factorial : ℝ)⁻¹) • spherePow s hs u (n + 2) -
          (((n + 2).factorial : ℝ)⁻¹) • spherePow s hs v (n + 2))‖
      ≤ ∑' n : ℕ, maj n := banach_norm_tsum_le hmaj_sum hterm
    _ = (B * (‖u‖ + ‖v‖) * ‖u - v‖) * Real.exp (B * R) := by
        dsimp [maj]
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = B * Real.exp (B * R) * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-! #### 2. Reciprocal `sphereInvOneAdd` and Quadratic Taylor Remainder `sphereInvOneAddRem` -/

/-- Radius constant `sphereSmallDenom s ≥ 1` simultaneously controlling the `SphereH s`
Banach-algebra norm and the global `L^∞(S²)` norm. -/
noncomputable def sphereSmallDenom (s : ℕ) : ℝ :=
  max (sphereAlgConst s) sphereSupConst

lemma sphereAlgConst_le_sphereSmallDenom (s : ℕ) :
    sphereAlgConst s ≤ sphereSmallDenom s := le_max_left _ _

lemma sphereSupConst_le_sphereSmallDenom (s : ℕ) :
    sphereSupConst ≤ sphereSmallDenom s := le_max_right _ _

lemma one_le_sphereSmallDenom (s : ℕ) : 1 ≤ sphereSmallDenom s :=
  (one_le_sphereAlgConst s).trans (sphereAlgConst_le_sphereSmallDenom s)

lemma sphereSmallDenom_pos (s : ℕ) : 0 < sphereSmallDenom s :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereSmallDenom s)

/-- Neumann reciprocal `(1_H + u)⁻¹ = ∑_{n=0}^∞ (-1)^n • u^n` in `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereInvOneAdd (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n) • spherePow s hs u n

/-- Quadratic Taylor remainder `(1_H + u)⁻¹ - 1_H + u = u *ₕ u *ₕ (1_H + u)⁻¹` in `SphereH s`. -/
noncomputable def sphereInvOneAddRem (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  sphereMulCLM s hs (sphereMulCLM s hs u u) (sphereInvOneAdd s hs u)

lemma sphereInvOneAdd_term_norm_le {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ∃ g : ℕ → ℝ, Summable g ∧ (∑' n : ℕ, g n = ‖sphereOneH s‖ + 1) ∧
      ∀ n : ℕ, ‖((-1 : ℝ) ^ n) • spherePow s hs u n‖ ≤ g n := by
  let g : ℕ → ℝ := fun n => if n = 0 then ‖sphereOneH s‖ else (1 / 2 : ℝ) ^ n
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp only [g, hne, ↓reduceIte, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n), le_rfl]
  refine ⟨g, hg_sum, ?_, ?_⟩
  · rw [hg_sum.tsum_eq_zero_add]
    have hshift : (∑' n : ℕ, g (n + 1)) = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      congr 1; ext n
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']
    rw [hshift, tsum_mul_left, tsum_geometric_two]
    simp [g]
  · intro n
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    cases n with
    | zero => simp [g, spherePow]
    | succ m =>
      simp only [g, Nat.succ_ne_zero, ↓reduceIte]
      have hBu : sphereAlgConst s * ‖u‖ ≤ 1 / 2 := by
        have hD := sphereSmallDenom_pos s
        calc sphereAlgConst s * ‖u‖
            ≤ sphereSmallDenom s * (1 / (2 * sphereSmallDenom s)) :=
              mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) hu (norm_nonneg u) (le_of_lt hD)
          _ = 1 / 2 := by field_simp [ne_of_gt hD]
      have h1 := norm_spherePow_succ_le hs u m
      have hB1 : 1 ≤ sphereAlgConst s := one_le_sphereAlgConst s
      calc ‖spherePow s hs u (m + 1)‖
          ≤ (sphereAlgConst s) ^ m * ‖u‖ ^ (m + 1) := h1
        _ ≤ (sphereAlgConst s * ‖u‖) ^ (m + 1) := by
            rw [mul_pow, pow_succ (sphereAlgConst s)]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (pow_nonneg (le_of_lt (sphereAlgConst_pos s)) m) hB1)
              (pow_nonneg (norm_nonneg u) _)
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg u)) hBu _

lemma norm_sphereInvOneAdd_le {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ‖sphereInvOneAdd s hs u‖ ≤ ‖sphereOneH s‖ + 1 := by
  obtain ⟨g, hg_sum, hg_tsum, hg_bd⟩ := sphereInvOneAdd_term_norm_le hs hu
  unfold sphereInvOneAdd
  exact (banach_norm_tsum_le hg_sum hg_bd).trans (le_of_eq hg_tsum)

theorem mul_sphereInvOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    sphereMulCLM s hs (sphereOneH s + u) (sphereInvOneAdd s hs u) = sphereOneH s := by
  obtain ⟨g, hg_sum, _, hg_bd⟩ := sphereInvOneAdd_term_norm_le hs hu
  have hsum : Summable (fun n : ℕ => ((-1 : ℝ) ^ n) • spherePow s hs u n) :=
    Summable.of_norm_bounded hg_sum hg_bd
  unfold sphereInvOneAdd
  rw [sphereMulCLM_add_left, sphereMulCLM_one_left]
  rw [banach_map_tsum hg_sum hg_bd (sphereMulCLM s hs u)]
  conv_lhs => arg 1; rw [hsum.tsum_eq_zero_add]
  have hcancel :
      (∑' n : ℕ, ((-1 : ℝ) ^ (n + 1)) • spherePow s hs u (n + 1)) +
      (∑' n : ℕ, sphereMulCLM s hs u (((-1 : ℝ) ^ n) • spherePow s hs u n)) = 0 := by
    have heq : (fun n : ℕ => sphereMulCLM s hs u (((-1 : ℝ) ^ n) • spherePow s hs u n)) =
        fun n : ℕ => -(((-1 : ℝ) ^ (n + 1)) • spherePow s hs u (n + 1)) := by
      ext n
      rw [map_smul, pow_succ', neg_one_mul, neg_smul, neg_neg]
      rfl
    rw [heq, tsum_neg, add_neg_cancel]
  rw [add_assoc, hcancel, add_zero]
  simp [spherePow]

lemma evalChartH_add {s : ℕ} (hs : 2 ≤ s) (w₁ w₂ : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (w₁ + w₂) b p = evalChartH s hs w₁ b p + evalChartH s hs w₂ b p := by
  unfold evalChartH
  split_ifs with hp <;> exact map_add _ w₁ w₂

lemma evalChartH_one_add {s : ℕ} (hs : 2 ≤ s) (w : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (sphereOneH s + w) b p = 1 + evalChartH s hs w b p := by
  rw [evalChartH_add, evalChartH_sphereOneH]

theorem evalChartH_sphereInvOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereInvOneAdd s hs u) b p =
      (1 + evalChartH s (by omega) u b p)⁻¹ := by
  have hmul := congrArg (fun w => evalChartH s (by omega) w b p) (mul_sphereInvOneAdd hs hu)
  rw [evalChartH_sphereMulCLM, evalChartH_one_add (by omega) u b p, evalChartH_sphereOneH] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

theorem sphereInvOneAdd_eq_one_sub_add_rem {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    sphereInvOneAdd s hs u = sphereOneH s - u + sphereInvOneAddRem s hs u := by
  have h1 := mul_sphereInvOneAdd hs hu
  rw [sphereMulCLM_add_left, sphereMulCLM_one_left] at h1
  have hu_inv : sphereMulCLM s hs u (sphereInvOneAdd s hs u) =
      sphereOneH s - sphereInvOneAdd s hs u := eq_sub_of_add_eq' h1
  unfold sphereInvOneAddRem
  rw [sphereMulCLM_assoc, hu_inv, map_sub, sphereMulCLM_one_right, hu_inv]
  abel

lemma sphereInvOneAdd_sub_eq {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s))
    (hv : ‖v‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    sphereInvOneAdd s hs u - sphereInvOneAdd s hs v =
      -(sphereMulCLM s hs (u - v)
          (sphereMulCLM s hs (sphereInvOneAdd s hs u) (sphereInvOneAdd s hs v))) := by
  let iu := sphereInvOneAdd s hs u
  let iv := sphereInvOneAdd s hs v
  have hu_inv : sphereMulCLM s hs u iu = sphereOneH s - iu := by
    have h1 := mul_sphereInvOneAdd hs hu
    rw [sphereMulCLM_add_left, sphereMulCLM_one_left] at h1
    exact eq_sub_of_add_eq' h1
  have hv_inv : sphereMulCLM s hs v iv = sphereOneH s - iv := by
    have h1 := mul_sphereInvOneAdd hs hv
    rw [sphereMulCLM_add_left, sphereMulCLM_one_left] at h1
    exact eq_sub_of_add_eq' h1
  have h_uiv : sphereMulCLM s hs u (sphereMulCLM s hs iu iv) =
      iv - sphereMulCLM s hs iu iv := by
    rw [← sphereMulCLM_assoc, hu_inv, sphereMulCLM_sub_left, sphereMulCLM_one_left]
  have h_viu : sphereMulCLM s hs v (sphereMulCLM s hs iu iv) =
      iu - sphereMulCLM s hs iu iv := by
    rw [sphereMulCLM_comm hs iu iv, ← sphereMulCLM_assoc, hv_inv,
        sphereMulCLM_sub_left, sphereMulCLM_one_left, sphereMulCLM_comm hs iv iu]
  rw [sphereMulCLM_sub_left, h_uiv, h_viu]
  abel

theorem norm_sphereInvOneAdd_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s))
    (hv : ‖v‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ‖sphereInvOneAdd s hs u - sphereInvOneAdd s hs v‖ ≤
      (sphereAlgConst s) ^ 2 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  let iu := sphereInvOneAdd s hs u
  let iv := sphereInvOneAdd s hs v
  have hiu : ‖iu‖ ≤ ‖sphereOneH s‖ + 1 := norm_sphereInvOneAdd_le hs hu
  have hiv : ‖iv‖ ≤ ‖sphereOneH s‖ + 1 := norm_sphereInvOneAdd_le hs hv
  rw [sphereInvOneAdd_sub_eq hs hu hv, norm_neg]
  calc ‖sphereMulCLM s hs (u - v) (sphereMulCLM s hs iu iv)‖
      ≤ B * ‖u - v‖ * ‖sphereMulCLM s hs iu iv‖ := norm_sphereMulCLM_le hs _ _
    _ ≤ B * ‖u - v‖ * (B * ‖iu‖ * ‖iv‖) :=
        mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs iu iv)
          (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
    _ ≤ B * ‖u - v‖ * (B * (‖sphereOneH s‖ + 1) * (‖sphereOneH s‖ + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hiu (le_of_lt hB_pos))
          hiv (norm_nonneg iv) (by positivity)
    _ = B ^ 2 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖ := by ring

theorem norm_sphereInvOneAddRem_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s))
    (hv : ‖v‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ‖sphereInvOneAddRem s hs u - sphereInvOneAddRem s hs v‖ ≤
      2 * (sphereAlgConst s) ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB1 : 1 ≤ B := one_le_sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  let iu := sphereInvOneAdd s hs u
  let iv := sphereInvOneAdd s hs v
  have hiu : ‖iu‖ ≤ ‖sphereOneH s‖ + 1 := norm_sphereInvOneAdd_le hs hu
  have hsplit :
      sphereInvOneAddRem s hs u - sphereInvOneAddRem s hs v =
        sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu +
        sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv) := by
    unfold sphereInvOneAddRem
    have h1 : sphereMulCLM s hs (sphereMulCLM s hs u u) iu -
        sphereMulCLM s hs (sphereMulCLM s hs v v) iv =
        sphereMulCLM s hs (sphereMulCLM s hs u u - sphereMulCLM s hs v v) iu +
        sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv) := by
      rw [sphereMulCLM_sub_left, map_sub]
      abel
    rw [h1, sphereMulCLM_sq_sub_sq]
  rw [hsplit]
  have hBv : B * ‖v‖ ≤ 1 / 2 := by
    have hD := sphereSmallDenom_pos s
    calc B * ‖v‖
        ≤ sphereSmallDenom s * (1 / (2 * sphereSmallDenom s)) :=
          mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) hv (norm_nonneg v) (le_of_lt hD)
      _ = 1 / 2 := by field_simp [ne_of_gt hD]
  have hterm1 :
      ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu‖ ≤
        B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    calc ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu‖
        ≤ B * ‖sphereMulCLM s hs (u + v) (u - v)‖ * ‖iu‖ := norm_sphereMulCLM_le hs _ _
      _ ≤ B * (B * ‖u + v‖ * ‖u - v‖) * (‖sphereOneH s‖ + 1) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs _ _) (le_of_lt hB_pos))
            hiu (norm_nonneg iu) (by positivity)
      _ ≤ B * (B * (‖u‖ + ‖v‖) * ‖u - v‖) * (‖sphereOneH s‖ + 1) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_add_le u v) (le_of_lt hB_pos))
                (norm_nonneg _))
              (le_of_lt hB_pos))
            (by positivity)
      _ = B ^ 2 * (‖sphereOneH s‖ + 1) * ((‖u‖ + ‖v‖) * ‖u - v‖) := by ring
      _ ≤ (B ^ 2 * B) * ((‖sphereOneH s‖ + 1) * (‖sphereOneH s‖ + 1)) *
            ((‖u‖ + ‖v‖) * ‖u - v‖) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _))
          refine mul_le_mul
            (le_mul_of_one_le_right (sq_nonneg B) hB1)
            (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (sphereOneH s)]))
            (by positivity) (by positivity)
      _ = B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  have hterm2 :
      ‖sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖ ≤
        B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    have hiv_diff := norm_sphereInvOneAdd_sub_le hs hu hv
    calc ‖sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖
        ≤ B * ‖sphereMulCLM s hs v v‖ * ‖iu - iv‖ := norm_sphereMulCLM_le hs _ _
      _ ≤ B * (B * ‖v‖ * ‖v‖) * (B ^ 2 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs v v) (le_of_lt hB_pos))
            hiv_diff (norm_nonneg _) (by positivity)
      _ = (B * ‖v‖) * ‖v‖ * (B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖) := by ring
      _ ≤ 1 * (‖u‖ + ‖v‖) * (B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by linarith) (by linarith [norm_nonneg u])
            (norm_nonneg v) zero_le_one
      _ = B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  calc ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu +
        sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖
      ≤ ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu‖ +
        ‖sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖ := norm_add_le _ _
    _ ≤ B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ +
        B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ :=
        add_le_add hterm1 hterm2
    _ = 2 * B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-! #### 3. Square Root `sphereSqrtOneAdd` and Quadratic Taylor Remainder `sphereSqrtOneAddRem` -/

lemma exists_sphereSqrtZ {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    ∃ z : SphereH s, ‖z‖ ≤ ‖u‖ ∧
      (1 / 2 : ℝ) • (u - sphereMulCLM s hs z z) = z := by
  let T : SphereH s → SphereH s := fun z => (1 / 2 : ℝ) • (u - sphereMulCLM s hs z z)
  have h0 : ‖T 0‖ ≤ ((1 / 2 : ℝ) * ‖u‖) := by
    dsimp [T]
    rw [map_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hdiv : ((1 / 2 : ℝ) * ‖u‖) / (1 - (1 / 2 : ℝ)) = ‖u‖ := by ring
  have hBu : sphereAlgConst s * ‖u‖ ≤ 1 / 8 := by
    have hD1 : 1 ≤ sphereSmallDenom s := one_le_sphereSmallDenom s
    have hD_pos : 0 < sphereSmallDenom s := sphereSmallDenom_pos s
    calc sphereAlgConst s * ‖u‖
        ≤ sphereSmallDenom s * (1 / (8 * (sphereSmallDenom s) ^ 2)) :=
          mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) hu (norm_nonneg u) (le_of_lt hD_pos)
      _ = 1 / (8 * sphereSmallDenom s) := by field_simp [ne_of_gt hD_pos]
      _ ≤ 1 / (8 * 1) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 8 := by norm_num
  have hlip : ∀ x y : SphereH s,
      ‖x‖ ≤ ((1 / 2 : ℝ) * ‖u‖) / (1 - (1 / 2 : ℝ)) →
      ‖y‖ ≤ ((1 / 2 : ℝ) * ‖u‖) / (1 - (1 / 2 : ℝ)) →
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    rw [hdiv] at hx hy
    have hdiff : T x - T y =
        (-(1 / 2 : ℝ)) • sphereMulCLM s hs (x + y) (x - y) := by
      dsimp [T]
      rw [← sphereMulCLM_sq_sub_sq]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖sphereMulCLM s hs (x + y) (x - y)‖
        ≤ (1 / 2 : ℝ) * (sphereAlgConst s * ‖x + y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (sphereAlgConst s * (2 * ‖u‖) * ‖x - y‖) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (by linarith))
                (le_of_lt (sphereAlgConst_pos s)))
              (norm_nonneg _))
            (by norm_num)
      _ = (sphereAlgConst s * ‖u‖) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨z, hz_norm, hz_fp⟩ :=
    banach_fixed_point_of_iter T (C := (1 / 2 : ℝ) * ‖u‖) (r := 1 / 2)
      (by norm_num) (by norm_num) h0 hlip
  rw [hdiv] at hz_norm
  exact ⟨z, hz_norm, hz_fp⟩

/-- Contraction fixed point `z(u) ∈ SphereH s` solving `2 z + z² = u` for small `u`. -/
noncomputable def sphereSqrtZ (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  by
    classical
    exact if hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2) then
      (exists_sphereSqrtZ hs hu).choose
    else 0

/-- Banach-algebra square root `√(1_H + u) = 1_H + z(u)` in `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereSqrtOneAdd (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  sphereOneH s + sphereSqrtZ s hs u

/-- Quadratic Taylor remainder `√(1_H + u) - 1_H - (1/2) u = -(1/2) z(u)²` in `SphereH s`. -/
noncomputable def sphereSqrtOneAddRem (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  (-(1 / 2 : ℝ)) • sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)

lemma sphereSqrtZ_spec {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    ‖sphereSqrtZ s hs u‖ ≤ ‖u‖ ∧
      (1 / 2 : ℝ) • (u - sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)) =
        sphereSqrtZ s hs u := by
  unfold sphereSqrtZ
  simp only [hu, ↓reduceDIte]
  exact (exists_sphereSqrtZ hs hu).choose_spec

theorem mul_self_sphereSqrtOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    sphereMulCLM s hs (sphereSqrtOneAdd s hs u) (sphereSqrtOneAdd s hs u) =
      sphereOneH s + u := by
  have hz := (sphereSqrtZ_spec hs hu).2
  unfold sphereSqrtOneAdd
  rw [map_add, sphereMulCLM_add_left, sphereMulCLM_add_left,
      sphereMulCLM_one_left, sphereMulCLM_one_left, sphereMulCLM_one_right]
  have h2z : (2 : ℝ) • sphereSqrtZ s hs u +
      sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u) = u := by
    have h1 := congrArg ((2 : ℝ) • ·) hz
    simp only [smul_smul] at h1
    norm_num at h1
    rw [← h1]
    abel
  have hlin : sphereOneH s + sphereSqrtZ s hs u +
      (sphereSqrtZ s hs u + sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)) =
      sphereOneH s + ((2 : ℝ) • sphereSqrtZ s hs u +
        sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)) := by
    module
  rw [hlin, h2z]

theorem sphereSqrtOneAdd_eq_one_add_half_add_rem {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    sphereSqrtOneAdd s hs u =
      sphereOneH s + (1 / 2 : ℝ) • u + sphereSqrtOneAddRem s hs u := by
  have hz := (sphereSqrtZ_spec hs hu).2
  conv_lhs => unfold sphereSqrtOneAdd; rw [← hz]
  unfold sphereSqrtOneAddRem
  module

theorem evalChartH_sphereSqrtOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereSqrtOneAdd s hs u) b p =
      Real.sqrt (1 + evalChartH s (by omega) u b p) := by
  have hmul := congrArg (fun w => evalChartH s (by omega) w b p) (mul_self_sphereSqrtOneAdd hs hu)
  rw [evalChartH_sphereMulCLM, ← sq, evalChartH_one_add (by omega) u b p] at hmul
  have hz_norm := (sphereSqrtZ_spec hs hu).1
  have habs_z : |evalChartH s (by omega) (sphereSqrtZ s hs u) b p| ≤ 1 / 8 := by
    have hD1 : 1 ≤ sphereSmallDenom s := one_le_sphereSmallDenom s
    have hD_pos : 0 < sphereSmallDenom s := sphereSmallDenom_pos s
    calc |evalChartH s (by omega) (sphereSqrtZ s hs u) b p|
        ≤ sphereSupConst * ‖sphereSqrtZ s hs u‖ :=
          abs_evalChartH_le_sphereSupConst (by omega) _ b p
      _ ≤ sphereSmallDenom s * (1 / (8 * (sphereSmallDenom s) ^ 2)) :=
          mul_le_mul (sphereSupConst_le_sphereSmallDenom s) (hz_norm.trans hu)
            (norm_nonneg _) (le_of_lt hD_pos)
      _ = 1 / (8 * sphereSmallDenom s) := by field_simp [ne_of_gt hD_pos]
      _ ≤ 1 / (8 * 1) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 8 := by norm_num
  have hnonneg : 0 ≤ evalChartH s (by omega) (sphereSqrtOneAdd s hs u) b p := by
    unfold sphereSqrtOneAdd
    rw [evalChartH_one_add (by omega) _ b p]
    linarith [(abs_le.mp habs_z).1]
  rw [← hmul, Real.sqrt_sq hnonneg]

theorem norm_sphereSqrtOneAddRem_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2))
    (hv : ‖v‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    ‖sphereSqrtOneAddRem s hs u - sphereSqrtOneAddRem s hs v‖ ≤
      sphereAlgConst s * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  let zu := sphereSqrtZ s hs u
  let zv := sphereSqrtZ s hs v
  obtain ⟨hzu_norm, hzu_eq⟩ := sphereSqrtZ_spec hs hu
  obtain ⟨hzv_norm, hzv_eq⟩ := sphereSqrtZ_spec hs hv
  have hB_uv : B * (‖u‖ + ‖v‖) ≤ 1 / 4 := by
    have hD1 : 1 ≤ sphereSmallDenom s := one_le_sphereSmallDenom s
    have hD_pos : 0 < sphereSmallDenom s := sphereSmallDenom_pos s
    calc B * (‖u‖ + ‖v‖)
        ≤ sphereSmallDenom s * (2 * (1 / (8 * (sphereSmallDenom s) ^ 2))) :=
          mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) (by linarith)
            (add_nonneg (norm_nonneg u) (norm_nonneg v)) (le_of_lt hD_pos)
      _ = 1 / (4 * sphereSmallDenom s) := by field_simp [ne_of_gt hD_pos]; ring
      _ ≤ 1 / (4 * 1) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hz_diff_eq :
      zu - zv = (1 / 2 : ℝ) • ((u - v) - sphereMulCLM s hs (zu + zv) (zu - zv)) := by
    have hlhs : zu - zv =
        (1 / 2 : ℝ) • (u - sphereMulCLM s hs zu zu) -
        (1 / 2 : ℝ) • (v - sphereMulCLM s hs zv zv) := by
      dsimp [zu, zv]
      exact congrArg₂ (· - ·) hzu_eq.symm hzv_eq.symm
    conv_lhs => rw [hlhs]
    rw [← sphereMulCLM_sq_sub_sq]
    module
  have hz_diff_le : ‖zu - zv‖ ≤ ‖u - v‖ := by
    have h1 : ‖zu - zv‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ + (1 / 8 : ℝ) * ‖zu - zv‖ := by
      conv_lhs => rw [hz_diff_eq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hsub_le : ‖(u - v) - sphereMulCLM s hs (zu + zv) (zu - zv)‖ ≤
          ‖u - v‖ + B * (‖u‖ + ‖v‖) * ‖zu - zv‖ := by
        calc ‖(u - v) - sphereMulCLM s hs (zu + zv) (zu - zv)‖
            ≤ ‖u - v‖ + ‖sphereMulCLM s hs (zu + zv) (zu - zv)‖ := norm_sub_le _ _
          _ ≤ ‖u - v‖ + B * ‖zu + zv‖ * ‖zu - zv‖ :=
              add_le_add le_rfl (norm_sphereMulCLM_le hs _ _)
          _ ≤ ‖u - v‖ + B * (‖u‖ + ‖v‖) * ‖zu - zv‖ := by
              refine add_le_add le_rfl
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    ((norm_add_le zu zv).trans (add_le_add hzu_norm hzv_norm))
                    (le_of_lt hB_pos))
                  (norm_nonneg _))
      have hmul_quarter : B * (‖u‖ + ‖v‖) * ‖zu - zv‖ ≤ (1 / 4 : ℝ) * ‖zu - zv‖ :=
        mul_le_mul_of_nonneg_right hB_uv (norm_nonneg _)
      linarith
    linarith [norm_nonneg (u - v)]
  have hrem_eq :
      sphereSqrtOneAddRem s hs u - sphereSqrtOneAddRem s hs v =
        (-(1 / 2 : ℝ)) • sphereMulCLM s hs (zu + zv) (zu - zv) := by
    change (-(1 / 2 : ℝ)) • sphereMulCLM s hs zu zu -
        (-(1 / 2 : ℝ)) • sphereMulCLM s hs zv zv = _
    rw [← sphereMulCLM_sq_sub_sq]
    module
  rw [hrem_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖sphereMulCLM s hs (zu + zv) (zu - zv)‖
      ≤ (1 / 2 : ℝ) * (B * ‖zu + zv‖ * ‖zu - zv‖) :=
        mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (B * (‖u‖ + ‖v‖) * ‖u - v‖) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_left
              ((norm_add_le zu zv).trans (add_le_add hzu_norm hzv_norm))
              (le_of_lt hB_pos))
            hz_diff_le (norm_nonneg _)
            (mul_nonneg (le_of_lt hB_pos) (add_nonneg (norm_nonneg u) (norm_nonneg v))))
          (by norm_num)
    _ ≤ B * (‖u‖ + ‖v‖) * ‖u - v‖ := by
        nlinarith [mul_nonneg (mul_nonneg (le_of_lt hB_pos)
          (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg (u - v))]

end TruthMines.SubextremalKerrHorizonGluing
