module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Isolated eigenvalues of isometries

Let `T` be a surjective linear isometry of a complex Banach space such that `T - 1` is bounded below
on a closed subspace of finite codimension. Then `T - 1` has finite-dimensional kernel and closed
range, and the space is the direct sum of the kernel and the range.
-/

@[expose] public section

open Filter Module Topology

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `A` is bounded below on some closed subspace of finite codimension. -/
def BoundedBelowCofinite (A : X →L[ℂ] X) : Prop :=
  ∃ H : Submodule ℂ X, IsClosed (H : Set X) ∧ FiniteDimensional ℂ (X ⧸ H) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ H, c * ‖x‖ ≤ ‖A x‖

/-- If `A` is bounded below on a closed subspace of finite codimension, then every bounded sequence
whose image under `A` converges has a convergent subsequence. -/
theorem BoundedBelowCofinite.exists_subseq [CompleteSpace X] {A : X →L[ℂ] X}
    (hA : BoundedBelowCofinite A) {u : ℕ → X} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) {v : X}
    (hv : Tendsto (fun n => A (u n)) atTop (𝓝 v)) :
    ∃ z, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => u (φ n)) atTop (𝓝 z) := by
  obtain ⟨H, hH, hfin, c, hc, hcA⟩ := hA
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hH
  -- the finite-dimensional component
  let K : Submodule ℂ X := π.ker
  have hK : FiniteDimensional ℂ K := by
    let f : K →ₗ[ℂ] X ⧸ H := H.mkQ.comp K.subtype
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 : (x : X) ∈ H := (Submodule.Quotient.mk_eq_zero H).mp hx
      have h2 := hπ ⟨x, h1⟩
      have h3 : π (x : X) = 0 := x.2
      rw [h3] at h2
      exact Subtype.ext (congrArg Subtype.val h2).symm
    exact FiniteDimensional.of_injective f hf
  let q : X → K := fun x => ⟨x - π x, by change π _ = 0; rw [map_sub, hπ, sub_self]⟩
  have hqb : ∀ n, ‖q (u n)‖ ≤ (1 + ‖π‖) * R := fun n => by
    change ‖u n - (π (u n) : X)‖ ≤ _
    have h1 : ‖(π (u n) : X)‖ ≤ ‖π‖ * ‖u n‖ := π.le_opNorm _
    have h2 := norm_sub_le (u n) (π (u n) : X)
    nlinarith [hu n, norm_nonneg π, mul_le_mul_of_nonneg_left (hu n) (norm_nonneg π)]
  have : ProperSpace K := FiniteDimensional.proper ℂ K
  obtain ⟨k, -, φ, hφ, hk⟩ := tendsto_subseq_of_bounded (x := fun n => q (u n))
    (Metric.isBounded_closedBall (x := (0 : K)) (r := (1 + ‖π‖) * R))
    (fun n => mem_closedBall_zero_iff.mpr (hqb n))
  have hk' : Tendsto (fun n => u (φ n) - (π (u (φ n)) : X)) atTop (𝓝 (k : X)) :=
    (continuous_subtype_val.tendsto k).comp hk
  -- the component in `H` is Cauchy
  have hAH : Tendsto (fun n => A (π (u (φ n)) : X)) atTop (𝓝 (v - A k)) := by
    have h1 := (hv.comp hφ.tendsto_atTop).sub ((A.continuous.tendsto _).comp hk')
    refine h1.congr fun n => ?_
    simp
  have hC : CauchySeq fun n => (π (u (φ n)) : X) := by
    have h1 := hAH.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 (c * ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h2 := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at h2
    have h3 := hcA _ (H.sub_mem (π (u (φ m))).2 (π (u (φ n))).2)
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (h3.trans_lt h2) hc.le
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨k + w, φ, hφ, ?_⟩
  refine (hk'.add hw).congr fun n => ?_
  simp

/-- The kernel of an operator that is bounded below on a closed subspace of finite codimension is
finite-dimensional. -/
theorem BoundedBelowCofinite.finiteDimensional_ker {A : X →L[ℂ] X} (hA : BoundedBelowCofinite A) :
    FiniteDimensional ℂ A.ker := by
  obtain ⟨H, -, hfin, c, hc, hcA⟩ := hA
  let f : A.ker →ₗ[ℂ] X ⧸ H := H.mkQ.comp A.ker.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : X) ∈ H := (Submodule.Quotient.mk_eq_zero H).mp hx
    have h2 := hcA _ h1
    have h3 : A (x : X) = 0 := x.2
    rw [h3, norm_zero] at h2
    have h4 : ‖(x : X)‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact Subtype.ext (norm_le_zero_iff.mp h4)
  exact FiniteDimensional.of_injective f hf

/-- The operator `T - 1` attached to an isometry `T`. -/
noncomputable def subOne (T : X ≃ₗᵢ[ℂ] X) : X →L[ℂ] X := (T : X →L[ℂ] X) - 1

@[simp] theorem subOne_apply (T : X ≃ₗᵢ[ℂ] X) (x : X) : subOne T x = T x - x := rfl

/-- For an isometry `T`, the kernel and the range of `T - 1` meet only in `0`. -/
theorem eq_zero_of_mem_ker_of_mem_range (T : X ≃ₗᵢ[ℂ] X) {y z : X} (hz : T z = z)
    (hy : T y - y = z) : z = 0 := by
  have h1 : ∀ n : ℕ, (T : X → X)^[n] y = y + (n : ℂ) • z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hTy : T y = y + z := sub_eq_iff_eq_add'.mp hy
      rw [Function.iterate_succ_apply', ih, map_add, map_smul, hz, hTy]
      push_cast
      rw [add_smul, one_smul]; abel
  have h2 : ∀ n : ℕ, ‖(T : X → X)^[n] y‖ = ‖y‖ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have h3 : ∀ n : ℕ, (n : ℝ) * ‖z‖ ≤ 2 * ‖y‖ := by
    intro n
    have h4 : (n : ℂ) • z = (T : X → X)^[n] y - y := by rw [h1]; abel
    calc (n : ℝ) * ‖z‖ = ‖(n : ℂ) • z‖ := by rw [norm_smul]; simp
      _ ≤ ‖(T : X → X)^[n] y‖ + ‖y‖ := by rw [h4]; exact norm_sub_le _ _
      _ = 2 * ‖y‖ := by rw [h2]; ring
  by_contra hne
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖y‖ / ‖z‖)
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (h3 n) (not_le.mpr hn)

/-- An operator that is bounded below on a closed subspace of finite codimension has closed
range. -/
theorem BoundedBelowCofinite.isClosed_range [CompleteSpace X] {A : X →L[ℂ] X}
    (hA : BoundedBelowCofinite A) : IsClosed (A.range : Set X) := by
  obtain ⟨H, hH, hfin, c, hc, hcA⟩ := hA
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) (A.domRestrict H) := by
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun x => ?_
    rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hcA _ x.2
  have hcomp : CompleteSpace H := hH.completeSpace_coe
  have hemb : Topology.IsClosedEmbedding (A.domRestrict H) :=
    hanti.isClosedEmbedding (A.domRestrict H).uniformContinuous
  have hcofg : H.CoFG := hfin
  exact ((A.isStrictMap_isClosed_range_iff_restrict H hH).mpr
    ⟨hemb.isClosedMap.isStrictMap hemb.continuous, hemb.isClosed_range⟩).2

/-- For an isometry `T` and a scalar `μ` off the unit circle, `T - μ` is bijective. -/
theorem bijective_sub_smul_of_norm_ne_one [CompleteSpace X] (T : X ≃ₗᵢ[ℂ] X) {μ : ℂ}
    (hμ : ‖μ‖ ≠ 1) : Function.Bijective fun x => T x - μ • x := by
  have key : ∀ (S : X ≃ₗᵢ[ℂ] X) (ν : ℂ), ‖ν‖ < 1 → Function.Bijective fun x => x - ν • S x := by
    intro S ν hν
    have h1 : ‖ν • (S : X →L[ℂ] X)‖ < 1 := by
      refine lt_of_le_of_lt ?_ hν
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      change ‖ν • S x‖ ≤ _
      rw [norm_smul, S.norm_map]
    exact (ContinuousLinearMap.isUnit_iff_bijective).mp (isUnit_one_sub_of_norm_lt_one h1)
  rcases lt_or_gt_of_ne hμ with h | h
  · have h1 : (fun x => T x - μ • x) = T ∘ fun x => x - μ • T.symm x := by
      ext x; simp
    rw [h1]
    exact T.bijective.comp (key T.symm μ h)
  · have hμ0 : μ ≠ 0 := by
      rintro rfl; simp at h; linarith
    have h1 : (fun x => T x - μ • x) = (fun x => (-μ) • x) ∘ fun x => x - μ⁻¹ • T x := by
      ext x
      simp only [Function.comp_apply, smul_sub, smul_smul, mul_inv_cancel₀ hμ0, neg_smul, one_smul]
      abel
    rw [h1]
    exact (MulAction.bijective₀ (neg_ne_zero.mpr hμ0)).comp
      (key T μ⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h))

/-- If `T - 1` is bounded below on a closed subspace of finite codimension, then every vector is the
sum of a fixed vector of `T` and a vector in the range of `T - 1`. The fixed vector is a limit point
of `-t (T - (1 + t))⁻¹ x` as `t → 0+`. -/
theorem exists_fixed_add [CompleteSpace X] (T : X ≃ₗᵢ[ℂ] X)
    (hT : BoundedBelowCofinite (subOne T)) (x : X) : ∃ z y, T z = z ∧ x = z + (T y - y) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  have hsurj : ∀ n, ∃ y, T y - ((1 + t n : ℝ) : ℂ) • y = x := fun n => by
    refine (bijective_sub_smul_of_norm_ne_one T ?_).2 x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht n])]
    linarith [ht n]
  choose y hy using hsurj
  let z : ℕ → X := fun n => (t n : ℂ) • y n
  have hz : ∀ n, ‖z n‖ ≤ ‖x‖ := fun n => by
    have h1 : ‖((1 + t n : ℝ) : ℂ) • y n‖ - ‖T (y n)‖ ≤ ‖x‖ := by
      rw [← hy n, ← norm_neg (T (y n) - _), neg_sub]
      exact norm_sub_norm_le _ _
    rw [norm_smul, T.norm_map, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [ht n])] at h1
    simp only [z]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht n)]
    linarith
  have hAy : ∀ n, subOne T (y n) = x + z n := fun n => by
    have h1 := hy n
    push_cast at h1
    rw [add_smul, one_smul] at h1
    rw [subOne_apply, ← h1]
    simp only [z]; abel
  have hAz : Tendsto (fun n => subOne T (z n)) atTop (𝓝 0) := by
    have h1 : ∀ n, ‖subOne T (z n)‖ ≤ t n * (2 * ‖x‖) := fun n => by
      have h2 : subOne T (z n) = (t n : ℂ) • (x + z n) := by
        rw [← hAy]; exact map_smul _ _ _
      rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht n)]
      refine mul_le_mul_of_nonneg_left ?_ (ht n).le
      linarith [norm_add_le x (z n), hz n]
    have h2 : Tendsto (fun n => t n * (2 * ‖x‖)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖x‖)
      simpa [t] using this
    exact squeeze_zero_norm h1 h2
  obtain ⟨w, φ, hφ, hw⟩ := hT.exists_subseq hz hAz
  have hw0 : subOne T w = 0 :=
    tendsto_nhds_unique (((subOne T).continuous.tendsto w).comp hw) (hAz.comp hφ.tendsto_atTop)
  have hmem : x + w ∈ ((subOne T).range : Set X) := by
    refine hT.isClosed_range.mem_of_tendsto (hw.const_add x) (Eventually.of_forall fun n => ?_)
    exact ⟨y (φ n), hAy (φ n)⟩
  obtain ⟨u, hu⟩ := hmem
  have hu' : T u - u = x + w := hu
  refine ⟨-w, u, ?_, ?_⟩
  · have h1 : T w - w = 0 := hw0
    rw [map_neg, sub_eq_zero.mp h1]
  · rw [hu']; abel

end TruthMines.Results.HereditarilyIndecomposableIsometries
