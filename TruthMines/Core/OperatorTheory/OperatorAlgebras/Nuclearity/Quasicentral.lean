module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity.CPAP
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.GNS
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Quasicentral Approximate Units and Commutator Estimates

This module establishes Arveson's quasicentral approximate unit theorem for the kernel ideal of a
unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q` between unital C*-algebras, together with the continuous
functional calculus commutator and quotient-norm estimates used in the Choi–Effros lifting theorem.

## Main Results

* `exists_four_positive_decomposition`: every continuous linear functional `f : B →L[ℂ] ℂ` on a
  unital C*-algebra is a linear combination `φ₁ - φ₂ + i (φ₃ - φ₄)` of four positive linear
  functionals.
* `kerIdeal`: the closed two-sided `*`-ideal `ker π` as a `NonUnitalStarSubalgebra ℂ B`.
* `tendsto_commutator_approximateUnit`: for any `f : B →L[ℂ] ℂ` and `b : B`,
  `f (u * b - b * u) → 0` along `CStarAlgebra.approximateUnit (kerIdeal π)`.
* `exists_quasicentral_approx`: Arveson's quasicentral approximate unit theorem (Arveson 1977,
  Theorem 1) producing `e ∈ kerIdeal π` with `u₀ ≤ e`, `0 ≤ e`, `‖e‖ ≤ 1`, left/right
  approximate-identity error `< ε` on any finite `FJ ⊆ kerIdeal π`, and commutator norm `< ε` on
  any finite `F ⊆ B`.
* `cfc_commutator_lt`: uniform Weierstrass/CFC commutator bound for `g ∈ C([0, 1], ℝ)`.
* `norm_sqrt_one_sub_mul_le`: for `x : B` and `δ > 0`, there exist `j₀ ∈ kerIdeal π` and `η > 0`
  such that `‖(1 - e)^{1/2} x (1 - e)^{1/2}‖ ≤ ‖π x‖ + δ` whenever `0 ≤ e ≤ 1` in `kerIdeal π`
  satisfies `‖(1 - e) * j₀‖ < η`.

## References

* W. Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355.
* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Section 1.5 and
  Appendix C.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity

open TruthMines.Core.OperatorTheory.OperatorAlgebras

section JordanDecomposition

/-- Positive real scaling of a positive linear functional. -/
private def scalePosFunctional {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (r : ℝ) (hr : 0 ≤ r) (φ : B →ₚ[ℂ] ℂ) : B →ₚ[ℂ] ℂ where
  toLinearMap := (r : ℂ) • φ.toLinearMap
  monotone' a b hab := by
    change (r : ℂ) * φ a ≤ (r : ℂ) * φ b
    exact mul_le_mul_of_nonneg_left (φ.monotone' hab) (Complex.zero_le_real.mpr hr)

@[simp]
private theorem scalePosFunctional_apply {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (r : ℝ) (hr : 0 ≤ r) (φ : B →ₚ[ℂ] ℂ) (b : B) :
    scalePosFunctional r hr φ b = (r : ℂ) * φ b := rfl

/-- Self-adjoint (Hermitian) part of a continuous linear functional `f : B →L[ℂ] ℂ`:
`rePartFunctional f b = (f b + star (f (star b))) / 2`. -/
private noncomputable def rePartFunctional {B : Type*} [CStarAlgebra B] (f : B →L[ℂ] ℂ) :
    B →L[ℂ] ℂ :=
  let L : B →ₗ[ℂ] ℂ :=
    { toFun := fun b => (2⁻¹ : ℂ) * (f b + star (f (star b)))
      map_add' := fun a b => by simp only [map_add, star_add]; ring
      map_smul' := fun c a => by
        simp only [map_smul, star_smul, smul_eq_mul, RingHom.id_apply]
        ring_nf
        simp }
  L.mkContinuous ‖f‖ fun b => by
    change ‖(2⁻¹ : ℂ) * (f b + star (f (star b)))‖ ≤ ‖f‖ * ‖b‖
    calc ‖(2⁻¹ : ℂ) * (f b + star (f (star b)))‖
        = (2⁻¹ : ℝ) * ‖f b + star (f (star b))‖ := by
          rw [norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ (2⁻¹ : ℝ) * (‖f b‖ + ‖star (f (star b))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = (2⁻¹ : ℝ) * (‖f b‖ + ‖f (star b)‖) := by rw [norm_star]
      _ ≤ (2⁻¹ : ℝ) * (‖f‖ * ‖b‖ + ‖f‖ * ‖star b‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (f.le_opNorm b) (f.le_opNorm (star b)))
            (by positivity)
      _ = ‖f‖ * ‖b‖ := by rw [norm_star]; ring

private theorem rePartFunctional_star {B : Type*} [CStarAlgebra B] (f : B →L[ℂ] ℂ) (b : B) :
    rePartFunctional f (star b) = star (rePartFunctional f b) := by
  change (2⁻¹ : ℂ) * (f (star b) + star (f (star (star b)))) =
    star ((2⁻¹ : ℂ) * (f b + star (f (star b))))
  simp only [star_star, star_mul', star_add, star_inv₀, show star (2 : ℂ) = 2 by norm_num]
  ring

/-- Every continuous `ℝ`-linear functional on `WeakDual ℂ B` is of the form `ψ ↦ (ψ x).re` for
some `x : B`. -/
private theorem exists_weakDual_real_dual_repr {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (L : StrongDual ℝ (WeakDual ℂ B)) :
    ∃ x : B, ∀ ψ : WeakDual ℂ B, L ψ = (ψ x).re := by
  have hnhds : L ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : WeakDual ℂ B) :=
    L.continuous.continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  have hnhds_ind : L ⁻¹' Metric.ball (0 : ℝ) 1 ∈
      Filter.comap (fun (ψ : WeakDual ℂ B) (b : B) => ψ b) (𝓝 (fun _ : B => (0 : ℂ))) := by
    change L ⁻¹' Metric.ball (0 : ℝ) 1 ∈
      Filter.comap (fun (ψ : WeakDual ℂ B) (b : B) => ψ b) (𝓝 ((fun (ψ : WeakDual ℂ B) (b : B) => ψ b) 0))
    rw [← nhds_induced]
    exact hnhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp hnhds_ind
  rw [nhds_pi] at hU_nhds
  obtain ⟨⟨I, t⟩, ⟨hI_fin, ht_nhds⟩, ht_sub⟩ :=
    (Filter.hasBasis_pi fun _ : B => (𝓝 (0 : ℂ)).basis_sets).mem_iff.mp hU_nhds
  classical
  let F : Finset B := hI_fin.toFinset
  have hker : ∀ ψ : WeakDual ℂ B, (∀ b ∈ F, ψ b = 0) → L ψ = 0 := by
    intro ψ hψ
    by_contra hne
    have hpos : 0 < |L ψ| := abs_pos.mpr hne
    let r : ℝ := 2 / |L ψ|
    have hmem_t : (fun b : B => (r • ψ) b) ∈ Set.pi I t := fun b hb => by
      have h0 : (fun b : B => (r • ψ) b) b = 0 := by
        change (r : ℂ) * ψ b = 0
        rw [hψ b (hI_fin.mem_toFinset.mpr hb), mul_zero]
      rw [h0]
      exact mem_of_mem_nhds (ht_nhds b hb)
    have hlt : L (r • ψ) ∈ Metric.ball (0 : ℝ) 1 := hU_sub (ht_sub hmem_t)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity : 0 < r)] at hlt
    have hr_mul : r * |L ψ| = 2 := by dsimp only [r]; field_simp
    linarith
  let ev : WeakDual ℂ B →ₗ[ℝ] (F → ℂ) :=
    { toFun := fun ψ b => ψ b.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W : Submodule ℝ (F → ℂ) := LinearMap.range ev
  let L0 : W →ₗ[ℝ] ℝ :=
    (ev.ker.liftQ L.toLinearMap fun ψ hψ => by
      rw [LinearMap.mem_ker] at hψ
      exact hker ψ fun b hb => congr_fun hψ ⟨b, hb⟩).comp
      (LinearMap.quotKerEquivRange ev).symm.toLinearMap
  obtain ⟨L1, hL1⟩ := L0.exists_extend
  have hL1_ev : ∀ ψ : WeakDual ℂ B, L1 (ev ψ) = L ψ := fun ψ => by
    have h := LinearMap.congr_fun hL1 ⟨ev ψ, ⟨ψ, rfl⟩⟩
    have hq : ev.quotKerEquivRange.symm ⟨ev ψ, ⟨ψ, rfl⟩⟩ = Submodule.Quotient.mk ψ :=
      ev.quotKerEquivRange.injective (by
        rw [LinearEquiv.apply_symm_apply]
        rfl)
    have hq_lift : (ev.ker.liftQ L.toLinearMap fun χ hχ => by
        rw [LinearMap.mem_ker] at hχ
        exact hker χ fun b hb => congr_fun hχ ⟨b, hb⟩) (Submodule.Quotient.mk ψ) = L ψ := rfl
    rw [← hq_lift]
    simpa [L0, hq] using h
  let α : F → ℝ := fun b => L1 (Pi.single b (1 : ℂ))
  let β : F → ℝ := fun b => L1 (Pi.single b Complex.I)
  let x : B := ∑ b : F, ((α b : ℂ) - Complex.I * (β b : ℂ)) • b.1
  refine ⟨x, fun ψ => ?_⟩
  have hdecomp : ev ψ =
      ∑ b : F, ((ev ψ b).re • (Pi.single b (1 : ℂ) : F → ℂ) +
        (ev ψ b).im • (Pi.single b Complex.I : F → ℂ)) := by
    ext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
      exact (Complex.re_add_im (ev ψ b)).symm
    · intro c _ hcb
      simp [Pi.single_eq_of_ne hcb.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [← hL1_ev ψ, hdecomp, map_sum]
  change ∑ b : F, (L1 ((ψ b.1).re • (Pi.single b (1 : ℂ) : F → ℂ) +
      (ψ b.1).im • (Pi.single b Complex.I : F → ℂ))) =
    (ψ (∑ b : F, ((α b : ℂ) - Complex.I * (β b : ℂ)) • b.1)).re
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_smul, smul_eq_mul]
  change (ψ b.1).re * α b + (ψ b.1).im * β b =
    (((α b : ℂ) - Complex.I * (β b : ℂ)) * ψ b.1).re
  simp [Complex.mul_re]; ring

/-- Decomposition of a bounded Hermitian functional into two positive linear functionals via
weak-* Hahn–Banach separation on the compact convex set `{s • φ - t • ψ | s, t ≥ 0, s + t ≤ 1}`. -/
private theorem exists_two_positive_of_hermitian {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (g : B →L[ℂ] ℂ) (hg : ∀ b : B, g (star b) = star (g b)) :
    ∃ φ₁ φ₂ : B →ₚ[ℂ] ℂ, ∀ b : B, g b = φ₁ b - φ₂ b := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨0, 0, fun b => by rw [Subsingleton.elim b 0]; simp⟩
  by_cases hgn : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hgn
    exact ⟨0, 0, fun b => by simp [hg0]⟩
  have hgn_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hgn)
  let g₀ : B →L[ℂ] ℂ := ((‖g‖⁻¹ : ℝ) : ℂ) • g
  have hg₀_norm : ‖g₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgn_pos.le),
      inv_mul_cancel₀ hgn]
  have hg₀_herm : ∀ b : B, g₀ (star b) = star (g₀ b) := fun b => by
    change ((‖g‖⁻¹ : ℝ) : ℂ) * g (star b) = star (((‖g‖⁻¹ : ℝ) : ℂ) * g b)
    rw [hg b, star_mul', Complex.star_def, Complex.conj_ofReal]
  let S : Set (WeakDual ℂ B) := StrongDual.toWeakDual '' stateSet B
  have hS_comp : IsCompact S := isCompact_stateSet_weakDual (A := B)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨φ₁, hφ₁, rfl⟩ _ ⟨φ₂, hφ₂, rfl⟩ a b ha hb hab
    refine ⟨a • φ₁ + b • φ₂, stateSet_convex hφ₁ hφ₂ ha hb hab, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change (a : ℂ) * φ₁ x + (b : ℂ) * φ₂ x =
      (a • StrongDual.toWeakDual φ₁ + b • StrongDual.toWeakDual φ₂) x
    rfl
  have hS_ne : S.Nonempty := (stateSet_nonempty (A := B)).image _
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hT_comp : IsCompact T := by
    refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
      exact ⟨⟨hs, by linarith⟩, ⟨ht, by linarith⟩⟩
  let Φ : (ℝ × ℝ) × WeakDual ℂ B × WeakDual ℂ B → WeakDual ℂ B :=
    fun q => q.1.1 • q.2.1 - q.1.2 • q.2.2
  let K : Set (WeakDual ℂ B) := Φ '' (T ×ˢ (S ×ˢ S))
  have hK_comp : IsCompact K := by
    have hcont : Continuous Φ := by
      refine WeakDual.continuous_of_continuous_eval fun b => ?_
      change Continuous fun q : (ℝ × ℝ) × WeakDual ℂ B × WeakDual ℂ B =>
        (q.1.1 : ℂ) * q.2.1 b - (q.1.2 : ℂ) * q.2.2 b
      have h1 : Continuous fun q : (ℝ × ℝ) × WeakDual ℂ B × WeakDual ℂ B => (q.1.1 : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)
      have h2 : Continuous fun q : (ℝ × ℝ) × WeakDual ℂ B × WeakDual ℂ B => (q.1.2 : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)
      have h3 : Continuous fun q : (ℝ × ℝ) × WeakDual ℂ B × WeakDual ℂ B => q.2.1 b :=
        (WeakDual.eval_continuous b).comp (continuous_fst.comp continuous_snd)
      have h4 : Continuous fun q : (ℝ × ℝ) × WeakDual ℂ B × WeakDual ℂ B => q.2.2 b :=
        (WeakDual.eval_continuous b).comp (continuous_snd.comp continuous_snd)
      exact (h1.mul h3).sub (h2.mul h4)
    exact (hT_comp.prod (hS_comp.prod hS_comp)).image hcont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨⟨⟨s₁, t₁⟩, ⟨φ₁, ψ₁⟩⟩, ⟨⟨hs₁, ht₁, hst₁⟩, ⟨hφ₁, hψ₁⟩⟩, rfl⟩
      _ ⟨⟨⟨s₂, t₂⟩, ⟨φ₂, ψ₂⟩⟩, ⟨⟨hs₂, ht₂, hst₂⟩, ⟨hφ₂, hψ₂⟩⟩, rfl⟩ α β hα hβ hαβ
    obtain ⟨φ₀, hφ₀⟩ := hS_ne
    let s : ℝ := α * s₁ + β * s₂
    let t : ℝ := α * t₁ + β * t₂
    have hs : 0 ≤ s := by positivity
    have ht : 0 ≤ t := by positivity
    have hst : s + t ≤ 1 := by
      have : s + t = α * (s₁ + t₁) + β * (s₂ + t₂) := by ring
      nlinarith
    have h1 : ∃ φ ∈ S, ∀ b : B, (s : ℂ) * φ b = ((α * s₁ : ℝ) : ℂ) * φ₁ b + ((β * s₂ : ℝ) : ℂ) * φ₂ b := by
      by_cases hs0 : s = 0
      · refine ⟨φ₀, hφ₀, fun b => ?_⟩
        simp [hs0, show α * s₁ = 0 by nlinarith, show β * s₂ = 0 by nlinarith]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        refine ⟨(α * s₁ / s) • φ₁ + (β * s₂ / s) • φ₂,
          hS_conv hφ₁ hφ₂ (by positivity) (by positivity) (by field_simp; ring), fun b => ?_⟩
        change (s : ℂ) * (((α * s₁ / s : ℝ) : ℂ) * φ₁ b + ((β * s₂ / s : ℝ) : ℂ) * φ₂ b) =
          ((α * s₁ : ℝ) : ℂ) * φ₁ b + ((β * s₂ : ℝ) : ℂ) * φ₂ b
        push_cast
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
        field_simp
    have h2 : ∃ ψ ∈ S, ∀ b : B, (t : ℂ) * ψ b = ((α * t₁ : ℝ) : ℂ) * ψ₁ b + ((β * t₂ : ℝ) : ℂ) * ψ₂ b := by
      by_cases ht0 : t = 0
      · refine ⟨φ₀, hφ₀, fun b => ?_⟩
        simp [ht0, show α * t₁ = 0 by nlinarith, show β * t₂ = 0 by nlinarith]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        refine ⟨(α * t₁ / t) • ψ₁ + (β * t₂ / t) • ψ₂,
          hS_conv hψ₁ hψ₂ (by positivity) (by positivity) (by field_simp; ring), fun b => ?_⟩
        change (t : ℂ) * (((α * t₁ / t : ℝ) : ℂ) * ψ₁ b + ((β * t₂ / t : ℝ) : ℂ) * ψ₂ b) =
          ((α * t₁ : ℝ) : ℂ) * ψ₁ b + ((β * t₂ : ℝ) : ℂ) * ψ₂ b
        push_cast
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        field_simp
    obtain ⟨φ, hφ, hφ_eq⟩ := h1
    obtain ⟨ψ, hψ, hψ_eq⟩ := h2
    refine ⟨⟨(s, t), (φ, ψ)⟩, ⟨⟨hs, ht, hst⟩, ⟨hφ, hψ⟩⟩, ?_⟩
    apply ContinuousLinearMap.ext
    intro b
    change (s : ℂ) * φ b - (t : ℂ) * ψ b =
      (α : ℂ) * ((s₁ : ℂ) * φ₁ b - (t₁ : ℂ) * ψ₁ b) +
      (β : ℂ) * ((s₂ : ℂ) * φ₂ b - (t₂ : ℂ) * ψ₂ b)
    rw [hφ_eq b, hψ_eq b]
    push_cast
    ring
  have hcontSMul : ContinuousSMul ℝ (WeakDual ℂ B) :=
    ⟨WeakDual.continuous_of_continuous_eval fun b =>
      (Complex.continuous_ofReal.comp continuous_fst).mul
        ((WeakDual.eval_continuous b).comp continuous_snd)⟩
  have hlocConv : LocallyConvexSpace ℝ (WeakDual ℂ B) :=
    (topDualPairing ℂ B).weakBilin_withSeminorms.toLocallyConvexSpace
  have hg₀_mem : StrongDual.toWeakDual g₀ ∈ K := by
    by_contra hnot
    obtain ⟨L, u, hLu, hu_lt⟩ :=
      @geometric_hahn_banach_closed_point (WeakDual ℂ B) _ _ _ _ _ _ hcontSMul hlocConv
        hK_conv hK_comp.isClosed hnot
    obtain ⟨x, hL_eq⟩ := exists_weakDual_real_dual_repr L
    let h : B := (2⁻¹ : ℂ) • (x + star x)
    have hh_sa : IsSelfAdjoint h := by
      change star ((2⁻¹ : ℂ) • (x + star x)) = (2⁻¹ : ℂ) • (x + star x)
      simp only [star_smul, star_add, star_star, star_inv₀, show star (2 : ℂ) = 2 by norm_num]
      rw [add_comm]
    have hgh : (g₀ h).re = L (StrongDual.toWeakDual g₀) := by
      rw [show L (StrongDual.toWeakDual g₀) = (g₀ x).re from hL_eq (StrongDual.toWeakDual g₀)]
      change (g₀ ((2⁻¹ : ℂ) • (x + star x))).re = (g₀ x).re
      rw [map_smul, map_add, hg₀_herm x, smul_eq_mul]
      simp [Complex.mul_re, Complex.add_re]
      ring
    have hg_le : (g₀ h).re ≤ ‖h‖ := by
      calc (g₀ h).re ≤ ‖g₀ h‖ := Complex.re_le_norm _
        _ ≤ ‖g₀‖ * ‖h‖ := g₀.le_opNorm h
        _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hg₀_norm (norm_nonneg h)
        _ = ‖h‖ := one_mul _
    have hst_bound : ∀ φ : B →L[ℂ] ℂ, φ ∈ stateSet B → |(φ h).re| < u := by
      intro φ hφ
      have hφ_herm : φ (star x) = star (φ x) := map_star (toPositiveLinearMap hφ.1) x
      have hφ_eq : (φ h).re = L (StrongDual.toWeakDual φ) := by
        rw [show L (StrongDual.toWeakDual φ) = (φ x).re from hL_eq (StrongDual.toWeakDual φ)]
        change (φ ((2⁻¹ : ℂ) • (x + star x))).re = (φ x).re
        rw [map_smul, map_add, hφ_herm, smul_eq_mul]
        simp [Complex.mul_re, Complex.add_re]
        ring
      rw [hφ_eq, abs_lt]
      have hmem1 : StrongDual.toWeakDual φ ∈ K :=
        ⟨⟨(1, 0), (StrongDual.toWeakDual φ, StrongDual.toWeakDual φ)⟩,
          ⟨⟨zero_le_one, le_rfl, by norm_num⟩, ⟨⟨φ, hφ, rfl⟩, ⟨φ, hφ, rfl⟩⟩⟩, by
            apply ContinuousLinearMap.ext; intro b
            change (1 : ℂ) * φ b - (0 : ℂ) * φ b = φ b; ring⟩
      have hmem2 : -StrongDual.toWeakDual φ ∈ K :=
        ⟨⟨(0, 1), (StrongDual.toWeakDual φ, StrongDual.toWeakDual φ)⟩,
          ⟨⟨le_rfl, zero_le_one, by norm_num⟩, ⟨⟨φ, hφ, rfl⟩, ⟨φ, hφ, rfl⟩⟩⟩, by
            apply ContinuousLinearMap.ext; intro b
            change (0 : ℂ) * φ b - (1 : ℂ) * φ b = -(φ b); ring⟩
      refine ⟨?_, hLu _ hmem1⟩
      have := hLu _ hmem2
      rw [map_neg] at this
      linarith
    have hspec_add_iff : ∀ r : ℝ,
        r ∈ spectrum ℝ (‖h‖ • (1 : B) + h) ↔ r - ‖h‖ ∈ spectrum ℝ h := fun r => by
      simp only [spectrum.mem_iff]
      have heq : algebraMap ℝ B r - (‖h‖ • (1 : B) + h) = algebraMap ℝ B (r - ‖h‖) - h := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
        abel
      rw [heq]
    have hspec_sub_iff : ∀ r : ℝ,
        r ∈ spectrum ℝ (‖h‖ • (1 : B) - h) ↔ ‖h‖ - r ∈ spectrum ℝ h := fun r => by
      simp only [spectrum.mem_iff]
      have heq : algebraMap ℝ B r - (‖h‖ • (1 : B) - h) = -(algebraMap ℝ B (‖h‖ - r) - h) := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
        abel
      rw [heq, IsUnit.neg_iff]
    have hadd_sa : IsSelfAdjoint (‖h‖ • (1 : B) + h) :=
      (IsSelfAdjoint.smul (IsSelfAdjoint.all ‖h‖) (IsSelfAdjoint.one B)).add hh_sa
    have hsub_sa : IsSelfAdjoint (‖h‖ • (1 : B) - h) :=
      (IsSelfAdjoint.smul (IsSelfAdjoint.all ‖h‖) (IsSelfAdjoint.one B)).sub hh_sa
    have hnonneg_add : 0 ≤ ‖h‖ • (1 : B) + h := by
      rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (‖h‖ • (1 : B) + h) hadd_sa]
      intro r hr
      have hle : |r - ‖h‖| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ((hspec_add_iff r).mp hr)
      linarith [(abs_le.mp hle).1]
    have hnonneg_sub : 0 ≤ ‖h‖ • (1 : B) - h := by
      rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (‖h‖ • (1 : B) - h) hsub_sa]
      intro r hr
      have hle : |‖h‖ - r| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ((hspec_sub_iff r).mp hr)
      linarith [(abs_le.mp hle).2]
    have hspec_bound : ∃ φ ∈ stateSet B, ‖h‖ ≤ |(φ h).re| := by
      have : NormOneClass B := inferInstance
      rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum h hh_sa with hpos_spec | hneg_spec
      · obtain ⟨φ, hφ, hφeq⟩ := exists_state_map_eq_norm_of_nonneg hnonneg_add
        refine ⟨φ, hφ, ?_⟩
        have hmem2 : 2 * ‖h‖ ∈ spectrum ℝ (‖h‖ • (1 : B) + h) :=
          (hspec_add_iff (2 * ‖h‖)).mpr (by ring_nf; exact hpos_spec)
        have hnorm_ge : 2 * ‖h‖ ≤ ‖‖h‖ • (1 : B) + h‖ := by
          have := spectrum.norm_le_norm_of_mem hmem2
          rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
        have hval : (φ (‖h‖ • (1 : B) + h)).re = ‖h‖ + (φ h).re := by
          rw [map_add, show ‖h‖ • (1 : B) = (‖h‖ : ℂ) • (1 : B) by
            exact (Complex.coe_smul ‖h‖ (1 : B)).symm, map_smul, hφ.2]
          simp
        have hre : (φ (‖h‖ • (1 : B) + h)).re = ‖‖h‖ • (1 : B) + h‖ := by
          rw [hφeq]; simp
        exact (by linarith : ‖h‖ ≤ (φ h).re).trans (le_abs_self _)
      · obtain ⟨φ, hφ, hφeq⟩ := exists_state_map_eq_norm_of_nonneg hnonneg_sub
        refine ⟨φ, hφ, ?_⟩
        have hmem2 : 2 * ‖h‖ ∈ spectrum ℝ (‖h‖ • (1 : B) - h) :=
          (hspec_sub_iff (2 * ‖h‖)).mpr (by ring_nf; exact hneg_spec)
        have hnorm_ge : 2 * ‖h‖ ≤ ‖‖h‖ • (1 : B) - h‖ := by
          have := spectrum.norm_le_norm_of_mem hmem2
          rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
        have hval : (φ (‖h‖ • (1 : B) - h)).re = ‖h‖ - (φ h).re := by
          rw [map_sub, show ‖h‖ • (1 : B) = (‖h‖ : ℂ) • (1 : B) by
            exact (Complex.coe_smul ‖h‖ (1 : B)).symm, map_smul, hφ.2]
          simp
        have hre : (φ (‖h‖ • (1 : B) - h)).re = ‖‖h‖ • (1 : B) - h‖ := by
          rw [hφeq]; simp
        exact (by linarith : ‖h‖ ≤ -(φ h).re).trans (neg_le_abs _)
    obtain ⟨φ, hφ, hφ_ge⟩ := hspec_bound
    linarith [hst_bound φ hφ, hgh, hu_lt, hg_le]
  obtain ⟨⟨⟨s, t⟩, ⟨_, _⟩⟩, ⟨⟨hs, ht, _⟩, ⟨⟨φ₁, hφ₁, rfl⟩, ⟨φ₂, hφ₂, rfl⟩⟩⟩, heq⟩ := hg₀_mem
  refine ⟨scalePosFunctional (‖g‖ * s) (mul_nonneg hgn_pos.le hs) (toPositiveLinearMap hφ₁.1),
    scalePosFunctional (‖g‖ * t) (mul_nonneg hgn_pos.le ht) (toPositiveLinearMap hφ₂.1),
    fun b => ?_⟩
  have hb : (s : ℂ) * φ₁ b - (t : ℂ) * φ₂ b = ((‖g‖⁻¹ : ℝ) : ℂ) * g b :=
    congr_arg (fun χ : WeakDual ℂ B => χ b) heq
  have hmul := congr_arg (((‖g‖ : ℝ) : ℂ) * ·) hb
  have hcancel : ((‖g‖ : ℝ) : ℂ) * ((‖g‖⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hgn, Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, mul_sub] at hmul
  rw [← hmul]
  simp only [scalePosFunctional_apply, toPositiveLinearMap_apply, Complex.ofReal_mul, mul_assoc]

/-- **Jordan decomposition**: every continuous linear functional `f : B →L[ℂ] ℂ` on a unital
C*-algebra is a linear combination `φ₁ - φ₂ + i (φ₃ - φ₄)` of four positive linear functionals. -/
theorem exists_four_positive_decomposition {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (f : B →L[ℂ] ℂ) :
    ∃ φ₁ φ₂ φ₃ φ₄ : B →ₚ[ℂ] ℂ,
      ∀ b : B, f b = φ₁ b - φ₂ b + Complex.I * (φ₃ b - φ₄ b) := by
  let fR := rePartFunctional f
  let fI := rePartFunctional ((-Complex.I) • f)
  obtain ⟨φ₁, φ₂, h12⟩ := exists_two_positive_of_hermitian fR (rePartFunctional_star f)
  obtain ⟨φ₃, φ₄, h34⟩ := exists_two_positive_of_hermitian fI (rePartFunctional_star _)
  refine ⟨φ₁, φ₂, φ₃, φ₄, fun b => ?_⟩
  rw [← h12 b, ← h34 b]
  change f b = (2⁻¹ : ℂ) * (f b + star (f (star b))) +
    Complex.I * ((2⁻¹ : ℂ) * ((-Complex.I) * f b + star ((-Complex.I) * f (star b))))
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ring_nf
  rw [show Complex.I ^ 2 = -1 by rw [sq, hI2]]
  ring

end JordanDecomposition

section KernelIdeal

variable {B Q : Type*}
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

/-- The kernel of a unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q` as a closed two-sided `*`-ideal
(`NonUnitalStarSubalgebra ℂ B`). -/
def kerIdeal (π : B →⋆ₐ[ℂ] Q) : NonUnitalStarSubalgebra ℂ B where
  carrier := {b : B | π b = 0}
  mul_mem' ha hb := by
    change π (_ * _) = 0; rw [map_mul, ha, hb, mul_zero]
  add_mem' ha hb := by
    change π (_ + _) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero π
  smul_mem' c _ ha := by
    change π (c • _) = 0; rw [map_smul, ha, smul_zero]
  star_mem' ha := by
    change π (star _) = 0; rw [map_star, ha, star_zero]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder Q] [StarOrderedRing Q] in
@[simp]
theorem mem_kerIdeal (π : B →⋆ₐ[ℂ] Q) (b : B) : b ∈ kerIdeal π ↔ π b = 0 := Iff.rfl

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder Q] [StarOrderedRing Q] in
theorem kerIdeal_mul_left (π : B →⋆ₐ[ℂ] Q) (b : B) {j : B} (hj : j ∈ kerIdeal π) :
    b * j ∈ kerIdeal π := by
  rw [mem_kerIdeal, map_mul, hj, mul_zero]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder Q] [StarOrderedRing Q] in
theorem kerIdeal_mul_right (π : B →⋆ₐ[ℂ] Q) {j : B} (b : B) (hj : j ∈ kerIdeal π) :
    j * b ∈ kerIdeal π := by
  rw [mem_kerIdeal, map_mul, hj, zero_mul]

/-- `kerIdeal π` is norm-closed because every `*`-homomorphism between C*-algebras is
contractive. -/
instance isClosed_kerIdeal (π : B →⋆ₐ[ℂ] Q) : IsClosed (kerIdeal π : Set B) := by
  have hcont : Continuous π :=
    AddMonoidHomClass.continuous_of_bound π 1 fun b => by
      simpa [one_mul] using NonUnitalStarAlgHom.norm_apply_le (π.toNonUnitalStarAlgHom) b
  exact isClosed_singleton.preimage hcont

/-- Inherited `PartialOrder` on `kerIdeal π` from `B`. -/
instance instPartialOrderKerIdeal (π : B →⋆ₐ[ℂ] Q) : PartialOrder (kerIdeal π) :=
  Subtype.partialOrder _

/-- `kerIdeal π` is a `StarOrderedRing` under the order inherited from `B`: every nonnegative
element `x ∈ kerIdeal π` has its positive square root `cfc Real.sqrt x` in `kerIdeal π`. -/
instance instStarOrderedRingKerIdeal (π : B →⋆ₐ[ℂ] Q) : StarOrderedRing (kerIdeal π) :=
  StarOrderedRing.of_nonneg_iff
    (fun {x y} hxy z => add_le_add_right hxy z)
    fun x => by
      constructor
      · intro hx
        have hsqrt_mem : cfc Real.sqrt (x : B) ∈ kerIdeal π := by
          rw [mem_kerIdeal, π.map_cfc Real.sqrt (x : B),
            show π (x : B) = 0 from x.2]
          have h0 : cfc Real.sqrt (0 : Q) = cfc (fun _ : ℝ => (0 : ℝ)) (0 : Q) :=
            cfc_congr fun t ht => by
              rcases subsingleton_or_nontrivial Q with _ | _
              · simp at ht
              · have : t = 0 := by simpa [spectrum.zero_eq] using ht
                simp [this]
          rw [h0, cfc_const_zero]
        let s : kerIdeal π := ⟨cfc Real.sqrt (x : B), hsqrt_mem⟩
        have hs_sa : star s = s := by
          apply Subtype.ext
          change star (cfc Real.sqrt (x : B)) = cfc Real.sqrt (x : B)
          rw [← cfc_star]
          simp
        have hsq : star s * s = x := by
          apply Subtype.ext
          rw [hs_sa]
          change cfc Real.sqrt (x : B) * cfc Real.sqrt (x : B) = (x : B)
          rw [← cfc_mul Real.sqrt Real.sqrt (x : B)
            (Real.continuous_sqrt.continuousOn) (Real.continuous_sqrt.continuousOn)]
          have hx_B : (0 : B) ≤ (x : B) := hx
          have hspec_x := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (x : B) hx_B.isSelfAdjoint).mp hx_B
          have hcongr : cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) (x : B) =
              cfc (id : ℝ → ℝ) (x : B) :=
            cfc_congr fun t ht => Real.mul_self_sqrt (hspec_x t ht)
          rw [hcongr, cfc_id ℝ (x : B)]
        exact AddSubmonoid.subset_closure ⟨s, hsq⟩
      · intro hx
        induction hx using AddSubmonoid.closure_induction with
        | mem _ hmem =>
          obtain ⟨s, rfl⟩ := hmem
          exact star_mul_self_nonneg (s : B)
        | zero => exact le_rfl
        | add _ _ _ _ h1 h2 => exact add_nonneg h1 h2

end KernelIdeal

section QuasicentralApprox

variable {B Q : Type*}
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

/-- Weak convergence of commutators along the canonical approximate unit of `kerIdeal π`:
for every `f : B →L[ℂ] ℂ` and `b : B`, `f (u * b - b * u) → 0` along
`CStarAlgebra.approximateUnit (kerIdeal π)`. -/
theorem tendsto_commutator_approximateUnit (π : B →⋆ₐ[ℂ] Q)
    (f : B →L[ℂ] ℂ) (b : B) :
    Tendsto (fun u : kerIdeal π => f ((u : B) * b - b * (u : B)))
      (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 0) := by
  have hpos : ∀ (ω : B →ₚ[ℂ] ℂ),
      Tendsto (fun u : kerIdeal π => ω ((u : B) * b - b * (u : B)))
        (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 0) := by
    intro ω
    let ρ : B →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ω.gnsStarAlgHom
    let ξ : ω.GNS := gnsCyclicVector ω
    let gen : Set ω.GNS := {w | ∃ (j : kerIdeal π) (v : ω.GNS), w = ρ (j : B) v}
    let M : Submodule ℂ ω.GNS := (Submodule.span ℂ gen).topologicalClosure
    have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hM_inv : ∀ (a : B) (w : ω.GNS), w ∈ M → ρ a w ∈ M := by
      intro a
      have hsub : Submodule.span ℂ gen ≤ M.comap (ρ a).toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, v, rfl⟩
        change ρ a (ρ (j : B) v) ∈ M
        rw [show ρ a (ρ (j : B) v) = ρ (a * (j : B)) v by rw [map_mul]; rfl]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨⟨a * j.1, kerIdeal_mul_left π a j.2⟩, v, rfl⟩)
      intro w hw
      have hclosed : IsClosed (M.comap (ρ a).toLinearMap : Set ω.GNS) :=
        (Submodule.isClosed_topologicalClosure _).preimage (ρ a).continuous
      exact closure_minimal hsub hclosed hw
    have hM_orth_inv : ∀ (a : B) (w : ω.GNS), w ∈ Mᗮ → ρ a w ∈ Mᗮ := by
      intro a w hw m hm
      rw [show ⟪m, ρ a w⟫_ℂ = ⟪(ρ a).adjoint m, w⟫_ℂ from
        (ContinuousLinearMap.adjoint_inner_left (ρ a) w m).symm,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star ρ]
      exact hw _ (hM_inv (star a) m hm)
    let P : ω.GNS →L[ℂ] ω.GNS := M.starProjection
    have hP_comm : ∀ (a : B) (w : ω.GNS), P (ρ a w) = ρ a (P w) := by
      intro a w
      have hdecomp : w = P w + (w - P w) := (add_sub_cancel _ _).symm
      have hmem1 : ρ a (P w) ∈ M := hM_inv a (P w) (Submodule.starProjection_apply_mem M w)
      have hmem2 : ρ a (w - P w) ∈ Mᗮ :=
        hM_orth_inv a (w - P w) (Submodule.sub_starProjection_mem_orthogonal w)
      conv_lhs => rw [hdecomp, map_add]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem1,
        (Submodule.starProjection_apply_eq_zero_iff M).mpr hmem2, add_zero]
    have hAU := CStarAlgebra.increasingApproximateUnit (kerIdeal π)
    have htend_gen : ∀ (j : kerIdeal π) (v : ω.GNS),
        Tendsto (fun u : kerIdeal π => ρ (u : B) (ρ (j : B) v))
          (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 (ρ (j : B) v)) := by
      intro j v
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun u => ‖(u * j - j : kerIdeal π)‖ * ‖v‖)
        (fun _ => norm_nonneg _) (fun u => ?_) ?_
      · calc ‖ρ (u : B) (ρ (j : B) v) - ρ (j : B) v‖
            = ‖ρ ((u * j - j : kerIdeal π) : B) v‖ := by
              rw [show ((u * j - j : kerIdeal π) : B) = (u : B) * (j : B) - (j : B) from rfl,
                map_sub, map_mul]; rfl
          _ ≤ ‖ρ ((u * j - j : kerIdeal π) : B)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(u * j - j : kerIdeal π)‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (NonUnitalStarAlgHom.norm_apply_le ρ.toNonUnitalStarAlgHom _) (norm_nonneg _)
      · have hmul : Tendsto (fun u : kerIdeal π => u * j - j)
            (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 0) := by
          simpa using (hAU.tendsto_mul_right j).sub_const j
        simpa using hmul.norm.mul_const ‖v‖
    have htend_M : ∀ w ∈ M,
        Tendsto (fun u : kerIdeal π => ρ (u : B) w)
          (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 w) := by
      let Ssub : Submodule ℂ ω.GNS :=
        { carrier := {w | Tendsto (fun u : kerIdeal π => ρ (u : B) w)
            (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 w)}
          add_mem' := fun {x y} hx hy => by
            change Tendsto _ _ _; simpa only [map_add] using hx.add hy
          zero_mem' := by change Tendsto _ _ _; simp
          smul_mem' := fun c {x} hx => by
            change Tendsto _ _ _; simpa only [map_smul] using hx.const_smul c }
      have hspan_le : Submodule.span ℂ gen ≤ Ssub := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, v, rfl⟩
        exact htend_gen j v
      have hclosed_S : IsClosed (Ssub : Set ω.GNS) := by
        rw [isClosed_iff_clusterPt]
        intro w hw
        change Tendsto (fun u : kerIdeal π => ρ (u : B) w)
          (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 w)
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨y, hy_S, hy_ball⟩ :=
          Metric.mem_closure_iff.mp (mem_closure_iff_clusterPt.mpr hw) (ε / 3) (by positivity)
        have hdist_y : ‖w - y‖ < ε / 3 := by simpa [dist_eq_norm] using hy_ball
        have hev_norm : ∀ᶠ u : kerIdeal π in CStarAlgebra.approximateUnit (kerIdeal π), ‖u‖ ≤ 1 :=
          hAU.eventually_norm
        have hev_y : ∀ᶠ u : kerIdeal π in CStarAlgebra.approximateUnit (kerIdeal π),
            ‖ρ (u : B) y - y‖ < ε / 3 := by
          simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hy_S (ε / 3) (by positivity)
        filter_upwards [hev_norm, hev_y] with u hu hy
        rw [dist_eq_norm]
        have hρu : ‖ρ (u : B)‖ ≤ 1 :=
          (NonUnitalStarAlgHom.norm_apply_le ρ.toNonUnitalStarAlgHom (u : B)).trans hu
        calc ‖ρ (u : B) w - w‖
            = ‖ρ (u : B) (w - y) + (ρ (u : B) y - y) + (y - w)‖ := by
              rw [map_sub]; abel_nf
          _ ≤ ‖ρ (u : B) (w - y)‖ + ‖ρ (u : B) y - y‖ + ‖y - w‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ 1 * ‖w - y‖ + ‖ρ (u : B) y - y‖ + ‖w - y‖ := by
              rw [norm_sub_rev y w]
              exact add_le_add
                (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hρu (norm_nonneg _))) le_rfl)
                le_rfl
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      intro w hw
      exact closure_minimal hspan_le hclosed_S hw
    have htend_orth : ∀ w ∈ Mᗮ,
        Tendsto (fun u : kerIdeal π => ρ (u : B) w)
          (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 0) := by
      intro w hw
      have hzero : ∀ u : kerIdeal π, ρ (u : B) w = 0 := fun u => by
        refine ext_inner_left ℂ fun v => ?_
        rw [inner_zero_right,
          show ⟪v, ρ (u : B) w⟫_ℂ = ⟪(ρ (u : B)).adjoint v, w⟫_ℂ from
            (ContinuousLinearMap.adjoint_inner_left (ρ (u : B)) w v).symm,
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star ρ]
        exact hw _ (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨star u, v, rfl⟩))
      simp [hzero]
    have htend_P : ∀ w : ω.GNS,
        Tendsto (fun u : kerIdeal π => ρ (u : B) w)
          (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 (P w)) := by
      intro w
      have h1 := htend_M (P w) (Submodule.starProjection_apply_mem M w)
      have h2 := htend_orth (w - P w) (Submodule.sub_starProjection_mem_orthogonal w)
      have heq : (fun u : kerIdeal π => ρ (u : B) w) =
          fun u : kerIdeal π => ρ (u : B) (P w) + ρ (u : B) (w - P w) := funext fun u => by
        rw [← map_add, add_sub_cancel]
      rw [heq]
      simpa using h1.add h2
    have hlim_eq : ⟪ξ, P (ρ b ξ)⟫_ℂ - ⟪ρ (star b) ξ, P ξ⟫_ℂ = 0 := by
      rw [hP_comm b ξ,
        show ⟪ρ (star b) ξ, P ξ⟫_ℂ = ⟪ξ, ρ b (P ξ)⟫_ℂ by
          rw [map_star ρ, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]]
      exact sub_self _
    have htend1 : Tendsto (fun u : kerIdeal π => ⟪ξ, ρ (u : B) (ρ b ξ)⟫_ℂ)
        (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 ⟪ξ, P (ρ b ξ)⟫_ℂ) :=
      tendsto_const_nhds.inner (htend_P (ρ b ξ))
    have htend2 : Tendsto (fun u : kerIdeal π => ⟪ρ (star b) ξ, ρ (u : B) ξ⟫_ℂ)
        (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 ⟪ρ (star b) ξ, P ξ⟫_ℂ) :=
      tendsto_const_nhds.inner (htend_P ξ)
    have hfun : (fun u : kerIdeal π => ω ((u : B) * b - b * (u : B))) =
        fun u : kerIdeal π => ⟪ξ, ρ (u : B) (ρ b ξ)⟫_ℂ - ⟪ρ (star b) ξ, ρ (u : B) ξ⟫_ℂ :=
      funext fun u => by
        rw [← inner_gnsStarAlgHom_cyclicVector ω ((u : B) * b - b * (u : B)),
          map_sub, map_mul, map_mul, sub_apply, inner_sub_right]
        congr 1
        rw [show (ρ b * ρ (u : B)) ξ = ρ b (ρ (u : B) ξ) from rfl,
          show ⟪ρ (star b) ξ, ρ (u : B) ξ⟫_ℂ = ⟪ξ, ρ b (ρ (u : B) ξ)⟫_ℂ by
            rw [map_star ρ, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]]
    rw [hfun, ← hlim_eq]
    exact htend1.sub htend2
  obtain ⟨φ₁, φ₂, φ₃, φ₄, hdecomp⟩ := exists_four_positive_decomposition f
  have heq : (fun u : kerIdeal π => f ((u : B) * b - b * (u : B))) =
      fun u : kerIdeal π =>
        (φ₁ ((u : B) * b - b * (u : B)) - φ₂ ((u : B) * b - b * (u : B))) +
        Complex.I * (φ₃ ((u : B) * b - b * (u : B)) - φ₄ ((u : B) * b - b * (u : B))) :=
    funext fun u => hdecomp _
  rw [heq]
  simpa using ((hpos φ₁).sub (hpos φ₂)).add (((hpos φ₃).sub (hpos φ₄)).const_mul Complex.I)

/-- **Arveson's quasicentral approximate unit theorem** (Arveson 1977, Theorem 1; Brown–Ozawa
Theorem 1.5.8 / Appendix C): for any finite `F ⊆ B`, finite `FJ ⊆ kerIdeal π`, positive
`u₀ ∈ kerIdeal π`, and `ε > 0`, there exists `e ∈ kerIdeal π` with `u₀ ≤ e`, `0 ≤ e`, `‖e‖ ≤ 1`,
`‖e * j - j‖ < ε` and `‖j * e - j‖ < ε` for all `j ∈ FJ`, and `‖e * b - b * e‖ < ε` for all
`b ∈ F`. -/
theorem exists_quasicentral_approx (π : B →⋆ₐ[ℂ] Q)
    (F : Finset B) (FJ : Finset (kerIdeal π))
    {u₀ : kerIdeal π} (hu₀ : 0 ≤ u₀) (hu₀_norm : ‖u₀‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : kerIdeal π, u₀ ≤ e ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 ∧
      (∀ j ∈ FJ, ‖(e : B) * (j : B) - (j : B)‖ < ε) ∧
      (∀ j ∈ FJ, ‖(j : B) * (e : B) - (j : B)‖ < ε) ∧
      (∀ b ∈ F, ‖(e : B) * b - b * (e : B)‖ < ε) := by
  have hAU := CStarAlgebra.increasingApproximateUnit (kerIdeal π)
  have hmem_u₀ : {u : kerIdeal π | u₀ ≤ u} ∩ Metric.closedBall 0 1 ∈
      CStarAlgebra.approximateUnit (kerIdeal π) :=
    (CStarAlgebra.hasBasis_approximateUnit (kerIdeal π)).mem_of_mem ⟨hu₀, hu₀_norm⟩
  have hmem_FJ_L : {u : kerIdeal π | ∀ j ∈ FJ, ‖(u : B) * (j : B) - (j : B)‖ < ε} ∈
      CStarAlgebra.approximateUnit (kerIdeal π) := by
    change ∀ᶠ u : kerIdeal π in CStarAlgebra.approximateUnit (kerIdeal π),
      ∀ j ∈ FJ, ‖(u : B) * (j : B) - (j : B)‖ < ε
    rw [Filter.eventually_all_finset]
    intro j _
    exact (Metric.tendsto_nhds.mp (hAU.tendsto_mul_right j) ε hε).mono fun u hu => by
      simpa [dist_eq_norm] using hu
  have hmem_FJ_R : {u : kerIdeal π | ∀ j ∈ FJ, ‖(j : B) * (u : B) - (j : B)‖ < ε} ∈
      CStarAlgebra.approximateUnit (kerIdeal π) := by
    change ∀ᶠ u : kerIdeal π in CStarAlgebra.approximateUnit (kerIdeal π),
      ∀ j ∈ FJ, ‖(j : B) * (u : B) - (j : B)‖ < ε
    rw [Filter.eventually_all_finset]
    intro j _
    exact (Metric.tendsto_nhds.mp (hAU.tendsto_mul_left j) ε hε).mono fun u hu => by
      simpa [dist_eq_norm] using hu
  have hS_mem := Filter.inter_mem hmem_u₀ (Filter.inter_mem hmem_FJ_L hmem_FJ_R)
  obtain ⟨w, hw, hw_sub⟩ := (CStarAlgebra.hasBasis_approximateUnit (kerIdeal π)).mem_iff.mp hS_mem
  let S : Set (kerIdeal π) := {u : kerIdeal π | w ≤ u} ∩ Metric.closedBall 0 1
  have hS_in_AU : S ∈ CStarAlgebra.approximateUnit (kerIdeal π) :=
    (CStarAlgebra.hasBasis_approximateUnit (kerIdeal π)).mem_of_mem hw
  have hS_conv : Convex ℝ S := by
    intro u hu v hv α β hα hβ hαβ
    refine ⟨?_, ?_⟩
    · change w ≤ α • u + β • v
      calc w = α • w + β • w := by rw [← add_smul, hαβ, one_smul]
        _ ≤ α • u + β • v :=
          add_le_add (smul_le_smul_of_nonneg_left hu.1 hα) (smul_le_smul_of_nonneg_left hv.1 hβ)
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
      have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
      calc ‖α • u + β • v‖ ≤ ‖α • u‖ + ‖β • v‖ := norm_add_le _ _
        _ = α * ‖u‖ + β * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * 1 + β * 1 := by nlinarith
        _ = 1 := by linarith
  let comm : kerIdeal π →ₗ[ℝ] (F → B) :=
    { toFun := fun u b => (u : B) * b.1 - b.1 * (u : B)
      map_add' := fun u v => by
        ext b
        change ((u : B) + (v : B)) * b.1 - b.1 * ((u : B) + (v : B)) =
          ((u : B) * b.1 - b.1 * (u : B)) + ((v : B) * b.1 - b.1 * (v : B))
        noncomm_ring
      map_smul' := fun r u => by
        ext b
        change (r • (u : B)) * b.1 - b.1 * (r • (u : B)) =
          r • ((u : B) * b.1 - b.1 * (u : B))
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub] }
  let C : Set (F → B) := comm '' S
  have hC_conv : Convex ℝ C := hS_conv.linear_image comm
  have h0_cl : (0 : F → B) ∈ closure C := by
    by_contra hnot
    obtain ⟨L, r, hL0, hLr⟩ :=
      geometric_hahn_banach_point_closed hC_conv.closure isClosed_closure hnot
    have hr_pos : 0 < r := by simpa using hL0
    have hL_tend : Tendsto (fun u : kerIdeal π => L (comm u))
        (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 0) := by
      classical
      let emb : F → B →L[ℝ] (F → B) := fun b =>
        LinearMap.mkContinuous
          { toFun := fun y => (Pi.single b y : F → B)
            map_add' := fun y₁ y₂ => by
              ext c; by_cases hcb : c = b <;> simp [hcb]
            map_smul' := fun r y => by
              ext c; by_cases hcb : c = b <;> simp [hcb] }
          1 fun y => by
            change ‖(Pi.single b y : F → B)‖ ≤ 1 * ‖y‖
            rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
            intro c; by_cases hcb : c = b <;> simp [hcb]
      have hdecomp : ∀ x : F → B, L x = ∑ b : F, (L.comp (emb b)) (x b) := by
        intro x
        have hx : x = ∑ b : F, Pi.single b (x b) := by
          ext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
          · simp
          · intro c _ hcb; simp [Pi.single_eq_of_ne hcb.symm]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        conv_lhs => rw [hx]
        rw [map_sum]
        rfl
      have hterm : ∀ b : F,
          Tendsto (fun u : kerIdeal π => (L.comp (emb b)) (comm u b))
            (CStarAlgebra.approximateUnit (kerIdeal π)) (𝓝 0) := fun b => by
        let lR : B →L[ℝ] ℝ := L.comp (emb b)
        let lC : B →L[ℂ] ℂ := StrongDual.extendRCLike (𝕜 := ℂ) lR
        have hre : ∀ y : B, (lC y).re = lR y := fun y => by
          simp [lC, StrongDual.extendRCLike_apply]
        have htend := tendsto_commutator_approximateUnit π lC b.1
        have := Complex.continuous_re.continuousAt.tendsto.comp htend
        simpa [Function.comp_def, hre, comm, lR, map_sub] using this
      have hsum := tendsto_finsetSum Finset.univ fun b _ => hterm b
      simpa only [Finset.sum_const_zero, hdecomp] using hsum
    have hev_lt : ∀ᶠ u : kerIdeal π in CStarAlgebra.approximateUnit (kerIdeal π), L (comm u) < r :=
      hL_tend.eventually (Iio_mem_nhds hr_pos)
    obtain ⟨u, huS, hult⟩ := Filter.Eventually.exists (Filter.inter_mem hS_in_AU hev_lt)
    have hlt : L (comm u) < r := hult
    have hgt : r < L (comm u) := hLr (comm u) (subset_closure ⟨u, huS, rfl⟩)
    linarith
  obtain ⟨x, hxC, hx_dist⟩ := Metric.mem_closure_iff.mp h0_cl ε hε
  obtain ⟨e, heS, rfl⟩ := hxC
  have he_prop := hw_sub heS
  refine ⟨e, he_prop.1.1, hu₀.trans he_prop.1.1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using heS.2,
    he_prop.2.1, he_prop.2.2, fun b hb => ?_⟩
  rw [dist_zero_left] at hx_dist
  exact (norm_le_pi_norm (comm e) ⟨b, hb⟩).trans_lt hx_dist

/-- Uniform polynomial-approximation commutator estimate for `cfc g e` when `0 ≤ e ≤ 1` and
`g` is continuous on `[0, 1]`. -/
theorem cfc_commutator_lt (b : B) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : B, 0 ≤ e → ‖e‖ ≤ 1 → ‖e * b - b * e‖ < δ →
      ‖cfc g e * b - b * cfc g e‖ < ε := by
  have hBpos : 0 < ‖b‖ + 1 := by positivity
  let η : ℝ := ε / (3 * (‖b‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg η hη
  let C : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * (k : ℝ)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg k)
  let δ : ℝ := ε / (3 * (1 + C))
  refine ⟨δ, by positivity, fun e he0 he1 hcomm => ?_⟩
  rcases subsingleton_or_nontrivial B with _ | _
  · rw [Subsingleton.elim (cfc g e * b - b * cfc g e) 0, norm_zero]
    exact hε
  have hspec : spectrum ℝ e ⊆ Set.Icc 0 1 := fun t ht =>
    ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) e he0.isSelfAdjoint).mp he0 t ht,
      (le_abs_self t).trans <| by
        simpa [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem ht).trans he1⟩
  have hpow_comm : ∀ k : ℕ, ‖e ^ k * b - b * e ^ k‖ ≤ (k : ℝ) * ‖e * b - b * e‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : e ^ (k + 1) * b - b * e ^ (k + 1) =
          e * (e ^ k * b - b * e ^ k) + (e * b - b * e) * e ^ k := by
        rw [pow_succ', mul_assoc, mul_sub, sub_mul, mul_assoc, mul_assoc]
        abel
      have hek : ‖e ^ k‖ ≤ 1 := by
        calc ‖e ^ k‖ ≤ ‖e‖ ^ k := norm_pow_le e k
          _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg e) he1 k
          _ = 1 := one_pow k
      rw [hsplit]
      calc ‖e * (e ^ k * b - b * e ^ k) + (e * b - b * e) * e ^ k‖
          ≤ ‖e * (e ^ k * b - b * e ^ k)‖ + ‖(e * b - b * e) * e ^ k‖ := norm_add_le _ _
        _ ≤ ‖e‖ * ‖e ^ k * b - b * e ^ k‖ + ‖e * b - b * e‖ * ‖e ^ k‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ 1 * ((k : ℝ) * ‖e * b - b * e‖) + ‖e * b - b * e‖ * 1 :=
            add_le_add
              (mul_le_mul he1 ih (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left hek (norm_nonneg _))
        _ = ((k + 1 : ℕ) : ℝ) * ‖e * b - b * e‖ := by push_cast; ring
  have hpoly_eq : cfc p.eval e = Polynomial.aeval e p := cfc_polynomial p e he0.isSelfAdjoint
  have hpoly_comm : ‖cfc p.eval e * b - b * cfc p.eval e‖ ≤ C * ‖e * b - b * e‖ := by
    rw [hpoly_eq, Polynomial.aeval_eq_sum_range]
    have hrew : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • e ^ k) * b -
        b * (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • e ^ k) =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (e ^ k * b - b * e ^ k) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [hrew]
    calc ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (e ^ k * b - b * e ^ k)‖
        ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k • (e ^ k * b - b * e ^ k)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * ‖e ^ k * b - b * e ^ k‖ :=
          Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * ((k : ℝ) * ‖e * b - b * e‖) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpow_comm k) (abs_nonneg _)
      _ = C * ‖e * b - b * e‖ := by
          dsimp only [C]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
  have hdiff_norm : ‖cfc g e - cfc p.eval e‖ ≤ η := by
    rw [← cfc_sub (f := g) (g := p.eval) (a := e)
      (hg.mono hspec) (p.continuous.continuousOn)]
    refine norm_cfc_le hη.le fun t ht => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t (hspec ht)).le
  have htri : cfc g e * b - b * cfc g e =
      (cfc g e - cfc p.eval e) * b - b * (cfc g e - cfc p.eval e) +
      (cfc p.eval e * b - b * cfc p.eval e) := by noncomm_ring
  have h1 : ‖(cfc g e - cfc p.eval e) * b - b * (cfc g e - cfc p.eval e)‖ ≤ 2 * η * ‖b‖ := by
    calc ‖(cfc g e - cfc p.eval e) * b - b * (cfc g e - cfc p.eval e)‖
        ≤ ‖(cfc g e - cfc p.eval e) * b‖ + ‖b * (cfc g e - cfc p.eval e)‖ := norm_sub_le _ _
      _ ≤ ‖cfc g e - cfc p.eval e‖ * ‖b‖ + ‖b‖ * ‖cfc g e - cfc p.eval e‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ η * ‖b‖ + ‖b‖ * η :=
          add_le_add (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg b))
            (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg b))
      _ = 2 * η * ‖b‖ := by ring
  have h2 : 2 * η * ‖b‖ < 2 * ε / 3 := by
    dsimp only [η]
    have hlt : ‖b‖ < ‖b‖ + 1 := by linarith
    have : 2 * (ε / (3 * (‖b‖ + 1))) * ‖b‖ < 2 * (ε / (3 * (‖b‖ + 1))) * (‖b‖ + 1) := by
      gcongr
    have heq : 2 * (ε / (3 * (‖b‖ + 1))) * (‖b‖ + 1) = 2 * ε / 3 := by field_simp
    linarith
  have h3 : C * ‖e * b - b * e‖ < ε / 3 := by
    calc C * ‖e * b - b * e‖
        ≤ C * δ := mul_le_mul_of_nonneg_left hcomm.le hC_nn
      _ < (1 + C) * δ := by
          have : 0 < δ := by positivity
          nlinarith
      _ = ε / 3 := by dsimp only [δ]; field_simp
  rw [htri]
  calc ‖(cfc g e - cfc p.eval e) * b - b * (cfc g e - cfc p.eval e) +
          (cfc p.eval e * b - b * cfc p.eval e)‖
      ≤ ‖(cfc g e - cfc p.eval e) * b - b * (cfc g e - cfc p.eval e)‖ +
        ‖cfc p.eval e * b - b * cfc p.eval e‖ := norm_add_le _ _
    _ ≤ 2 * η * ‖b‖ + C * ‖e * b - b * e‖ := add_le_add h1 hpoly_comm
    _ < 2 * ε / 3 + ε / 3 := add_lt_add h2 h3
    _ = ε := by ring

/-- Quotient-norm bound along an approximate unit of `kerIdeal π`: for any `x : B` and `δ > 0`,
there exist `j₀ ∈ kerIdeal π` and `η > 0` such that
`‖(1 - e)^{1/2} x (1 - e)^{1/2}‖ ≤ ‖π x‖ + δ` for every positive contraction `e ∈ kerIdeal π`
with `‖(1 - e) * j₀‖ < η`. -/
theorem norm_sqrt_one_sub_mul_le (π : B →⋆ₐ[ℂ] Q) (x : B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j₀ : kerIdeal π) (η : ℝ), 0 < η ∧
      ∀ e : kerIdeal π, 0 ≤ e → ‖e‖ ≤ 1 → ‖((1 : B) - (e : B)) * (j₀ : B)‖ < η →
        ‖cfc (fun t : ℝ => Real.sqrt (1 - t)) (e : B) * x *
          cfc (fun t : ℝ => Real.sqrt (1 - t)) (e : B)‖ ≤ ‖π x‖ + δ := by
  let a : B := star x * x
  have ha0 : 0 ≤ a := star_mul_self_nonneg x
  let M : ℝ := ‖π x‖ ^ 2
  have hM_nn : 0 ≤ M := sq_nonneg _
  let g : ℝ → ℝ := fun t => Real.sqrt (max 0 (t - M))
  have hg_cont : Continuous g := by fun_prop
  rcases subsingleton_or_nontrivial B with _ | _
  · refine ⟨0, 1, one_pos, fun e _ _ _ => ?_⟩
    rw [Subsingleton.elim
      (cfc (fun t : ℝ => Real.sqrt (1 - t)) (e : B) * x *
        cfc (fun t : ℝ => Real.sqrt (1 - t)) (e : B)) 0, norm_zero]
    positivity
  have hj_mem : cfc g a ∈ kerIdeal π := by
    rw [mem_kerIdeal, π.map_cfc g a (ha := ha0.isSelfAdjoint)
      (hφa := by rw [show a = star x * x from rfl, map_mul, map_star]; exact IsSelfAdjoint.star_mul_self _)]
    rcases subsingleton_or_nontrivial Q with _ | _
    · exact Subsingleton.elim _ _
    have hπa_norm : ‖π a‖ = M := by
      dsimp only [a, M]
      rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq]
    have hcongr : cfc g (π a) = cfc (fun _ : ℝ => (0 : ℝ)) (π a) :=
      cfc_congr fun t ht => by
        have ht_le : t ≤ M :=
          (le_abs_self t).trans <| by
            rw [← Real.norm_eq_abs]
            exact (spectrum.norm_le_norm_of_mem ht).trans hπa_norm.le
        simp [g, max_eq_left (sub_nonpos.mpr ht_le)]
    rw [hcongr, cfc_const_zero]
  let j₀ : kerIdeal π := ⟨cfc g a, hj_mem⟩
  have hj₀_sa : star (j₀ : B) = (j₀ : B) := by
    change star (cfc g a) = cfc g a; rw [← cfc_star]; simp
  let η : ℝ := δ ^ 2 / (1 + ‖(j₀ : B)‖)
  refine ⟨j₀, η, by positivity, fun e he0 he1 hej => ?_⟩
  let f1 : ℝ → ℝ := fun t => Real.sqrt (1 - t)
  have hf1_cont : Continuous f1 := by fun_prop
  let s : B := cfc f1 (e : B)
  have hspec_e : spectrum ℝ (e : B) ⊆ Set.Icc 0 1 := fun t ht =>
    ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (e : B)).mp he0 t ht,
      (le_abs_self t).trans <| by
        simpa [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem ht).trans he1⟩
  have hs_sa : star s = s := by
    change star (cfc f1 (e : B)) = cfc f1 (e : B); rw [← cfc_star]; simp
  have hs_sq : s * s = 1 - (e : B) := by
    dsimp only [s]
    rw [← cfc_mul f1 f1 (e : B) hf1_cont.continuousOn hf1_cont.continuousOn]
    have hcongr : cfc (fun t : ℝ => f1 t * f1 t) (e : B) =
        cfc (fun t : ℝ => 1 - t) (e : B) :=
      cfc_congr fun t ht => Real.mul_self_sqrt (sub_nonneg.mpr (hspec_e ht).2)
    have hsub : cfc (fun t : ℝ => 1 - t) (e : B) =
        cfc (fun _ : ℝ => (1 : ℝ)) (e : B) - cfc (fun t : ℝ => t) (e : B) :=
      cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) (e : B)
        continuousOn_const continuousOn_id
    have he_sa : IsSelfAdjoint (e : B) := (show (0 : B) ≤ (e : B) from he0).isSelfAdjoint
    rw [hcongr, hsub, cfc_const_one ℝ (e : B) (ha := he_sa), cfc_id' ℝ (e : B) (ha := he_sa)]
  have ha_le : a ≤ M • (1 : B) + (j₀ : B) * (j₀ : B) := by
    rw [← sub_nonneg]
    have hj_sq : (j₀ : B) * (j₀ : B) = cfc (fun t : ℝ => max 0 (t - M)) a := by
      change cfc g a * cfc g a = _
      rw [← cfc_mul g g a hg_cont.continuousOn hg_cont.continuousOn]
      exact cfc_congr fun t _ => Real.mul_self_sqrt (le_max_left 0 _)
    have hM_cfc : M • (1 : B) = cfc (fun _ : ℝ => M) a := by
      rw [cfc_const M a ha0.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    have hadd_cfc : cfc (fun _ : ℝ => M) a + cfc (fun t : ℝ => max 0 (t - M)) a =
        cfc (fun t : ℝ => M + max 0 (t - M)) a :=
      (cfc_add (R := ℝ) (a := a) (fun _ : ℝ => M) (fun t : ℝ => max 0 (t - M))
        continuousOn_const (by fun_prop)).symm
    have hsub_cfc : cfc (fun t : ℝ => M + max 0 (t - M)) a - cfc (fun t : ℝ => t) a =
        cfc (fun t : ℝ => M + max 0 (t - M) - t) a :=
      (cfc_sub (R := ℝ) (a := a) (fun t : ℝ => M + max 0 (t - M)) (fun t : ℝ => t)
        (by fun_prop) continuousOn_id).symm
    rw [hj_sq, hM_cfc, hadd_cfc,
      show cfc (fun t : ℝ => M + max 0 (t - M)) a - a =
        cfc (fun t : ℝ => M + max 0 (t - M)) a - cfc (fun t : ℝ => t) a by
          rw [cfc_id' ℝ a (ha := ha0.isSelfAdjoint)],
      hsub_cfc]
    refine cfc_nonneg fun t _ => ?_
    have : t - M ≤ max 0 (t - M) := le_max_right 0 _
    linarith
  have hstep1 : star (s * x * s) * (s * x * s) ≤ s * a * s := by
    rw [← sub_nonneg]
    obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he0
    have heq : s * a * s - star (s * x * s) * (s * x * s) =
        star (c * x * s) * (c * x * s) := by
      simp only [a, star_mul, hs_sa, mul_assoc]
      calc s * (star x * (x * s)) - s * (star x * (s * (s * (x * s))))
          = s * (star x * (x * s)) - s * (star x * ((1 - (e : B)) * (x * s))) := by
            rw [← mul_assoc s s, hs_sq]
        _ = s * (star x * ((e : B) * (x * s))) := by noncomm_ring
        _ = s * (star x * (star c * (c * (x * s)))) := by
          rw [hc]
          exact congrArg (fun t => s * (star x * t)) (mul_assoc _ _ _)
    rw [heq]
    exact star_mul_self_nonneg _
  have hstep2 : s * a * s ≤ M • (1 : B) + s * ((j₀ : B) * (j₀ : B)) * s := by
    have hconj : s * a * s ≤ s * (M • (1 : B) + (j₀ : B) * (j₀ : B)) * s := by
      rw [← sub_nonneg]
      obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr ha_le)
      have heq : s * (M • (1 : B) + (j₀ : B) * (j₀ : B)) * s - s * a * s =
          star (d * s) * (d * s) := by
        rw [← sub_mul, ← mul_sub, hd, star_mul, hs_sa]
        noncomm_ring
      rw [heq]
      exact star_mul_self_nonneg _
    have hMss : s * (M • (1 : B)) * s ≤ M • (1 : B) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hs_sq]
      rw [← sub_nonneg, ← smul_sub, sub_sub_cancel]
      exact smul_nonneg hM_nn he0
    calc s * a * s ≤ s * (M • (1 : B) + (j₀ : B) * (j₀ : B)) * s := hconj
      _ = s * (M • (1 : B)) * s + s * ((j₀ : B) * (j₀ : B)) * s := by
          rw [mul_add, add_mul]
      _ ≤ M • (1 : B) + s * ((j₀ : B) * (j₀ : B)) * s := add_le_add hMss le_rfl
  have hsq_bound : ‖s * x * s‖ ^ 2 ≤ M + ‖(j₀ : B)‖ * ‖((1 : B) - (e : B)) * (j₀ : B)‖ := by
    have hnorm_le : ‖star (s * x * s) * (s * x * s)‖ ≤
        ‖M • (1 : B) + s * ((j₀ : B) * (j₀ : B)) * s‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (hstep1.trans hstep2) (star_mul_self_nonneg _)
    have hnorm_j : ‖s * ((j₀ : B) * (j₀ : B)) * s‖ ≤
        ‖(j₀ : B)‖ * ‖((1 : B) - (e : B)) * (j₀ : B)‖ := by
      have heq1 : s * ((j₀ : B) * (j₀ : B)) * s = star ((j₀ : B) * s) * ((j₀ : B) * s) := by
        rw [star_mul, hs_sa, hj₀_sa]; noncomm_ring
      have heq2 : ((j₀ : B) * s) * star ((j₀ : B) * s) =
          (j₀ : B) * (((1 : B) - (e : B)) * (j₀ : B)) := by
        rw [star_mul, hs_sa, hj₀_sa, ← hs_sq]; noncomm_ring
      calc ‖s * ((j₀ : B) * (j₀ : B)) * s‖
          = ‖star ((j₀ : B) * s) * ((j₀ : B) * s)‖ := by rw [heq1]
        _ = ‖(j₀ : B) * s‖ * ‖(j₀ : B) * s‖ := CStarRing.norm_star_mul_self
        _ = ‖((j₀ : B) * s) * star ((j₀ : B) * s)‖ := CStarRing.norm_self_mul_star.symm
        _ = ‖(j₀ : B) * (((1 : B) - (e : B)) * (j₀ : B))‖ := by rw [heq2]
        _ ≤ ‖(j₀ : B)‖ * ‖((1 : B) - (e : B)) * (j₀ : B)‖ := norm_mul_le _ _
    have hM1 : ‖M • (1 : B)‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg hM_nn]
      have h1 : ‖(1 : B)‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial B with _ | _
        · rw [Subsingleton.elim (1 : B) 0, norm_zero]; norm_num
        · exact norm_one.le
      nlinarith
    calc ‖s * x * s‖ ^ 2
        = ‖star (s * x * s) * (s * x * s)‖ := by
          rw [CStarRing.norm_star_mul_self, sq]
      _ ≤ ‖M • (1 : B) + s * ((j₀ : B) * (j₀ : B)) * s‖ := hnorm_le
      _ ≤ ‖M • (1 : B)‖ + ‖s * ((j₀ : B) * (j₀ : B)) * s‖ := norm_add_le _ _
      _ ≤ M + ‖(j₀ : B)‖ * ‖((1 : B) - (e : B)) * (j₀ : B)‖ := add_le_add hM1 hnorm_j
  have hsmall : ‖(j₀ : B)‖ * ‖((1 : B) - (e : B)) * (j₀ : B)‖ ≤ δ ^ 2 := by
    calc ‖(j₀ : B)‖ * ‖((1 : B) - (e : B)) * (j₀ : B)‖
        ≤ ‖(j₀ : B)‖ * η := mul_le_mul_of_nonneg_left hej.le (norm_nonneg _)
      _ ≤ (1 + ‖(j₀ : B)‖) * η := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ ^ 2 := by dsimp only [η]; field_simp
  have hfinal_sq : ‖s * x * s‖ ^ 2 ≤ (‖π x‖ + δ) ^ 2 := by
    dsimp only [M] at hsq_bound
    have hprod : 0 ≤ ‖π x‖ * δ := mul_nonneg (norm_nonneg _) hδ.le
    nlinarith
  nlinarith [norm_nonneg (s * x * s), norm_nonneg (π x)]

end QuasicentralApprox

end TruthMines.Core.OperatorTheory.OperatorAlgebras.Nuclearity
