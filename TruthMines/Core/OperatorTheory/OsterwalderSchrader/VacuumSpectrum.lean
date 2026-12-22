module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DenseSpectrum

/-!
# The vacuum restriction and connected transfer correlations

Orthogonal projection is used only to define a canonical continuous endomorphism
of the complement. If the original positive transfer fixes the vacuum, it preserves
the complement, so the compression really is a restriction, not a different dynamics.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vacuumRestriction_apply_coe (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (Ω : H) (hΩ : T Ω = Ω) (x : vacuumOrthogonal Ω) :
    ((vacuumRestriction T Ω x : vacuumOrthogonal Ω) : H) = T (x : H) := by
  change (vacuumOrthogonal Ω).starProjection (T (x : H)) = _
  apply (vacuumOrthogonal Ω).starProjection_eq_self_iff.mpr
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  calc
    _ = inner ℂ (T Ω) (x : H) := (hT.isSymmetric Ω (x : H)).symm
    _ = _ := by rw [hΩ]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property

theorem vacuumRestriction_pow_coe (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (Ω : H) (hΩ : T Ω = Ω) (n : ℕ) (x : vacuumOrthogonal Ω) :
    ((((vacuumRestriction T Ω)^n) x : vacuumOrthogonal Ω) : H) = (T^n) (x : H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change ((vacuumRestriction T Ω _ : vacuumOrthogonal Ω) : H) = T ((T^n) (x : H))
    rw [vacuumRestriction_apply_coe T hT Ω hΩ]
    exact congrArg T ih

omit [CompleteSpace H] in
theorem coe_centered (Ω : H) (hΩ : ‖Ω‖ = 1) (y : H) :
    (((vacuumOrthogonal Ω).orthogonalProjectionOnto y : vacuumOrthogonal Ω) : H) =
      y - (inner ℂ Ω y) • Ω := by
  change (Submodule.span ℂ {Ω})ᗮ.starProjection y = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℂ hΩ]

omit [CompleteSpace H] in
theorem pow_apply_vacuum (T : H →L[ℂ] H) (Ω : H) (hΩ : T Ω = Ω) (n : ℕ) :
    (T^n) Ω = Ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ']; change T ((T^n) Ω) = Ω; rw [ih, hΩ]

/-- Matrix coefficients of the operator restricted to Ω-perp are precisely connected
coefficients of the original dynamics. The identity also covers zero separation. -/
theorem centered_coefficient (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (Ω : H)
    (hn : ‖Ω‖ = 1) (hΩ : T Ω = Ω) (x y : H) (n : ℕ) :
    inner ℂ ((vacuumOrthogonal Ω).orthogonalProjectionOnto x)
      (((vacuumRestriction T Ω)^n) ((vacuumOrthogonal Ω).orthogonalProjectionOnto y)) =
      inner ℂ x ((T^n) y) - star (inner ℂ Ω x) * inner ℂ Ω y := by
  rw [(vacuumOrthogonal Ω).inner_orthogonalProjectionOnto_eq_of_mem_right,
    vacuumRestriction_pow_coe T hT Ω hΩ, coe_centered Ω hn, map_sub, map_smul,
    pow_apply_vacuum T Ω hΩ, inner_sub_right, inner_smul_right]
  have hxy : inner ℂ x Ω = star (inner ℂ Ω x) := (inner_conj_symm x Ω).symm
  rw [hxy, mul_comm]

/-- Testing all the connected autocorrelations of a dense family is exactly equivalent
to the spectral interval of the dynamical restriction. The constants may vary with the
test vector; no boundedness or cyclic-vector hypothesis is imposed on the family. -/
theorem vacuum_spectrum_iff_connected_decay (T : H →L[ℂ] H) (hT : T.IsPositive)
    (Ω : H) (hΩ : T Ω = Ω) (hn : ‖Ω‖ = 1) {ι : Type*} (q : ι → H) (hq : DenseRange q)
    {r : ℝ} (hr : 0 < r) :
    VacuumSpectralDecayCriterion T Ω q r := by
  unfold VacuumSpectralDecayCriterion
  let K := vacuumOrthogonal Ω
  have hs : Function.Surjective K.orthogonalProjectionOnto := fun y =>
    ⟨(y : H), K.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hd := hs.denseRange.comp hq K.orthogonalProjectionOnto.continuous
  have he := dense_spectral_criterion (vacuumRestriction T Ω)
    (hT.orthogonalProjectionOnto_comp K) (K.orthogonalProjectionOnto ∘ q) hd hr
  change DenseSpectralCriterion (vacuumRestriction T Ω)
    ((vacuumOrthogonal Ω).orthogonalProjectionOnto ∘ q) r at he
  simpa only [DenseSpectralCriterion, Function.comp_apply,
    centered_coefficient T hT.isSelfAdjoint Ω hn hΩ] using he

/-- Equivalent mixed-channel formulation. Testing every diagonal is already sufficient;
the operator bound then controls each pair by the product of the centered norms. -/
theorem vacuum_spectrum_iff_mixed_connected_decay (T : H →L[ℂ] H) (hT : T.IsPositive)
    (Ω : H) (hΩ : T Ω = Ω) (hn : ‖Ω‖ = 1) {ι : Type*} (q : ι → H) (hq : DenseRange q)
    {r : ℝ} (hr : 0 < r) :
    spectrum ℝ (vacuumRestriction T Ω) ⊆ Set.Icc 0 r ↔
      ∀ i j : ι, ∃ C : ℝ, ∀ n : ℕ,
        ‖inner ℂ (q i) ((T^n) (q j)) - star (inner ℂ Ω (q i)) * inner ℂ Ω (q j)‖ ≤ C * r^n := by
  constructor
  · intro h i j
    let K := vacuumOrthogonal Ω
    let xi := K.orthogonalProjectionOnto (q i)
    let xj := K.orthogonalProjectionOnto (q j)
    have hR := (real_spectrum_subset_iff_norm_le (vacuumRestriction T Ω)
      (hT.orthogonalProjectionOnto_comp K) hr.le).mp h
    refine ⟨‖xi‖ * ‖xj‖, fun n => ?_⟩
    exact (congrArg norm (centered_coefficient T hT.isSelfAdjoint Ω hn hΩ (q i) (q j) n)).symm.le.trans
      (coefficient_le_of_opNorm_le _ hR xi xj n)
  · intro h
    exact (vacuum_spectrum_iff_connected_decay T hT Ω hΩ hn q hq hr).mpr fun i => h i i

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
