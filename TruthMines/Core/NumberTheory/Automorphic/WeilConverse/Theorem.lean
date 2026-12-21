module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.AllCusps

/-! # Weil's arbitrary-level primitive-twist converse theorem (entire holomorphic case) -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter Function Set CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Topology Pointwise Manifold Real
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

private def modular_fourier {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    (ha0 : a 0=0) (ha : PolynomialGrowth a) (h : HasNebentypus χ k (fourier a)) :
    ModularForm (Gamma1 N) (k : ℤ) where
  toSlashInvariantForm := invariant_of_nebentypus h
  holo' := mdiff_fourier ha
  bdd_at_cusps' {c} hc := by
    have hc' : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc').mpr fun γ _ => ?_
    obtain ⟨w,hw,hp⟩ := translated_period (invariant_of_nebentypus h) γ
    let A := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
    exact bounded_periodic_slash ha0 ha k A hw hp

private def cusp_of_zero_slashes {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (h : ∀ γ : SL(2,ℤ), IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] γ)) : CuspForm (Gamma1 N) k where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' {c} hc := by
    have hc' : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    exact (OnePoint.isZeroAt_iff_forall_SL2Z hc').mpr fun γ _ => h γ

/-- **Weil's primitive-twist converse theorem.** Arbitrary positive level and auxiliary
exclusion, positive integral weight and parity-compatible nebentypus. The full family of
paired entire functional equations for the genuine completed twisted series implies both
modular forms, their original Fourier expansions, their Γ₀(N) character laws and the
normalized Fricke relation. Absolute convergence of the *first* series at k−δ, δ>0,
gives vanishing at every cusp of both forms. -/
theorem weil_primitive_twist_converse : WeilPrimitiveTwistConverse := by
  intro M N k _ hM hk χ hpar a b ha0 hb0 ha hb H
  have hf := first_nebentypus hM hk hpar ha0 hb0 ha hb H
  have hW := untwisted_fricke ha0 hb0 ha hb H
  have hg := nebentypus_of_fricke χ k hf hW
  let f := modular_fourier ha0 ha hf
  let g := modular_fourier hb0 hb hg
  refine ⟨f,g,hasSum_fourier ha,hasSum_fourier hb,hf,hg,hW,?_⟩
  rintro ⟨δ,hδ,habs⟩
  let s := max ((k : ℝ)/2) ((k : ℝ)-δ)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs : 0 < s := (half_pos hk').trans_le (le_max_left ..)
  have hsk : s < k := max_lt (half_lt_self hk') (sub_lt_self _ hδ)
  have hsa : LSeriesSummable a (s : ℂ) := habs.of_re_le_re (by
    simpa only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re] using (le_max_right _ _ : (k:ℝ)-δ ≤ s))
  have hfa (γ : SL(2,ℤ)) : IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(k : ℤ)] γ) := by
    obtain ⟨w,hw,hp⟩ := translated_period f.toSlashInvariantForm γ
    exact zero_periodic_slash ha0 ha k hs hsk hsa (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) hw hp
  have hgb (γ : SL(2,ℤ)) : IsZeroAtImInfty ((g : ℍ → ℂ) ∣[(k : ℤ)] γ) := by
    obtain ⟨w,hw,hp⟩ := translated_period g.toSlashInvariantForm γ
    let A := fricke N * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
    have he : fourier a ∣[(k : ℤ)] A.toGL = (g : ℍ → ℂ) ∣[(k : ℤ)] γ := by
      dsimp only [A]; rw [map_mul,SlashAction.slash_mul,hW]; rfl
    rw [← he]
    apply zero_periodic_slash ha0 ha k hs hsk hsa A hw
    rw [he]; exact hp
  exact ⟨cusp_of_zero_slashes f hfa,cusp_of_zero_slashes g hgb,rfl,rfl⟩

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
