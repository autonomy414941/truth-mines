module

public import TruthMines.Results.ZetaMultiplicity.FixedDetection
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Full constituent multiplicities with two split parts

If the sum of the two affine multiplicities exceeds two, parity
forces both to be two. Their generated subgroup still fixes a plane,
so it is properly contained in the Borel. The corresponding relative
zeta orders give the second detector.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

private theorem reflected_borel {F : Type} [Field F] [CharP F 2] : Reflected (borel F) := by
  intro g
  by_cases hc : g.val 1 0 = 0
  · obtain ⟨a,ha⟩ := Odd.upper_of_zero hc
    exact ⟨g⁻¹,(borel F).inv_mem ⟨a,_,ha.symm⟩,by simp⟩
  let t := (g.val 0 0 + g.val 1 1) / g.val 1 0
  refine ⟨upper 1 t,⟨1,t,rfl⟩,(involution_iff _).mpr ?_⟩
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [upper,t,mul_div_cancel₀ _ hc,add_assoc,CharTwo.add_self_eq_zero]

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C D : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem TwoTori.split_certificate (h : TwoTori H C D) (hc : IsSplit C) (hd : IsSplit D)
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hn : 2 ≤ (cosetRep H).mult i) :
    0 < certifiedDensity (subfield ρ H) ((cosetRep H).mult i) := by
  obtain ⟨K,hk⟩ := hc.affine
  obtain ⟨J,hj⟩ := hd.affine
  by_cases he : (cosetRep K).mult i + (cosetRep J).mult i ≤ 2
  · apply split_detection ρ hρ h hk hj hn hk.upper hj.upper le_rfl borel_lt_top
    intro s hs
    have := multiplicity_nonneg (subfield ρ ⊤) s
    omega
  have ha := coset_antitone hk.lower i
  have hb := coset_antitone hj.lower i
  have hu := translation_mult i
  have h₁ := affine_parity (ClassAverages.cosets i).respects hk.lower hk.upper
  have h₂ := affine_parity (ClassAverages.cosets i).respects hj.lower hj.upper
  have hg := coset_span i hk.lower hj.lower (by omega) (by omega)
  have hl : K ⊔ J < borel F := by
    refine lt_of_le_of_ne (sup_le hk.upper hj.upper) fun e => ?_
    rw [e] at hg
    have := reflected_borel.mult i
    omega
  apply split_detection ρ hρ h hk hj hn le_sup_left le_sup_right hl.le hl
  intro s hs
  have hp := affine_parity (ClassAverages.orders ρ hρ s).respects
    (hk.lower.trans le_sup_left) hl.le
  have := multiplicity_nonneg (subfield ρ (borel F)) s
  omega

end TruthMines.ZetaMultiplicity.Split
