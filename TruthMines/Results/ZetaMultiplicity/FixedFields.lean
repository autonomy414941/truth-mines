module

public import TruthMines.Results.ZetaMultiplicity.RelativeOrders
public import TruthMines.Results.ZetaMultiplicity.Permutation
public import TruthMines.Core.NumberTheory.Arith.Artin.ActualGaloisPermutation

/-!
# Detecting high multiplicity via two fixed fields

A positive excess in the zeta order of the dihedral fixed field over
that of the Borel fixed field costs at least `q + 1` zeros upstairs,
counted with multiplicity. We use only abelian holomorphy.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {G : Type} [Group G]

private abbrev permutation (K L : IntermediateField ℚ ℂ) [NumberField L] :=
  perm qbar (isOpen_GKrel (K := K) (L := L))

omit [NumberField K] in
private theorem perm_val (π : GK K →* G) (hπ : Function.Surjective π)
    {H : Subgroup G} (hL : GKrel K L = H.comap π) (g : GK K) :
    (permutation K L).character g = (fixed (π g) H : qbar) := by
  exact permutationCharacter_of_comap π hπ H hL g

theorem index_degree (e : K ≤ L) :
    (GKrel K L).index * Module.finrank ℚ K = Module.finrank ℚ L := by
  rw [GKrel, ← Subgroup.relIndex, ← index_GK K, ← index_GK L,
    Subgroup.relIndex_mul_index (GK_antitone e)]

theorem fixed_field [Finite G] (e : K ≤ M) (π : GK K →* G)
    (hπ : Function.Surjective π) (hk : GKrel K M = (⊥ : Subgroup G).comap π)
    (H : Subgroup G) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧ GKrel K L = H.comap π ∧
      Nat.card H * Module.finrank ℚ L = Module.finrank ℚ M := by
  have he : GKrel K M ≤ H.comap π := by rw [hk]; exact Subgroup.comap_mono bot_le
  obtain ⟨L, hL, eL, h⟩ := exists_GKrel_eq (H.comap π) (Subgroup.isOpen_mono he isOpen_GKrel)
  refine ⟨L, hL, eL, h, ?_⟩
  rw [← index_degree eL, ← index_degree e, h, hk, Subgroup.index_comap_of_surjective _ hπ,
    Subgroup.index_comap_of_surjective _ hπ, ← mul_assoc, Subgroup.card_mul_index, Subgroup.index_bot]

namespace Split

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
  [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

private theorem order_relation {B D C : IntermediateField ℚ ℂ}
    [NumberField B] [NumberField D] [NumberField C]
    (e : K ≤ M) (eB : K ≤ B) (eD : K ≤ D) (eC : K ≤ C)
    (π : GK K →* SL(2, F)) (hπ : Function.Surjective π)
    (hM : GKrel K M = (⊥ : Subgroup SL(2, F)).comap π)
    (hB : GKrel K B = (borel F).comap π) (hD : GKrel K D = (dihedral F).comap π)
    (hC : GKrel K C = (torus F).comap π) (s : ℂ) :
    zetaOrder M s + (Fintype.card F : ℤ) * zetaOrder B s =
      2 * zetaOrder D s + (Fintype.card Fˣ : ℤ) * zetaOrder C s := by
  have he : ((permutation K M).prod ((permutation K B).copies (Fintype.card F))).character =
      (((permutation K D).copies 2).prod ((permutation K C).copies (Fintype.card Fˣ))).character := by
    rw [character_prod, character_prod, character_copies, character_copies, character_copies]
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, perm_val π hπ hM, perm_val π hπ hB,
      perm_val π hπ hD, perm_val π hπ hC]
    exact_mod_cast fixed_relation (π g)
  have ha := isAdditive_ordL (K := K) ∅ s
  have h := ha.congr he
  rw [ha.prod, ha.prod, ha.copies, ha.copies, ha.copies] at h
  simpa only [permutation, order_perm e, order_perm eB, order_perm eD, order_perm eC,
    nsmul_eq_mul, Nat.cast_ofNat] using h

/-- The extension from the dihedral fixed field to the torus fixed field
is quadratic. Its relative zeta has no poles away from one. -/
theorem comparison (e : K ≤ M) (π : GK K →* SL(2, F))
    (hπ : Function.Surjective π) (hk : π.ker = GKrel K M) :
    ∃ (B D : IntermediateField ℚ ℂ) (_ : NumberField B) (_ : NumberField D),
      (Fintype.card Fˣ * Fintype.card F) * Module.finrank ℚ B = Module.finrank ℚ M ∧
      (2 * Fintype.card Fˣ) * Module.finrank ℚ D = Module.finrank ℚ M ∧
      ∀ s : ℂ, s ≠ 1 → zetaOrder B s +
        ((Fintype.card F : ℤ) + 1) * (zetaOrder D s - zetaOrder B s) ≤ zetaOrder M s := by
  have hM : GKrel K M = (⊥ : Subgroup SL(2, F)).comap π := hk.symm
  obtain ⟨B, iB, eB, hB, dB⟩ := fixed_field e π hπ hM (borel F)
  obtain ⟨D, iD, eD, hD, dD⟩ := fixed_field e π hπ hM (dihedral F)
  obtain ⟨C, iC, eC, hC, dC⟩ := fixed_field e π hπ hM (torus F)
  rw [card_borel] at dB
  rw [card_dihedral] at dD
  rw [card_torus] at dC
  refine ⟨B, D, iB, iD, dB, dD, ?_⟩
  have eDC : D ≤ C := by
    apply (GKrel_le_iff eC).mp
    rw [hC, hD]
    exact Subgroup.comap_mono (torus_le_dihedral F)
  have hDC : (GKrel D C).index = 2 := by
    apply mul_right_cancel₀ (Module.finrank_pos (R := ℚ) (M := D)).ne'
    rw [index_degree eDC]
    apply mul_left_cancel₀ (Fintype.card_pos (α := Fˣ)).ne'
    rw [dC, ← dD]
    ring
  intro s hs
  have h := order_relation e eB eD eC π hπ hM hB hD hC s
  rw [card_field] at h ⊢
  push_cast at h ⊢
  linarith [mul_le_mul_of_nonneg_left (quadratic eDC hDC hs)
    (Nat.cast_nonneg (α := ℤ) (Fintype.card Fˣ))]

end Split
end TruthMines.ZetaMultiplicity
