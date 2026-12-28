module

public import TruthMines.Results.ZetaMultiplicity.NonsplitSize
public import TruthMines.Results.ZetaMultiplicity.SplitDensity
public import TruthMines.Results.ZetaMultiplicity.SmallStabilizers

/-!
# Zeros of the full constituent multiplicity

For every intermediate field of an extension with group SL₂ in
characteristic two, each irreducible multiplicity in its permutation
representation gives a lower bound for the orders of a positive
proportion of its zeta zeros, counted with multiplicity.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

theorem small_threshold (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : n ≤ 1) :
    0 < certifiedDensity K n := by
  have hp : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine lt_of_lt_of_le ?_ ((HasMass.zeta K).certify K Nat.one_pos ?_)
  · positivity
  intro z
  have := multiplicity_nonneg K z
  rw [large,Nat.cast_one,one_mul]
  split <;> omega

namespace Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

omit [CharP F 2] in
private theorem small_degree (hq : Fintype.card F ≤ 2) (i : Irr ℂ SL(2,F)) : i.rep.dim ≤ 2 := by
  let := Fintype.ofFinite (Irr ℂ SL(2,F))
  have hs : (∑ j : Irr ℂ SL(2,F), j.rep.dim * j.rep.dim) = Nat.card SL(2,F) := by
    have := dim_decomp (cosetRep (⊥ : Subgroup SL(2,F))) _ (Finset.subset_univ _)
    simpa only [regular_mult,cosetRep,dim_perm,Subgroup.index_bot] using this.symm
  have ht := Finset.single_le_sum (f := fun j : Irr ℂ SL(2,F) => j.rep.dim * j.rep.dim)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hs,card_SL₂,show Fintype.card F = 2 from le_antisymm hq Fintype.one_lt_card] at ht
  nlinarith

omit [CharP F 2] in
private theorem small_stabilizer (hq : Fintype.card F ≤ 2) (H : Subgroup SL(2,F))
    (i : Irr ℂ SL(2,F)) (hn : 2 ≤ (cosetRep H).mult i) : Nat.card H < Fintype.card F := by
  have h := coset_antitone (show ⊥ ≤ H from bot_le) i
  rw [regular_mult] at h
  let := Fintype.ofFinite (Irr ℂ SL(2,F))
  have hs := dim_decomp (cosetRep H) _ (Finset.subset_univ _)
  have ht := Finset.single_le_sum (f := fun j : Irr ℂ SL(2,F) => (cosetRep H).mult j * j.rep.dim)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← hs,cosetRep,dim_perm] at ht
  have hl : 4 ≤ H.index := (Nat.mul_le_mul hn (hn.trans h)).trans ht
  have hh := Nat.mul_le_mul_left (Nat.card H) hl
  rw [H.card_mul_index,card_SL₂,show Fintype.card F = 2 from
    le_antisymm hq Fintype.one_lt_card] at hh
  have := Fintype.one_lt_card (α := F)
  omega

/-- Full multiplicity, for every stabilizer and every irreducible. -/
theorem constituent_certificate (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F)) :
    0 < certifiedDensity (subfield ρ H) ((cosetRep H).mult i) := by
  by_cases hn : 2 ≤ (cosetRep H).mult i
  · by_cases hq : 2 < Fintype.card F
    · obtain ⟨C,D,h⟩ := twoTori H
      by_cases hc : IsSplit C
      · by_cases hd : IsSplit D
        · exact h.split_certificate hc hd ρ hρ hn
        · have hs := h.symm.nonsplit_size hq hd hn
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ (cosetRep H).mult i)] using
            fixed_positive_certificate ρ hρ (by omega) hs
      · have hs := h.nonsplit_size hq hc hn
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ (cosetRep H).mult i)] using
          fixed_positive_certificate ρ hρ (by omega) hs
    · have hle := coset_antitone (show ⊥ ≤ H from bot_le) i
      rw [regular_mult] at hle
      have := small_degree (le_of_not_gt hq) i
      rw [show (cosetRep H).mult i = 2 by omega]
      exact fixed_positive_certificate ρ hρ (n := 1) Nat.one_pos
        (by simpa using small_stabilizer (le_of_not_gt hq) H i hn)
  · exact small_threshold _ (by omega)

theorem constituent_density (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F)) :
    0 < liminf (proportion (subfield ρ H) ((cosetRep H).mult i)) atTop :=
  (constituent_certificate ρ hρ H i).trans_le (certified_le _ _)

end Split
end TruthMines.ZetaMultiplicity
