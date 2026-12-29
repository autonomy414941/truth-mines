module

public import TruthMines.Results.ZetaMultiplicity.TorusPair

/-!
# Multiplicity-free restriction to the nonsplit torus

The split torus already requires at least d + 2a of the combined
self-pairing 2d + 2a. This leaves exactly d on the other torus.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C N : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem TwoTori.self_pairing (h : TwoTori ⊤ N (torus F)) (hn : 2 ≤ (cosetRep H).mult i) :
    (i.rep.restrict N).pair (i.rep.restrict N) +
      (i.rep.restrict (torus F)).pair (i.rep.restrict (torus F)) =
        2 * (i.rep.dim + (cosetRep (translations F)).mult i) := by
  have he := h.mean (pairTrace i.rep) (by
    intro x y he
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    rw [pairTrace,pairTrace,← hg, ← MulAut.conj_apply, ← map_inv,
      MulAut.conj_apply,MulAut.conj_apply,character_conj,character_conj])
  have ho : pairTrace i.rep 1 = (i.rep.dim : ℝ)^2 := by simp [pairTrace,character_one,sq]
  have hj : (invCount (⊤ : Subgroup SL(2,F)) : ℝ) =
      (Fintype.card F : ℝ)^2 - 1 := by linarith [invCount_top_real F]
  rw [pairTrace_irred, pairTrace_restrict, pairTrace_restrict, card_top_real,
    pairTrace_translation hn, ho, hj, repeated_degree hn, card_torus] at he
  rw [repeated_degree hn,card_torus]
  have hq : (Fintype.card F : ℝ) = Fintype.card Fˣ + (1 : ℝ) := by exact_mod_cast card_field F
  push_cast at he
  rw [hq] at he
  apply Nat.cast_injective (R := ℝ)
  push_cast
  apply mul_left_cancel₀ (show ((Fintype.card Fˣ : ℝ) + 1) * Fintype.card Fˣ *
    (Fintype.card Fˣ + (2 : ℝ)) ≠ 0 by positivity)
  linear_combination -he

theorem nonsplit_bound (hq : 2 < Fintype.card F) (h : TorusPart H C)
    (hs : ¬IsSplit C) (hn : 2 ≤ (cosetRep H).mult i) :
    Nat.card C * (cosetRep C).mult i ≤ Fintype.card F + 1 := by
  obtain ⟨N,hle,hN,hp⟩ := nonsplit_extension hq h hs
  have : IsMulCommutative N := hN.abelian
  have : IsMulCommutative (torus F) := (diagonal_part hq).abelian
  have he := hp.self_pairing hn
  have ht := (abelian_pair (i.rep.restrict (torus F))).2
  rw [dim_restrict] at ht
  have hd := repeated_degree hn
  rw [← hp.card_other]
  exact restriction_bound hle i (by omega)

end TruthMines.ZetaMultiplicity.Split
