module

public import TruthMines.Results.ZetaMultiplicity.AmbientTori
public import TruthMines.Results.ZetaMultiplicity.CosetSpan
import all TruthMines.Results.ZetaMultiplicity.StronglyReal

/-!
# Self-pairings on the two ambient tori

The sum of the two self-pairings is determined by the dimension
and the trace of an involution. Both are known in terms of the
dimension of the translation invariants.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

theorem coset_trace (H : Subgroup G) [Fintype H] (i : Irr ℂ G) :
    ∑ x : H, i.rep.character x.val = (Nat.card H:ℂ) * (cosetRep H).mult i := by
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := (i.rep.restrict H).ρ.card_inv_mul_sum_char_eq_finrank
  have hh := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) he
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hh
  rw [mult, Artin.pair_comm, cosetRep, pair_perm]
  exact hh

def pairTrace (A : Artin ℂ G) (g : G) : ℝ :=
  (A.character g * A.character g⁻¹).re

omit [DiscreteTopology G] in
theorem pairTrace_mean (A : Artin ℂ G) :
    (∑ g : G, pairTrace A g) = (Nat.card G : ℝ) * A.pair A := by
  have h := A.pair_eq_sum A
  replace h := congrArg (fun z : ℂ => (Nat.card G : ℂ) * z) h
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
  simpa only [pairTrace, Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using congrArg Complex.re h.symm

omit [DiscreteTopology G] in
theorem pairTrace_restrict (A : Artin ℂ G) (K : Subgroup G) :
    classMean (pairTrace A) K = ((A.restrict K).pair (A.restrict K) : ℝ) := by
  rw [classMean, div_eq_iff (by exact_mod_cast (Nat.card_pos (α := K)).ne'), mul_comm]
  exact pairTrace_mean (A.restrict K)

omit [DiscreteTopology G] in
theorem pairTrace_irred (i : Irr ℂ G) : classMean (pairTrace i.rep) ⊤ = 1 := by
  rw [classMean, ← (Subgroup.topEquiv (G := G)).symm.toEquiv.sum_comp, Subgroup.card_top]
  change (∑ g : G, pairTrace i.rep g) / (Nat.card G : ℝ) = 1
  rw [pairTrace_mean, i.irred.pair_self, Nat.cast_one, mul_one,
    div_self (by exact_mod_cast (Nat.card_pos (α := G)).ne')]

namespace Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H N : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem translation_trace (hn : 2 ≤ (cosetRep H).mult i) :
    i.rep.character (upper 1 1) = ((cosetRep (translations F)).mult i : ℂ) - 1 := by
  let U := translations F
  have he := coset_trace U i
  have hs : ∑ x ∈ univ.erase (1 : U), i.rep.character x.val =
      (Nat.card (torus F) : ℂ) * i.rep.character (upper 1 1) := by
    have hc : #(univ.erase (1 : U)) = Nat.card (torus F) := by
      rw [card_erase_of_mem (mem_univ _),card_univ, ← Nat.card_eq_fintype_card,
        card_translations,card_torus,Fintype.card_units]
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have h : x.val ≠ 1 := fun e => (mem_erase.mp hx).1 (Subtype.ext e)
    obtain ⟨g,hg⟩ := isConj_iff.mp (single h (involutions.square _ x.prop))
    rw [← hg,i.rep.character_conj]
  rw [← add_sum_erase _ _ (mem_univ (1 : U)),hs,Subgroup.coe_one,character_one,
    repeated_degree hn,show Nat.card U = _ from card_translations F,card_field,
    card_torus] at he
  push_cast at he
  apply mul_left_cancel₀ (show (Fintype.card Fˣ : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr
    Fintype.card_pos.ne')
  change _ = _ * (((cosetRep U).mult i : ℂ) - 1)
  linear_combination he

theorem pairTrace_translation (hn : 2 ≤ (cosetRep H).mult i) :
    pairTrace i.rep (upper 1 1) = (((cosetRep (translations F)).mult i : ℝ) - 1)^2 := by
  have he : (upper (1 : Fˣ) 1)⁻¹ = upper 1 1 :=
    inv_eq_of_mul_eq_one_right ((involution_iff _).mpr rfl)
  rw [pairTrace, he, translation_trace hn]
  simp [sq]

end Split
end TruthMines.ZetaMultiplicity
