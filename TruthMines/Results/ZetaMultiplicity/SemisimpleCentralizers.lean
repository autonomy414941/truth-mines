module

public import TruthMines.Results.ZetaMultiplicity.ConjugateSums
public import TruthMines.Results.ZetaMultiplicity.CentralSize

/-!
# Centralizers of semisimple elements in subgroups of SL₂

The trace distinguishes the elements of such a centralizer up to inversion.
This bounds the relative normalizer and makes the conjugate sums disjoint.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Subgroup

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {x : SL(2,F)}

def SemisimpleCentralizer (H C : Subgroup SL(2,F)) : Prop :=
  ∃ x ∈ H, tr x ≠ 0 ∧ C = H ⊓ cent x

omit [Fintype F] in
theorem ne_one_of_tr (hx : tr x ≠ 0) : x ≠ 1 :=
  fun e => hx ((tr_zero x).mpr (by simp [e]))

namespace SemisimpleCentralizer

omit [Fintype F] [CharP F 2] in
theorem le (h : SemisimpleCentralizer H C) : C ≤ H := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact inf_le_left

theorem regular (h : SemisimpleCentralizer H C) (hx : x ∈ C) (hn : x ≠ 1) :
    tr x ≠ 0 := by
  obtain ⟨_,_,hy,rfl⟩ := h
  exact tr_ne_of_comm hy (mem_cent.mp hx.2) hn

theorem eq (h : SemisimpleCentralizer H C) (hx : x ∈ C) (hn : x ≠ 1) :
    C = H ⊓ cent x := by
  obtain ⟨_,_,hy,rfl⟩ := h
  have hc := mem_cent.mp hx.2
  have ht := tr_ne_of_comm hy hc hn
  ext y
  simp only [mem_inf, mem_cent]
  exact and_congr_right fun _ =>
    ⟨comm_trans hy hc, comm_trans ht hc.symm⟩

omit [Fintype F] [CharP F 2] in
theorem commute_map {x y g : SL(2,F)} :
    Commute (MulAut.conj g x) (MulAut.conj g y) ↔ Commute x y :=
  ⟨fun h => (MulAut.conj g).injective (by rw [map_mul, map_mul, h.eq]),
    fun h => h.map _⟩

omit [Fintype F] [CharP F 2] in
theorem conj_mem {x g : SL(2,F)} (hg : g ∈ H) : MulAut.conj g x ∈ H ↔ x ∈ H := by
  exact (mem_normalizer_iff.mp (le_normalizer hg) x).symm

theorem transport (h : SemisimpleCentralizer H C) {g : SL(2,F)} (hg : g ∈ H)
    (hx : x ≠ 1) (hm : MulAut.conj g x ∈ C) (y : SL(2,F)) :
    MulAut.conj g y ∈ C ↔ y ∈ H ⊓ cent x := by
  have he := h.eq hm (fun e => hx ((MulAut.conj g).injective (e.trans (map_one _).symm)))
  rw [he, mem_inf, mem_inf, mem_cent, mem_cent, commute_map, conj_mem hg]

theorem disjoint (h : SemisimpleCentralizer H C) : DisjointConjugates H C := by
  intro x hx hn g hg hm
  refine mem_normalizer_iff.mpr fun y => ?_
  exact (show y ∈ C ↔ y ∈ H ⊓ cent x by rw [h.eq hx hn]).trans (h.transport hg hn hm y).symm

theorem card_ge (h : SemisimpleCentralizer H C) : 3 ≤ Nat.card C := by
  have ho : ¬2 ∣ Nat.card C := odd_size (fun _ => h.regular)
  obtain ⟨x,hx,ht,rfl⟩ := h
  let c : ↥(H ⊓ cent x) := ⟨x,hx,mem_cent.mpr (Commute.refl _)⟩
  have hn : c ≠ 1 := fun e => ne_one_of_tr ht (congrArg Subtype.val e)
  have := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial ↥(H ⊓ cent x) from
    ⟨c,1,hn⟩)
  rw [← Nat.card_eq_fintype_card] at this
  omega

theorem reducer_card (h : SemisimpleCentralizer H C) :
    Nat.card (reducer H C) = Nat.card C ∨ Nat.card (reducer H C) = 2 * Nat.card C := by
  have hl : C ≤ reducer H C := le_inf h.le le_normalizer
  by_cases he : reducer H C ≤ C
  · exact Or.inl (congrArg (fun S : Subgroup SL(2,F) => Nat.card S) (le_antisymm he hl))
  obtain ⟨w, hw, hn⟩ := Set.not_subset.mp he
  obtain ⟨x,hx,ht,rfl⟩ := h
  let C := H ⊓ cent x
  change C ≤ reducer H C at hl
  change ¬reducer H C ≤ C at he
  change Nat.card (reducer H C) = Nat.card C ∨ Nat.card (reducer H C) = 2 * Nat.card C
  have hi {g : SL(2,F)} (hg : g ∈ reducer H C) (hn : g ∉ C) :
      MulAut.conj g x = x⁻¹ := by
    have hm : MulAut.conj g x ∈ C :=
      (mem_normalizer_iff.mp hg.2 x).mp ⟨hx, mem_cent.mpr (Commute.refl _)⟩
    refine (tr_eq_of_comm ht (mem_cent.mp hm.2) (tr_conj _ _)).resolve_left ?_
    intro e
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at e
    exact hn ⟨hg.1, mem_cent.mpr e.symm⟩
  have hd : Nat.card (reducer H C) ≤ 2 * Nat.card C := by
    let i : Bool × C → reducer H C := fun a =>
      (if a.1 then (⟨w, hw⟩ : reducer H C) else 1) * ⟨a.2.val, hl a.2.prop⟩
    have hs : Function.Surjective i := by
      intro g
      by_cases hg : g.val ∈ C
      · exact ⟨(false,⟨g.val,hg⟩), Subtype.ext (by simp [i])⟩
      have hm : w⁻¹ * g.val ∈ C := by
        have he : MulAut.conj (w⁻¹*g.val) x = x := by
          rw [map_mul, MulAut.mul_apply, hi g.prop hg, ← hi hw hn, ← MulAut.mul_apply,
            ← map_mul, inv_mul_cancel, map_one]
          rfl
        rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
        exact ⟨H.mul_mem (H.inv_mem hw.1) g.prop.1, mem_cent.mpr he.symm⟩
      exact ⟨(true,⟨_,hm⟩), Subtype.ext (by simp [i])⟩
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective i hs
  have ht' : Nat.card C < Nat.card (reducer H C) :=
    lt_of_not_ge (fun e =>
      he (Subgroup.eq_of_le_of_card_ge hl e).ge)
  obtain ⟨a,ha⟩ := Subgroup.card_dvd_of_le hl
  have h2 : a ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (Nat.card C) (show 3 ≤ a from h)
    omega
  have heq : a = 2 := by
    by_contra hn
    have := Nat.mul_le_mul_left (Nat.card C) (show a ≤ 1 by omega)
    omega
  exact Or.inr (by rw [ha, heq, Nat.mul_comm])

end SemisimpleCentralizer

end TruthMines.ZetaMultiplicity.Split
