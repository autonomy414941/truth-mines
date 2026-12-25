module

public import TruthMines.Results.AffineInvariance.Patches
public import Mathlib.Data.Fintype.Powerset

/-! # Assembling a set of exact half size -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset
open scoped Classical

variable {p K t : ℕ} [Fact p.Prime] {F : Family p}

/-- Choose a largest set satisfying the accumulated error guarantee and a
size cap. A new patch would improve it if fewer than floor(p/2) points
had been reached. -/
lemma assemble (hv : valid F) (hr : retained F K t) (hF : 4 * F.card ^ 2 ≤ p)
    (hpos : 0 < F.card) :
    ∃ A : Finset (ZMod p), p / 2 ≤ A.card ∧ A.card ≤ p / 2 + F.card ∧
      ∀ a b, allowed K a b → t * (outgoing A a b).card ≤ 16 * A.card := by
  let good := fun A : Finset (ZMod p) => A.card ≤ p / 2 + F.card ∧
    ∀ a b, allowed K a b → t * (outgoing A a b).card ≤ 16 * A.card
  have hn : (univ.filter good).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [good, outgoing]⟩⟩
  obtain ⟨A, hA, hmax⟩ := (univ.filter good).exists_max_image card hn
  obtain ⟨hcap, hbound⟩ := (mem_filter.mp hA).2
  refine ⟨A, ?_, hcap, hbound⟩
  by_contra! h
  obtain ⟨z, hz⟩ := patch_step F hF A (by omega)
  have he := card_sdiff_add_card (patch F z) A
  rw [union_comm] at he
  have hgood : good (A ∪ patch F z) := by
    refine ⟨(card_union_le _ _).trans (Nat.add_le_add h.le (patch_card hv z)), ?_⟩
    intro a b hab
    refine (Nat.mul_le_mul_left _ (outgoing_union _ _ _ _)).trans ?_
    rw [Nat.mul_add]
    have := patch_outgoing hv hr z hab
    specialize hbound a b hab
    omega
  have := hmax _ (mem_filter.mpr ⟨mem_univ _, hgood⟩)
  omega

lemma balanced_of_family (hv : valid F) (hr : retained F K t) (hF : 4 * F.card ^ 2 ≤ p)
    (hpos : 0 < F.card) (ht : t * F.card ≤ p) :
    ∃ A : Finset (ZMod p), A.card = p / 2 ∧
      ∀ a b, allowed K a b → t * changes A a b ≤ 34 * (p : ℝ) := by
  obtain ⟨B,hB,hcap,hbound⟩ := assemble hv hr hF hpos
  obtain ⟨A,hsub,hcard⟩ := exists_subset_card_eq hB
  refine ⟨A,hcard,fun a b hab => ?_⟩
  have he : (B \ A).card ≤ F.card := by
    rw [card_sdiff_of_subset hsub]
    omega
  have hb : B.card ≤ p := by simpa [ZMod.card] using B.card_le_univ
  have hg : t * (outgoing A a b).card ≤ 17 * p := by
    refine (Nat.mul_le_mul_left _ (outgoing_trim hsub hab.1)).trans ?_
    rw [Nat.mul_add]
    have ht' := (Nat.mul_le_mul_left t he).trans ht
    specialize hbound a b hab
    omega
  rw [changes_eq A hab.1]
  have hg' : (t : ℝ) * (outgoing A a b).card ≤ 17 * p := by exact_mod_cast hg
  linarith

end TruthMines.Results.AffineInvariance
