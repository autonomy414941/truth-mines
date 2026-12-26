module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants

/-!
# Galois separation in the integral Mordell–Weil group
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {ι M : Type*} [AddCommGroup M]

/-- Restricting to the complement of the torsion points lets us
eliminate one character at a time over the integers. -/
private theorem independent (P : ι → M) (ht : ∀ i, ¬IsOfFinAddOrder (P i))
    (hs : ∀ i j, i ≠ j → ∃ (f : M →+ M) (e : ι → ℤ),
      e i ≠ e j ∧ ∀ k, f (P k) = e k • P k) :
    LinearIndependent ℤ P := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro g hg i hi
    by_cases hn : ∃ j ∈ s, i ≠ j
    · obtain ⟨j, hj, hij⟩ := hn
      obtain ⟨f, e, he, hf⟩ := hs i j hij
      let c := fun k ↦ g k * (e k - e j)
      have hsum : ∑ k ∈ s, c k • P k = 0 := by
        calc
          _ = f (∑ k ∈ s, g k • P k) - e j • ∑ k ∈ s, g k • P k := by
            rw [map_sum, Finset.smul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun k _ ↦ ?_
            rw [map_zsmul, hf, ← mul_smul, ← mul_smul, ← sub_smul]
            unfold c
            ring_nf
          _ = 0 := by rw [hg]; simp
      have her : ∑ k ∈ s.erase j, c k • P k = 0 := by
        rw [← sum_erase_add _ _ hj] at hsum
        simpa only [show c j = 0 by simp [c], zero_smul, add_zero] using hsum
      have h := ih _ (erase_ssubset hj) c her i (mem_erase.mpr ⟨hij, hi⟩)
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr he)
    · rw [sum_eq_single_of_mem i hi (fun j hj h ↦ (hn ⟨j, hj, h.symm⟩).elim)] at hg
      have h := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hg
      simpa [addOrderOf_eq_zero_iff.mpr (ht i)] using h

theorem count_eigenpoints [Fintype ι] [Module.Finite ℤ M]
    [Finite (AddCommGroup.torsion M)]
    (P : ι → M) (hinj : Function.Injective P)
    (hs : ∀ i j, i ≠ j → ∃ (f : M →+ M) (e : ι → ℤ),
      e i ≠ e j ∧ ∀ k, f (P k) = e k • P k) :
    Fintype.card ι ≤ Module.finrank ℤ M + Nat.card (AddCommGroup.torsion M) := by
  let B := {i // IsOfFinAddOrder (P i)}
  let T := {i // ¬IsOfFinAddOrder (P i)}
  let t : B → AddCommGroup.torsion M := fun i ↦
    ⟨P i.val, (AddCommGroup.mem_torsion _).mpr i.property⟩
  have ht : Fintype.card B ≤ Nat.card (AddCommGroup.torsion M) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective t fun i j h ↦
      Subtype.ext (hinj (congrArg Subtype.val h))
  have hli : LinearIndependent ℤ (fun i : T ↦ P i.val) := by
    refine independent _ (fun i ↦ i.property) ?_
    intro i j hij
    obtain ⟨f, e, h, he⟩ := hs i.val j.val (fun h ↦ hij (Subtype.ext h))
    exact ⟨f, fun k ↦ e k.val, h, fun k ↦ he k.val⟩
  have hl := hli.fintype_card_le_finrank
  rw [Fintype.card_subtype_compl] at hl
  dsimp only [B] at ht
  omega

end TruthMines.Results.FesenkoCentralZeros
