module

public import TruthMines.Results.CyclicTripleBasis.Images
public import Mathlib.Data.Nat.GCD.BigOperators

/-! # Putting independent rows into a cyclic group -/

@[expose] public section

open Finset

namespace TruthMines.Results.CyclicTripleBasis

variable {ι : Type} [Fintype ι]

theorem rows_cyclic (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hc : Pairwise fun i j => (m i).Coprime (m j)) :
    Nonempty (((i : ι) → ZMod (m i)) ≃+ ZMod (∏ i, m i)) := by
  classical
  let M := ∏ i, m i
  have : NeZero M := ⟨(prod_pos (s := univ) (fun i _ => hm i)).ne'⟩
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  let f : ZMod M →+* ((i : ι) → ZMod (m i)) := RingHom.pi
    (fun i => ZMod.castHom (dvd_prod_of_mem m (mem_univ i)) (ZMod (m i)))
  have hf : Function.Injective f := by
    intro x y he
    have H (i : ι) : (m i : ℤ) ∣ (y.val : ℤ) - x.val := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      have hh := congrFun he i
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast] at hh
      push_cast
      exact hh
    have hd : (M : ℤ) ∣ (y.val : ℤ) - x.val := by
      unfold M
      rw [Nat.cast_prod]
      exact Fintype.prod_dvd_of_coprime (fun i j h => (hc h).isCoprime) H
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, ?_⟩
    rw [ZMod.card, Fintype.card_pi]
    simp [ZMod.card, M]
  exact ⟨(RingEquiv.ofBijective f hb).symm.toAddEquiv⟩

theorem rows_cyclic_with (n : ℕ) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hc : Pairwise fun i j => (m i).Coprime (m j)) (hn : ∀ i, n.Coprime (m i)) :
    Nonempty ((ZMod n × ((i : ι) → ZMod (m i))) ≃+ ZMod (n * ∏ i, m i)) := by
  obtain ⟨e⟩ := rows_cyclic m hm hc
  have hh : n.Coprime (∏ i, m i) := Nat.Coprime.prod_right (fun i _ => hn i)
  exact ⟨((AddEquiv.refl _).prodCongr e).trans (ZMod.chineseRemainder hh).symm.toAddEquiv⟩

end TruthMines.Results.CyclicTripleBasis
