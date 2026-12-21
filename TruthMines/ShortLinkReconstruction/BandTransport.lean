module

public import TruthMines.ShortLinkReconstruction.CarrierOneNormalization

/-!
# Relabeling the four canonical bands
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

theorem hex_shift_inv : ∀ i t : Fin 6, (i + t) - t = i ∧ (i - t) + t = i := by decide

/-- A cyclic change of starting index. -/
def hexShift (t : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun i := i + t
  invFun i := i - t
  left_inv i := (hex_shift_inv i t).1
  right_inv i := (hex_shift_inv i t).2

theorem hex_shift_next : ∀ i t : Fin 6, (i + 1) + t = (i + t) + 1 := by decide

theorem hex_shift_prev : ∀ i t : Fin 6, (i - 1) + t = (i + t) - 1 := by decide

private theorem hex_shift_delta : ∀ i a t : Fin 6, (i + t) - (a + t) = i - a := by decide

private theorem rotate_band {L M : Fin 6 → Fin 3} {t : Fin 6}
    (h : ∀ i : Fin 6, L (i + t) = M i) (i : Fin 6) :
    bandFace L (i + t) = (bandFace M i).map (hexShift t).toEmbedding := by
  ext a
  obtain ⟨j, rfl⟩ := (hexShift t).surjective a
  constructor
  · intro ha
    refine Finset.mem_map.mpr ⟨j, ?_, rfl⟩
    simpa [bandFace, hexShift, hex_shift_delta, h j] using ha
  · rintro ha
    obtain ⟨m, hm, hme⟩ := Finset.mem_map.mp ha
    have : m = j := (hexShift t).injective hme
    subst m
    simpa [bandFace, hexShift, hex_shift_delta, h j] using hm

theorem finset_map_inter_relabel {A B : Type*} [DecidableEq A] [DecidableEq B]
    (l : A ↪ B) (s t : Finset A) : s.map l ∩ t.map l = (s ∩ t).map l := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hz).1
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hz).2
    exact Finset.mem_map.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, (l.injective he) ▸ hb⟩, rfl⟩
  · intro hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_inter.mp ha).1, rfl⟩,
      Finset.mem_map.mpr ⟨a, (Finset.mem_inter.mp ha).2, rfl⟩⟩

theorem finset_map_subset_relabel {A B : Type*} [DecidableEq A] [DecidableEq B]
    (l : A ↪ B) (s t : Finset A) : s.map l ⊆ t.map l ↔ s ⊆ t := by
  constructor
  · intro h a ha
    obtain ⟨b, hb, e⟩ := Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
    exact (l.injective e) ▸ hb
  · intro h z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨a, h ha, rfl⟩

/-- Turn a normalized duration assignment into an actual canonical band,
up to a cyclic shift of the triangle indices and an embedding of its labels. -/
theorem canonical_band_normal_form {X : Type*} [DecidableEq X] (T : Fin 6 → Finset X)
    (ht : ∀ i, (T i).card = 3) (hadj : ∀ i, (T i ∩ T (i + 1)).card = 2)
    (hfar : ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 → (T i ∩ T j).card ≤ 1)
    (hno : ∀ x : X, ¬ ∀ i : Fin 6, x ∈ T i) :
    ∃ k : Fin 4, ∃ t : Fin 6, ∃ l : Fin 6 ↪ X, ∀ i, T (i + t) = (bandFace (bandType k) i).map l := by
  obtain ⟨l, L, hL⟩ := carrier_one_band_normal_form T ht hadj hfar hno
  have hA : BandAdmissible L := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j a b c => ?_⟩
    · simpa only [hL, Finset.card_map] using ht i
    · simpa only [hL, finset_map_inter_relabel, Finset.card_map] using hadj i
    · simpa only [hL, finset_map_inter_relabel, Finset.card_map] using hfar i j a b c
  obtain ⟨k, t, hR⟩ := band_types L hA
  refine ⟨k, t, (hexShift t).toEmbedding.trans l, fun i => ?_⟩
  rw [hL, rotate_band hR, Finset.map_map]

#print axioms canonical_band_normal_form

end TruthMines.ShortLinkReconstruction
