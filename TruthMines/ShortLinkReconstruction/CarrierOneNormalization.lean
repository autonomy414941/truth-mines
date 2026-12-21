module

public import TruthMines.ShortLinkReconstruction.CarrierOneBands

/-!
# Normalizing a carrier-one hexagon to a band
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

private theorem hex_skip : ∀ i : Fin 6,
    ((i - 2) + 1 = i - 1) ∧ i - 2 ≠ i ∧ i ≠ (i - 2) + 1 ∧ i ≠ (i - 2) - 1 := by
  decide

private theorem hex_next_prev : ∀ i : Fin 6, (i + 1) - 1 = i := by decide

private theorem hex_differences : ∀ i : Fin 6,
    ((i - 2) - i).val = 4 ∧ ((i - 1) - i).val = 5 ∧ ((i + 1) - i).val = 1 := by
  decide

private def UniqueEntry (b : Fin 6 → Fin 2) (i : Fin 6) : Prop :=
  b i = 1 ∧ b (i - 1) = 0 ∧ ∀ j, b j = 1 → b (j - 1) = 0 → j = i

private instance (b : Fin 6 → Fin 2) (i : Fin 6) : Decidable (UniqueEntry b i) := by
  unfold UniqueEntry
  infer_instance

private def HasRun (b : Fin 6 → Fin 2) (i : Fin 6) : Prop :=
  ∃ l : Fin 6, 1 ≤ l.val ∧ ∀ j : Fin 6, b j = 1 ↔ (j - i).val < l.val

private instance (b : Fin 6 → Fin 2) (i : Fin 6) : Decidable (HasRun b i) := by
  unfold HasRun
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem bool_single_entry :
    ∀ (b : Fin 6 → Fin 2) (i : Fin 6), UniqueEntry b i → HasRun b i := by
  decide

private theorem no_single_middle {A B C : Finset X} {x : X}
    (hB : B.card = 3) (hAB : (A ∩ B).card = 2) (hBC : (B ∩ C).card = 2)
    (hAC : (A ∩ C).card ≤ 1) (hxB : x ∈ B) (hxA : x ∉ A) (hxC : x ∉ C) : False := by
  have hB' : (B.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxB, hB]
  have ha : A ∩ B = B.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => hxA (e ▸ ha), hb⟩
    · rw [hB', hAB]
  have hc : B ∩ C = B.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hb, hc⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => hxC (e ▸ hc), hb⟩
    · rw [hB', hBC]
  have hsub : B.erase x ⊆ A ∩ C := by
    intro y hy
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (show y ∈ A ∩ B from ha.symm ▸ hy)).1,
      (Finset.mem_inter.mp (show y ∈ B ∩ C from hc.symm ▸ hy)).2⟩
  have h := Finset.card_le_card hsub
  omega

private theorem no_single_gap {A B C : Finset X} {x : X}
    (hB : B.card = 3) (hAB : (A ∩ B).card = 2) (hBC : (B ∩ C).card = 2)
    (hAC : (A ∩ C).card ≤ 1) (hxA : x ∈ A) (hxB : x ∉ B) (hxC : x ∈ C) : False := by
  let R := A ∩ B
  let S := B ∩ C
  have hsub : R ∪ S ⊆ B := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
  have hcnt := Finset.card_union_add_card_inter R S
  have hl := Finset.card_le_card hsub
  have hpos : 0 < (R ∩ S).card := by
    change R.card = 2 at hAB
    change S.card = 2 at hBC
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨⟨hzA, hzB⟩, _, hzC⟩ :=
    show (z ∈ A ∧ z ∈ B) ∧ (z ∈ B ∧ z ∈ C) from by
      simpa only [R, S, Finset.mem_inter] using hz
  have hne : x ≠ z := fun h => hxB (h.symm ▸ hzB)
  have hp : ({x, z} : Finset X) ⊆ A ∩ C := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxA, hxC⟩
    · exact Finset.mem_inter.mpr ⟨hzA, hzC⟩
  have hc : ({x, z} : Finset X).card = 2 := by simp [hne]
  have h := Finset.card_le_card hp
  omega

private theorem three_hex_union_six (T : Fin 6 → Finset X) (ht : ∀ i, (T i).card = 3)
    (hadj : ∀ i, (T i ∩ T (i + 1)).card = 2)
    (hfar : ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 → (T i ∩ T j).card ≤ 1)
    (hno : ∀ x : X, ¬ ∀ i : Fin 6, x ∈ T i) : (Finset.univ.biUnion T).card = 6 := by
  classical
  let U := Finset.univ.biUnion T
  have hsub (i : Fin 6) : T i ⊆ U :=
    fun x h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
  have hstep (i : Fin 6) : (T (hexNext i) \ T i).card ≤ 1 := by
    change (T (i + 1) \ T i).card ≤ 1
    rw [Finset.card_sdiff, ht, hadj]
  have horbit (i j : Fin 6) : ∃ k : ℕ, (hexNext.symm^[k]) i = j := by
    obtain ⟨k, hk⟩ := hex_orbit_aux i j
    exact ⟨k.val, hk⟩
  have hbound : U.card ≤ 6 := by
    simpa [U] using carrier_zero_card_union_le hexNext T horbit hstep hno
  have hlo : 5 ≤ U.card := by
    have hp := hfar 0 2 (by decide) (by decide) (by decide)
    have hpair := Finset.card_union_add_card_inter (T 0) (T 2)
    have hlow := Finset.card_le_card (Finset.union_subset (hsub 0) (hsub 2))
    rw [ht 0, ht 2] at hpair
    omega
  change U.card = 6
  by_contra hnot
  have h5 : U.card = 5 := by omega
  let P (i : Fin 6) := U \ T i
  have hpc (i : Fin 6) : (P i).card = 2 := by
    simp [P, Finset.card_sdiff_of_subset (hsub i), h5, ht]
  have intercomp (i j : Fin 6) : P i ∩ P j = U \ (T i ∪ T j) := by
    ext x
    simp only [P, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  have hprod (i j : Fin 6) : (P i ∩ P j).card = (T i ∩ T j).card - 1 := by
    rw [intercomp, Finset.card_sdiff_of_subset (Finset.union_subset (hsub i) (hsub j)), h5]
    have hopp := Finset.card_union_add_card_inter (T i) (T j)
    rw [ht i, ht j] at hopp
    omega
  obtain ⟨L, hL⟩ := hexagon_pair_normal_form P hpc
    (fun i => by rw [hprod, hadj])
    (by
      intro i j h1 h2 h3
      apply Finset.disjoint_iff_inter_eq_empty.mpr
      apply Finset.card_eq_zero.mp
      rw [hprod, Nat.sub_eq_zero_of_le (hfar i j h1 h2 h3)])
  have hs : (Finset.univ : Finset (Fin 6)).map L ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    have hi : L i ∈ P i := by rw [hL]; simp
    exact (Finset.mem_sdiff.mp hi).1
  have h := Finset.card_le_card hs
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, h5] at h
  omega

/-- Any chordless six-cycle of triples with no common label comes from
unique cyclic births and present runs of length two, three or four. -/
theorem carrier_one_band_normal_form (T : Fin 6 → Finset X) (ht : ∀ i, (T i).card = 3)
    (hadj : ∀ i, (T i ∩ T (i + 1)).card = 2)
    (hfar : ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 → (T i ∩ T j).card ≤ 1)
    (hno : ∀ x : X, ¬ ∀ i : Fin 6, x ∈ T i) :
    ∃ (l : Fin 6 ↪ X) (L : Fin 6 → Fin 3), ∀ i, T i = (bandFace L i).map l := by
  classical
  let U := Finset.univ.biUnion T
  have h6 : U.card = 6 := three_hex_union_six T ht hadj hfar hno
  have hBirth (i : Fin 6) : (T i \ T (i - 1)).card = 1 := by
    have h := hadj (i - 1)
    rw [hex_prev_succ] at h
    rw [Finset.card_sdiff, ht i, h]
  let birth (i : Fin 6) := (Finset.card_eq_one.mp (hBirth i)).choose
  have hb (i : Fin 6) : T i \ T (i - 1) = {birth i} :=
    (Finset.card_eq_one.mp (hBirth i)).choose_spec
  have bIn (i : Fin 6) : birth i ∈ T i := by
    have h : birth i ∈ T i \ T (i - 1) := by rw [hb]; simp
    exact (Finset.mem_sdiff.mp h).1
  have bOut (i : Fin 6) : birth i ∉ T (i - 1) := by
    have h : birth i ∈ T i \ T (i - 1) := by rw [hb]; simp
    exact (Finset.mem_sdiff.mp h).2
  have horbit (i j : Fin 6) : ∃ k : ℕ, (hexNext.symm^[k]) i = j := by
    obtain ⟨k, hk⟩ := hex_orbit_aux i j
    exact ⟨k.val, hk⟩
  have hImg : (Finset.univ : Finset (Fin 6)).image birth = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, bIn i⟩
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (cycle_entry_cover hexNext T horbit hno hx)
      change x ∈ T (i + 1) \ T i at hi
      have q := hb (i + 1)
      rw [hex_next_prev] at q
      rw [q, Finset.mem_singleton] at hi
      exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_univ _, hi.symm⟩
  have hinj : Function.Injective birth := by
    have H : ((Finset.univ : Finset (Fin 6)).image birth).card =
        (Finset.univ : Finset (Fin 6)).card := by rw [hImg, h6]; decide
    exact fun _ _ => Finset.card_image_iff.mp H (Finset.mem_univ _) (Finset.mem_univ _)
  have birthUnique (i j : Fin 6) (hx : birth i ∈ T j) (hn : birth i ∉ T (j - 1)) : j = i := by
    have hmem := Finset.mem_sdiff.mpr ⟨hx, hn⟩
    rw [hb, Finset.mem_singleton] at hmem
    exact (hinj hmem).symm
  have hRuns (i : Fin 6) : ∃ n : Fin 6, 1 ≤ n.val ∧ ∀ j,
      birth i ∈ T j ↔ (j - i).val < n.val := by
    let b : Fin 6 → Fin 2 := fun j => if birth i ∈ T j then 1 else 0
    have hu : UniqueEntry b i := by
      refine ⟨by simp [b, bIn], by simp [b, bOut], ?_⟩
      intro j h1 h2
      exact birthUnique i j (by by_contra h; simp [b, h] at h1)
        (by intro h; simp [b, h] at h2)
    obtain ⟨n, h0, hh⟩ := bool_single_entry b i hu
    exact ⟨n, h0, fun j => by by_cases hm : birth i ∈ T j <;> simpa [b, hm] using hh j⟩
  let n (i : Fin 6) := (hRuns i).choose
  have hn (i : Fin 6) := (hRuns i).choose_spec.1
  have occ (i j : Fin 6) := (hRuns i).choose_spec.2 j
  have lower (i : Fin 6) : 2 ≤ (n i).val := by
    by_contra! h
    have h1 : (n i).val = 1 := by have hh := hn i; change 1 ≤ (n i).val at hh; omega
    obtain ⟨h2, h3, h4⟩ := hex_pred_succ_nonadj i
    have hp := hadj (i - 1)
    rw [hex_prev_succ] at hp
    apply no_single_middle (ht i) hp (hadj i) (hfar _ _ h2 h3 h4) (bIn i) (bOut i)
    intro hx
    have q := (occ i (i + 1)).mp hx
    rw [(hex_differences i).2.2, h1] at q
    omega
  have upper (i : Fin 6) : (n i).val ≤ 4 := by
    by_contra! h
    have h5 : (n i).val = 5 := by have hh := (n i).isLt; omega
    obtain ⟨eq, h1, h2, h3⟩ := hex_skip i
    have hp := hadj (i - 2)
    rw [eq] at hp
    have hq := hadj (i - 1)
    rw [hex_prev_succ] at hq
    have hA : birth i ∈ T (i - 2) := (occ i (i - 2)).mpr (by rw [(hex_differences i).1, h5]; decide)
    exact no_single_gap (ht (i - 1)) hp hq (hfar _ _ h1 h2 h3) hA (bOut i) (bIn i)
  let l : Fin 6 ↪ X := ⟨birth, hinj⟩
  let L (i : Fin 6) : Fin 3 := ⟨(n i).val - 2, by
    have h := upper i; omega⟩
  have hLen (i : Fin 6) : 2 + (L i).val = (n i).val := by
    have h := lower i
    change 2 + ((n i).val - 2) = (n i).val
    omega
  refine ⟨l, L, ?_⟩
  intro j
  ext x
  constructor
  · intro hx
    have hU : x ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
    rw [← hImg] at hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
    simpa [bandFace, hLen] using (occ i j).mp hx
  · intro hx
    obtain ⟨i, hi, hEq⟩ := Finset.mem_map.mp hx
    have hlt : (j - i).val < (n i).val := by simpa [bandFace, hLen] using hi
    rw [← hEq]
    exact (occ i j).mpr hlt

#print axioms carrier_one_band_normal_form

end TruthMines.ShortLinkReconstruction
