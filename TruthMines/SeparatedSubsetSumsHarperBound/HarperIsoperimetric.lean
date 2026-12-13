/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Tactic

/-!
# Harper's Vertex-Isoperimetric Theorem on the Hypercube

This module proves Harper's vertex-isoperimetric theorem on `{0, 1}^m` (represented as
`Finset (Fin m)`): for every family `𝒜 : Finset (Finset (Fin m))`, its closed hypercube
neighborhood `closedNbhd 𝒜` (sets at symmetric-difference distance at most `1` from `𝒜`) satisfies

`harperCascade m #𝒜 ≤ #(closedNbhd 𝒜)`,

where `harperCascade m s` is the exact binomial-ball + Kruskal-Katona cascade function.
We establish this directly in pure kernel via minimal-`(#U + #V)` UV-compression:
`closedNbhd (𝓒 U V 𝒜) ⊆ 𝓒 U V (closedNbhd 𝒜)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SeparatedSubsetSumsHarperBound

open Finset
open scoped FinsetFamily

/-- The hypercube bandwidth sequence `H_n = ∑_{j=0}^{n-1} C(j, ⌊j/2⌋)`
(Harper 1966; Costa-Della Fiore 2026; Notik 2026). -/
def harperH (n : ℕ) : ℕ :=
  ∑ j ∈ range n, Nat.choose j (j / 2)

@[simp] theorem harperH_zero : harperH 0 = 0 := rfl

theorem harperH_succ (n : ℕ) :
    harperH (n + 1) = harperH n + Nat.choose n (n / 2) := by
  simp [harperH, sum_range_succ]

/-- Recursive Kruskal-Katona lower-shadow cascade evaluator:
for `0 < r < C(curMax, k + 1)`, picks the largest `a ∈ [k, curMax)` with `C(a, k + 1) ≤ r`,
accumulates `C(a, k)`, and recurses on `(k, a, r - C(a, k + 1))`. -/
def harperCascadeAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, curMax, r, acc =>
      if r = 0 then acc
      else
        let candidates := (Ico k curMax).filter (fun a => Nat.choose a (k + 1) ≤ r)
        let a := candidates.sup id
        harperCascadeAux k a (r - Nat.choose a (k + 1)) (acc + Nat.choose a k)

/-- Exact closed-form binomial-ball + cascade formula for Harper's minimum closed-neighborhood
size `F_m(s)` on `{0, 1}^m`. -/
def harperCascade (m s : ℕ) : ℕ :=
  if s = 0 then 0
  else if 2 ^ m ≤ s then 2 ^ m
  else
    let rec findWeight (w rem : ℕ) (fuel : ℕ) : ℕ × ℕ :=
      match fuel with
      | 0 => (w, rem)
      | fuel' + 1 =>
          if w ≤ m ∧ Nat.choose m w ≤ rem then
            findWeight (w + 1) (rem - Nat.choose m w) fuel'
          else
            (w, rem)
    let wr := findWeight 0 s (m + 1)
    let w := wr.1
    let rem := wr.2
    let base := ∑ i ∈ range (min (m + 1) (w + 1)), Nat.choose m i
    if rem = 0 ∨ w = m then base
    else harperCascadeAux (m - w) m rem base

/-! ## Binary Masks and Simplicial Harper Ranking on `Finset (Fin m)` -/

/-- Integer binary mask `∑_{i ∈ A} 2^i` of a vertex `A : Finset (Fin m)`. -/
def bitMask {m : ℕ} (A : Finset (Fin m)) : ℕ :=
  ∑ i ∈ A, 2 ^ (i : ℕ)

theorem bitMask_lt_two_pow {m : ℕ} (A : Finset (Fin m)) :
    bitMask A < 2 ^ m := by
  have hsub : A ⊆ univ := subset_univ A
  calc bitMask A
      ≤ ∑ i ∈ (univ : Finset (Fin m)), 2 ^ (i : ℕ) :=
        sum_le_sum_of_subset (f := fun i : Fin m => 2 ^ (i : ℕ)) hsub
    _ = ∑ j ∈ range m, 2 ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) m]
    _ < 2 ^ m := Nat.geomSum_lt (by omega) (fun _ hx => mem_range.mp hx)

theorem bitMask_union_disjoint {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    bitMask (A ∪ B) = bitMask A + bitMask B := by
  simp [bitMask, sum_union h]

theorem bitMask_sdiff {m : ℕ} {A B : Finset (Fin m)} (h : B ⊆ A) :
    bitMask (A \ B) = bitMask A - bitMask B := by
  have hunion : (A \ B) ∪ B = A := sdiff_union_of_subset h
  have hdisj : Disjoint (A \ B) B := disjoint_sdiff_self_left
  have hsum := bitMask_union_disjoint hdisj
  rw [hunion] at hsum
  omega

theorem two_pow_max_le_bitMask {m : ℕ} {A : Finset (Fin m)} (hA : A.Nonempty) :
    2 ^ ((A.max' hA : Fin m) : ℕ) ≤ bitMask A :=
  single_le_sum (f := fun i : Fin m => 2 ^ (i : ℕ)) (fun _ _ => Nat.zero_le _) (max'_mem A hA)

theorem bitMask_lt_two_pow_of_forall_lt {m : ℕ} {A : Finset (Fin m)} {k : ℕ}
    (hk : ∀ i ∈ A, (i : ℕ) < k) :
    bitMask A < 2 ^ k := by
  have hmap : bitMask A = ∑ j ∈ A.image Fin.val, 2 ^ j := by
    rw [bitMask, sum_image (fun a _ b _ h => Fin.ext h)]
  rw [hmap]
  have hsub : A.image Fin.val ⊆ range k := by
    intro j hj
    rcases mem_image.mp hj with ⟨i, hi, rfl⟩
    exact mem_range.mpr (hk i hi)
  calc ∑ j ∈ A.image Fin.val, 2 ^ j
      ≤ ∑ j ∈ range k, 2 ^ j := sum_le_sum_of_subset (f := fun j => 2 ^ j) hsub
    _ < 2 ^ k := Nat.geomSum_lt (by omega) (fun _ hx => mem_range.mp hx)

theorem bitMask_lt_iff_max_lt {m : ℕ} {U V : Finset (Fin m)}
    (hd : Disjoint U V) (hU : U.Nonempty) (hV : V.Nonempty) :
    bitMask V < bitMask U ↔ V.max' hV < U.max' hU := by
  constructor
  · intro hlt
    by_contra hge
    have hge' : U.max' hU ≤ V.max' hV := le_of_not_gt hge
    have hne : U.max' hU ≠ V.max' hV := by
      intro heq
      exact Finset.disjoint_left.mp hd (max'_mem U hU) (heq ▸ max'_mem V hV)
    have hlt_max : (U.max' hU : ℕ) < (V.max' hV : ℕ) :=
      Fin.lt_def.mp (lt_of_le_of_ne hge' hne)
    have hub : bitMask U < 2 ^ (V.max' hV : ℕ) :=
      bitMask_lt_two_pow_of_forall_lt (fun i hi =>
        lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (le_max' U i hi)) hlt_max)
    have hlb : 2 ^ (V.max' hV : ℕ) ≤ bitMask V := two_pow_max_le_bitMask hV
    omega
  · intro hmax
    have hlt_max : (V.max' hV : ℕ) < (U.max' hU : ℕ) := Fin.lt_def.mp hmax
    have hub : bitMask V < 2 ^ (U.max' hU : ℕ) :=
      bitMask_lt_two_pow_of_forall_lt (fun i hi =>
        lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (le_max' V i hi)) hlt_max)
    have hlb : 2 ^ (U.max' hU : ℕ) ≤ bitMask U := two_pow_max_le_bitMask hU
    omega

theorem bitMask_injective (m : ℕ) : Function.Injective (bitMask (m := m)) := by
  intro A B hAB
  by_contra hne
  have hdiff : (A \ B).Nonempty ∨ (B \ A).Nonempty := by
    by_cases h1 : A ⊆ B
    · right
      exact sdiff_nonempty.mpr (fun h2 => hne (Subset.antisymm h1 h2))
    · left
      exact sdiff_nonempty.mpr h1
  have heq_sdiff : bitMask (A \ B) = bitMask (B \ A) := by
    have hA : bitMask A = bitMask (A \ B) + bitMask (A ∩ B) := by
      rw [← bitMask_union_disjoint (disjoint_sdiff_inter A B), sdiff_union_inter]
    have hB : bitMask B = bitMask (B \ A) + bitMask (A ∩ B) := by
      rw [inter_comm, ← bitMask_union_disjoint (disjoint_sdiff_inter B A), sdiff_union_inter]
    omega
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rcases (A \ B).eq_empty_or_nonempty with he1 | hne1
  · rcases hdiff with h1 | hne2
    · exact absurd he1 h1.ne_empty
    · have hzero : bitMask (B \ A) = 0 := by simpa [he1, bitMask] using heq_sdiff.symm
      have hpos := Nat.two_pow_pos ((B \ A).max' hne2 : ℕ)
      have hle := two_pow_max_le_bitMask hne2
      omega
  · rcases (B \ A).eq_empty_or_nonempty with he2 | hne2
    · have hzero : bitMask (A \ B) = 0 := by simpa [he2, bitMask] using heq_sdiff
      have hpos := Nat.two_pow_pos ((A \ B).max' hne1 : ℕ)
      have hle := two_pow_max_le_bitMask hne1
      omega
    · rcases lt_trichotomy ((A \ B).max' hne1) ((B \ A).max' hne2) with hlt | heq | hgt
      · have := (bitMask_lt_iff_max_lt hdisj.symm hne2 hne1).mpr hlt
        omega
      · exact Finset.disjoint_left.mp hdisj (max'_mem _ hne1) (heq ▸ max'_mem _ hne2)
      · have := (bitMask_lt_iff_max_lt hdisj hne1 hne2).mpr hgt
        omega

/-- Strict integer ranking key for Harper's simplicial order `(cardinality, -bitMask)`:
smaller cardinality comes first; within equal cardinality, larger `bitMask` comes first. -/
def harperKey {m : ℕ} (A : Finset (Fin m)) : ℕ :=
  #A * 2 ^ m + (2 ^ m - 1 - bitMask A)

theorem harperKey_injective (m : ℕ) : Function.Injective (harperKey (m := m)) := by
  intro A B h
  have hA := bitMask_lt_two_pow A
  have hB := bitMask_lt_two_pow B
  dsimp [harperKey] at h
  have hdivA : (#A * 2 ^ m + (2 ^ m - 1 - bitMask A)) / 2 ^ m = #A := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
  have hdivB : (#B * 2 ^ m + (2 ^ m - 1 - bitMask B)) / 2 ^ m = #B := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
  have hcard : #A = #B := by rw [← hdivA, h, hdivB]
  rw [hcard] at h
  have hmask : bitMask A = bitMask B := by omega
  exact bitMask_injective m hmask

theorem harperKey_lt_iff {m : ℕ} {A B : Finset (Fin m)} :
    harperKey A < harperKey B ↔ #A < #B ∨ (#A = #B ∧ bitMask B < bitMask A) := by
  have hA := bitMask_lt_two_pow A
  have hB := bitMask_lt_two_pow B
  dsimp [harperKey]
  constructor
  · intro hlt
    rcases lt_trichotomy #A #B with h1 | h2 | h3
    · exact Or.inl h1
    · right
      refine ⟨h2, ?_⟩
      rw [h2] at hlt
      omega
    · exfalso
      have hle : (#B + 1) * 2 ^ m ≤ #A * 2 ^ m := Nat.mul_le_mul_right _ h3
      have : #B * 2 ^ m + (2 ^ m - 1 - bitMask B) < (#B + 1) * 2 ^ m := by
        rw [add_mul, one_mul]
        omega
      omega
  · rintro (h1 | ⟨h2, h3⟩)
    · have hle : (#A + 1) * 2 ^ m ≤ #B * 2 ^ m := Nat.mul_le_mul_right _ h1
      have : #A * 2 ^ m + (2 ^ m - 1 - bitMask A) < (#A + 1) * 2 ^ m := by
        rw [add_mul, one_mul]
        omega
      omega
    · rw [h2]
      omega

/-! ## Closed Hypercube Neighborhood and Minimal UV-Compression -/

/-- Toggle bit `i` in `A : Finset (Fin m)`. -/
def flipBit {m : ℕ} (A : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  if i ∈ A then A.erase i else insert i A

@[simp] theorem flipBit_involutive {m : ℕ} (A : Finset (Fin m)) (i : Fin m) :
    flipBit (flipBit A i) i = A := by
  by_cases hi : i ∈ A
  · simp [flipBit, hi, insert_erase hi]
  · simp [flipBit, hi, erase_insert hi]

theorem mem_flipBit_iff {m : ℕ} {A : Finset (Fin m)} {i j : Fin m} :
    j ∈ flipBit A i ↔ (j = i ↔ j ∉ A) := by
  by_cases hi : i ∈ A <;> by_cases hj : j = i <;> simp [flipBit, hi, hj]

/-- Closed vertex neighborhood `N_{Q_m}[A]` of a single vertex `A` in `Q_m`. -/
def vertexClosedNbhd {m : ℕ} (A : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  insert A (univ.image (flipBit A))

theorem self_mem_vertexClosedNbhd {m : ℕ} (A : Finset (Fin m)) :
    A ∈ vertexClosedNbhd A :=
  mem_insert_self A _

theorem flipBit_mem_vertexClosedNbhd {m : ℕ} (A : Finset (Fin m)) (i : Fin m) :
    flipBit A i ∈ vertexClosedNbhd A :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem vertexClosedNbhd_symm {m : ℕ} {A B : Finset (Fin m)} :
    B ∈ vertexClosedNbhd A ↔ A ∈ vertexClosedNbhd B := by
  suffices ∀ (X Y : Finset (Fin m)), Y ∈ vertexClosedNbhd X → X ∈ vertexClosedNbhd Y from
    ⟨this A B, this B A⟩
  intro X Y h
  rcases mem_insert.mp h with rfl | h'
  · exact self_mem_vertexClosedNbhd Y
  · rcases mem_image.mp h' with ⟨i, -, rfl⟩
    have := flipBit_mem_vertexClosedNbhd (flipBit X i) i
    rwa [flipBit_involutive] at this

/-- Closed hypercube neighborhood `N_{Q_m}[𝒜] = ⋃_{A ∈ 𝒜} N_{Q_m}[A]` of a family `𝒜`. -/
def closedNbhd {m : ℕ} (𝒜 : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  𝒜.biUnion vertexClosedNbhd

theorem mem_closedNbhd {m : ℕ} {𝒜 : Finset (Finset (Fin m))} {Y : Finset (Fin m)} :
    Y ∈ closedNbhd 𝒜 ↔ ∃ Z ∈ 𝒜, Y = Z ∨ ∃ i : Fin m, Y = flipBit Z i := by
  simp only [closedNbhd, mem_biUnion, vertexClosedNbhd, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨Z, hZ, hY | ⟨i, hY⟩⟩
    · exact ⟨Z, hZ, Or.inl hY⟩
    · exact ⟨Z, hZ, Or.inr ⟨i, hY.symm⟩⟩
  · rintro ⟨Z, hZ, hY | ⟨i, hY⟩⟩
    · exact ⟨Z, hZ, Or.inl hY⟩
    · exact ⟨Z, hZ, Or.inr ⟨i, hY.symm⟩⟩

theorem subset_closedNbhd {m : ℕ} (𝒜 : Finset (Finset (Fin m))) :
    𝒜 ⊆ closedNbhd 𝒜 := fun Z hZ =>
  mem_closedNbhd.mpr ⟨Z, hZ, Or.inl rfl⟩

/-- A disjoint pair `(U, V)` is a useful Harper compression if replacing `V` by `U` strictly
decreases `harperKey` (i.e. `#U < #V`, or `#U = #V` and `bitMask V < bitMask U`). -/
def UsefulHarper {m : ℕ} (U V : Finset (Fin m)) : Prop :=
  Disjoint U V ∧ (#U < #V ∨ (#U = #V ∧ bitMask V < bitMask U))

instance instDecidableUsefulHarper {m : ℕ} (U V : Finset (Fin m)) :
    Decidable (UsefulHarper U V) := by
  unfold UsefulHarper
  infer_instance

theorem UsefulHarper.nonempty_right {m : ℕ} {U V : Finset (Fin m)} (h : UsefulHarper U V) :
    V.Nonempty := by
  rcases h.2 with hcard | ⟨hcard, hmask⟩
  · exact card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
  · by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hUempty : U = ∅ := card_eq_zero.mp (by simpa [hempty] using hcard)
    simp [hempty, hUempty, bitMask] at hmask

theorem harperKey_compress_lt {m : ℕ} {U V X : Finset (Fin m)}
    (hUV : UsefulHarper U V) (hne : UV.compress U V X ≠ X) :
    harperKey (UV.compress U V X) < harperKey X := by
  have hcond : Disjoint U X ∧ V ⊆ X := by
    unfold UV.compress at hne
    split_ifs at hne with hc
    · exact hc
    · exact False.elim (hne rfl)
  rw [UV.compress_of_disjoint_of_le hcond.1 hcond.2]
  change harperKey ((X ∪ U) \ V) < harperKey X
  rw [harperKey_lt_iff]
  have hVsub : V ⊆ X ∪ U := hcond.2.trans subset_union_left
  have hcard : #((X ∪ U) \ V) + #V = #X + #U := by
    rw [card_sdiff_add_card_eq_card hVsub, card_union_of_disjoint hcond.1.symm]
  rcases hUV.2 with hlt | ⟨heq, hmask⟩
  · left
    omega
  · right
    refine ⟨by omega, ?_⟩
    have hm1 : bitMask ((X ∪ U) \ V) = bitMask (X ∪ U) - bitMask V := bitMask_sdiff hVsub
    have hm2 : bitMask (X ∪ U) = bitMask X + bitMask U := bitMask_union_disjoint hcond.1.symm
    have hm3 : bitMask V ≤ bitMask X :=
      sum_le_sum_of_subset (f := fun i : Fin m => 2 ^ (i : ℕ)) hcond.2
    omega

/-! ## Minimal-`(#U + #V)` UV-Compression Preserves or Decreases `#(closedNbhd 𝒜)` -/

theorem mem_compression_of_mem {m : ℕ} {U V Y : Finset (Fin m)}
    {ℱ : Finset (Finset (Fin m))} (hY : Y ∈ ℱ)
    (h : Disjoint U Y → V ⊆ Y → (Y ∪ U) \ V ∈ ℱ) :
    Y ∈ 𝓒 U V ℱ := by
  rw [UV.mem_compression]
  left
  refine ⟨hY, ?_⟩
  unfold UV.compress
  split_ifs with hc
  · exact h hc.1 hc.2
  · exact hY

theorem mem_compression_of_swap_mem {m : ℕ} {U V Y : Finset (Fin m)}
    {ℱ : Finset (Finset (Fin m))} (hUY : U ⊆ Y) (hVY : Disjoint V Y)
    (hB : (Y ∪ V) \ U ∈ ℱ) :
    Y ∈ 𝓒 U V ℱ := by
  have hmem : UV.compress U V ((Y ⊔ V) \ U) ∈ 𝓒 U V ℱ := UV.compress_mem_compression hB
  rwa [UV.compress_of_disjoint_of_le' hVY hUY] at hmem

theorem mem_of_isCompressed {m : ℕ} {U' V' W : Finset (Fin m)}
    {𝒜 : Finset (Finset (Fin m))} (hc : UV.IsCompressed U' V' 𝒜)
    (hW : W ∈ 𝒜) (hd : Disjoint U' W) (hv : V' ⊆ W) :
    (W ∪ U') \ V' ∈ 𝒜 := by
  have hW' : W ∈ 𝓒 U' V' 𝒜 := by rwa [hc.eq]
  exact UV.sup_sdiff_mem_of_mem_compression hW' hv hd

theorem usefulHarper_erase_left {m : ℕ} {U V : Finset (Fin m)} {i : Fin m}
    (hUV : UsefulHarper U V) (hi : i ∈ U) :
    UsefulHarper (U.erase i) V ∧ #(U.erase i) + #V < #U + #V := by
  have hcardU : 1 ≤ #U := card_pos.mpr ⟨i, hi⟩
  have hle : #U ≤ #V := by
    rcases hUV.2 with h1 | ⟨h2, _⟩ <;> omega
  have herase : #(U.erase i) = #U - 1 := card_erase_of_mem hi
  refine ⟨⟨hUV.1.mono_left (erase_subset i U), Or.inl (by omega)⟩, by omega⟩

theorem exists_usefulHarper_erase_both {m : ℕ} {U V : Finset (Fin m)} {i : Fin m}
    (hUV : UsefulHarper U V) (hi : i ∈ V) (hUpos : 1 ≤ #U)
    (hbig : #U < #V ∨ (#U = #V ∧ 2 ≤ #U)) :
    ∃ u₀ ∈ U, UsefulHarper (U.erase u₀) (V.erase i) ∧
      #(U.erase u₀) + #(V.erase i) < #U + #V := by
  have hUne : U.Nonempty := card_pos.mp hUpos
  have hVcard : 1 ≤ #V := card_pos.mpr ⟨i, hi⟩
  have heraseV : #(V.erase i) = #V - 1 := card_erase_of_mem hi
  rcases hbig with hlt | ⟨heq, hU2⟩
  · obtain ⟨u₀, hu₀⟩ := hUne
    have heraseU : #(U.erase u₀) = #U - 1 := card_erase_of_mem hu₀
    refine ⟨u₀, hu₀, ⟨hUV.1.mono (erase_subset u₀ U) (erase_subset i V), Or.inl (by omega)⟩,
      by omega⟩
  · let u₀ := U.min' hUne
    have hu₀ : u₀ ∈ U := min'_mem U hUne
    have heraseU : #(U.erase u₀) = #U - 1 := card_erase_of_mem hu₀
    have hlt_minmax : U.min' hUne < U.max' hUne := min'_lt_max'_of_card U (by omega)
    have humax_mem : U.max' hUne ∈ U.erase u₀ :=
      mem_erase.mpr ⟨(ne_of_lt hlt_minmax).symm, max'_mem U hUne⟩
    have hU'ne : (U.erase u₀).Nonempty := ⟨U.max' hUne, humax_mem⟩
    have hV'ne : (V.erase i).Nonempty := card_pos.mp (by omega)
    have hVne : V.Nonempty := ⟨i, hi⟩
    have hmaskUV : bitMask V < bitMask U := by
      rcases hUV.2 with h1 | ⟨_, hm⟩
      · omega
      · exact hm
    have hmaxVU : V.max' hVne < U.max' hUne :=
      (bitMask_lt_iff_max_lt hUV.1 hUne hVne).mp hmaskUV
    have hmaxV'U' : (V.erase i).max' hV'ne < (U.erase u₀).max' hU'ne := by
      calc (V.erase i).max' hV'ne
          ≤ V.max' hVne := max'_subset hV'ne (erase_subset i V)
        _ < U.max' hUne := hmaxVU
        _ ≤ (U.erase u₀).max' hU'ne := le_max' (U.erase u₀) _ humax_mem
    have hdisj' : Disjoint (U.erase u₀) (V.erase i) :=
      hUV.1.mono (erase_subset u₀ U) (erase_subset i V)
    have hmask' : bitMask (V.erase i) < bitMask (U.erase u₀) :=
      (bitMask_lt_iff_max_lt hdisj' hU'ne hV'ne).mpr hmaxV'U'
    refine ⟨u₀, hu₀, ⟨hdisj', Or.inr ⟨by omega, hmask'⟩⟩, by omega⟩

private theorem sdiff_erase_union_eq {m : ℕ} (X U V : Finset (Fin m)) (i : Fin m)
    (hiX : i ∈ X) (hiU : i ∈ U) :
    (X.erase i ∪ U) \ V = (X ∪ U.erase i) \ V := by
  ext j
  simp only [mem_sdiff, mem_union, mem_erase]
  grind

private theorem sdiff_insert_union_flipBit_eq {m : ℕ} (X U V : Finset (Fin m)) (i u₀ : Fin m)
    (hiV : i ∈ V) (hiNotX : i ∉ X) (hiU : i ∉ U)
    (hu₀ : u₀ ∈ U) (hu₀NotX : u₀ ∉ X) (hu₀NotV : u₀ ∉ V) :
    (insert i X ∪ U) \ V = flipBit ((X ∪ U.erase u₀) \ V.erase i) u₀ := by
  ext j
  simp only [mem_flipBit_iff, mem_sdiff, mem_union, mem_insert, mem_erase]
  grind

private theorem sdiff_flipBit_outside_eq {m : ℕ} (X U V : Finset (Fin m)) (i : Fin m)
    (hiU : i ∉ U) (hiV : i ∉ V) :
    (flipBit X i ∪ U) \ V = flipBit ((X ∪ U) \ V) i := by
  ext j
  simp only [mem_flipBit_iff, mem_sdiff, mem_union]
  grind

private theorem sdiff_swap_erase_eq {m : ℕ} (X U V : Finset (Fin m)) (i : Fin m)
    (hUX : U ⊆ X) (hVX : Disjoint V X) (hUV : Disjoint U V) (hiU : i ∈ U) :
    (((X ∪ V) \ U) ∪ U.erase i) \ V = X.erase i := by
  have h1 : ∀ j, j ∈ U → j ∈ X := fun j h => hUX h
  have h2 : ∀ j, j ∈ V → j ∉ X := fun j h => Finset.disjoint_left.mp hVX h
  have h3 : ∀ j, j ∈ V → j ∉ U := fun j h => Finset.disjoint_right.mp hUV h
  ext j
  simp only [mem_sdiff, mem_union, mem_erase]
  grind

private theorem sdiff_swap_empty_erase_eq {m : ℕ} (X V : Finset (Fin m)) (i : Fin m)
    (hVX : Disjoint V X) (hiV : i ∈ V) :
    (((X ∪ V) \ ∅) ∪ ∅) \ V.erase i = insert i X := by
  have h2 : ∀ j, j ∈ V → j ∉ X := fun j h => Finset.disjoint_left.mp hVX h
  ext j
  simp only [mem_sdiff, mem_union, mem_erase, mem_insert, notMem_empty]
  grind

private theorem insert_eq_flipBit_swap_erase {m : ℕ} (X U V : Finset (Fin m)) (i u₀ : Fin m)
    (hUX : U ⊆ X) (hVX : Disjoint V X) (hUV : Disjoint U V)
    (hiV : i ∈ V) (_hiU : i ∉ U) (hu₀ : u₀ ∈ U) :
    insert i X = flipBit ((((X ∪ V) \ U) ∪ U.erase u₀) \ V.erase i) u₀ := by
  have h1 : ∀ j, j ∈ U → j ∈ X := fun j h => hUX h
  have h2 : ∀ j, j ∈ V → j ∉ X := fun j h => Finset.disjoint_left.mp hVX h
  have h3 : ∀ j, j ∈ U → j ∉ V := fun j h => Finset.disjoint_left.mp hUV h
  ext j
  simp only [mem_flipBit_iff, mem_sdiff, mem_union, mem_erase, mem_insert]
  grind

/-- Key Bollobás-Leader compression inclusion: at any minimal-`(#U + #V)` useful Harper pair
`(U, V)`, compressing `𝒜` first and taking the closed neighborhood lands inside the compression
of `closedNbhd 𝒜`. -/
theorem closedNbhd_compression_subset {m : ℕ} {U V : Finset (Fin m)}
    {𝒜 : Finset (Finset (Fin m))} (hUV : UsefulHarper U V)
    (hmin : ∀ U' V' : Finset (Fin m), UsefulHarper U' V' →
      #U' + #V' < #U + #V → UV.IsCompressed U' V' 𝒜) :
    closedNbhd (𝓒 U V 𝒜) ⊆ 𝓒 U V (closedNbhd 𝒜) := by
  intro Y hY
  rcases mem_closedNbhd.mp hY with ⟨X, hXcomp, hYX⟩
  by_cases hXin : X ∈ 𝒜
  · have hYnb : Y ∈ closedNbhd 𝒜 := mem_closedNbhd.mpr ⟨X, hXin, hYX⟩
    refine mem_compression_of_mem hYnb (fun hUY hVY => ?_)
    rcases hYX with rfl | ⟨i, rfl⟩
    · exact subset_closedNbhd 𝒜 (UV.sup_sdiff_mem_of_mem_compression hXcomp hVY hUY)
    · by_cases hiU : i ∈ U
      · have hiNotY : i ∉ flipBit X i := Finset.disjoint_left.mp hUY hiU
        have hiX : i ∈ X := by by_contra hni; exact hiNotY (by simp [flipBit, hni])
        have hYeq : flipBit X i = X.erase i := by simp [flipBit, hiX]
        have hVX : V ⊆ X := hVY.trans (hYeq ▸ erase_subset i X)
        have hU'X : Disjoint (U.erase i) X := by
          rw [Finset.disjoint_left]
          intro a ha haX
          rcases mem_erase.mp ha with ⟨hane, haU⟩
          exact Finset.disjoint_left.mp hUY haU (by simp [hYeq, mem_erase, hane, haX])
        obtain ⟨hUV', hsz'⟩ := usefulHarper_erase_left hUV hiU
        have hZ : (X ∪ U.erase i) \ V ∈ 𝒜 :=
          mem_of_isCompressed (hmin _ _ hUV' hsz') hXin hU'X hVX
        rw [hYeq, sdiff_erase_union_eq X U V i hiX hiU]
        exact subset_closedNbhd 𝒜 hZ
      · by_cases hiV : i ∈ V
        · have hiY : i ∈ flipBit X i := hVY hiV
          have hiNotX : i ∉ X := fun hiX => by simp [flipBit, hiX] at hiY
          have hYeq : flipBit X i = insert i X := by simp [flipBit, hiNotX]
          have hUX : Disjoint U X := hUY.mono_right (by rw [hYeq]; exact subset_insert i X)
          have hV'X : V.erase i ⊆ X := by
            intro v hv
            rcases mem_erase.mp hv with ⟨hvne, hvV⟩
            rcases mem_insert.mp (hYeq ▸ hVY hvV) with rfl | hvX
            · exact False.elim (hvne rfl)
            · exact hvX
          rcases Nat.eq_zero_or_pos #U with hU0 | hUpos
          · have hUemp : U = ∅ := card_eq_zero.mp hU0
            have hVpos : 1 ≤ #V := card_pos.mpr ⟨i, hiV⟩
            rcases eq_or_lt_of_le hVpos with hV1 | hV2
            · have hVeq : V = {i} := by
                obtain ⟨v, hvEq⟩ := card_eq_one.mp hV1.symm
                have : i = v := mem_singleton.mp (hvEq ▸ hiV)
                subst this; exact hvEq
              have heqX' : (insert i X ∪ ∅) \ {i} = X := by
                ext j; simp only [mem_sdiff, mem_union, mem_insert, notMem_empty, or_false,
                  mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2,
                  fun hj => ⟨Or.inr hj, fun h => hiNotX (h ▸ hj)⟩⟩
              rw [hYeq, hUemp, hVeq, heqX']
              exact subset_closedNbhd 𝒜 hXin
            · have heraseV : #(V.erase i) = #V - 1 := card_erase_of_mem hiV
              have hV'pos : #(∅ : Finset (Fin m)) < #(V.erase i) := by
                rw [card_empty, heraseV]; omega
              have hUV' : UsefulHarper ∅ (V.erase i) :=
                ⟨Finset.disjoint_empty_left _, Or.inl hV'pos⟩
              have hZ : (X ∪ ∅) \ V.erase i ∈ 𝒜 :=
                mem_of_isCompressed (hmin _ _ hUV' (by rw [hUemp, card_empty, heraseV]; omega))
                  hXin (Finset.disjoint_empty_left _) hV'X
              have heqZ : (insert i X ∪ ∅) \ V = (X ∪ ∅) \ V.erase i := by
                ext j
                by_cases hji : j = i
                · rw [hji]; simp [hiV, hiNotX]
                · simp [mem_sdiff, mem_insert, mem_erase, hji]
              rw [hYeq, hUemp, heqZ]
              exact subset_closedNbhd 𝒜 hZ
          · have hleUV : #U ≤ #V := by rcases hUV.2 with h1 | ⟨h2, _⟩ <;> omega
            by_cases h11 : #U = 1 ∧ #V = 1
            · obtain ⟨u, huEq⟩ := card_eq_one.mp h11.1
              have hVeq : V = {i} := by
                obtain ⟨v, hvEq⟩ := card_eq_one.mp h11.2
                have : i = v := mem_singleton.mp (hvEq ▸ hiV)
                subst this; exact hvEq
              have huU : u ∈ U := by simp [huEq]
              have huNotX : u ∉ X := Finset.disjoint_left.mp hUX huU
              have huNeI : u ≠ i := fun h => Finset.disjoint_left.mp hUV.1 huU (h ▸ hiV)
              have heqFlip : (insert i X ∪ {u}) \ {i} = flipBit X u := by
                ext j
                simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, mem_flipBit_iff]
                grind
              rw [hYeq, huEq, hVeq, heqFlip]
              exact mem_closedNbhd.mpr ⟨X, hXin, Or.inr ⟨u, rfl⟩⟩
            · have hbig : #U < #V ∨ (#U = #V ∧ 2 ≤ #U) := by omega
              obtain ⟨u₀, hu₀, hUV', hsz'⟩ := exists_usefulHarper_erase_both hUV hiV hUpos hbig
              have hZ : (X ∪ U.erase u₀) \ V.erase i ∈ 𝒜 :=
                mem_of_isCompressed (hmin _ _ hUV' hsz')
                  hXin (hUX.mono_left (erase_subset u₀ U)) hV'X
              have hu₀NotX : u₀ ∉ X := Finset.disjoint_left.mp hUX hu₀
              have hu₀NotV : u₀ ∉ V := Finset.disjoint_left.mp hUV.1 hu₀
              rw [hYeq, sdiff_insert_union_flipBit_eq X U V i u₀ hiV hiNotX hiU hu₀ hu₀NotX hu₀NotV]
              exact mem_closedNbhd.mpr ⟨_, hZ, Or.inr ⟨u₀, rfl⟩⟩
        · have hUX : Disjoint U X := by
            rw [Finset.disjoint_left]
            intro u hu huX
            have hune : u ≠ i := fun h => hiU (h ▸ hu)
            exact Finset.disjoint_left.mp hUY hu (by rw [mem_flipBit_iff]; simp [hune, huX])
          have hVX : V ⊆ X := by
            intro v hv
            have hvne : v ≠ i := fun h => hiV (h ▸ hv)
            have hvY := hVY hv
            rw [mem_flipBit_iff] at hvY
            simpa [hvne] using hvY
          have hX' : (X ∪ U) \ V ∈ 𝒜 := UV.sup_sdiff_mem_of_mem_compression hXcomp hVX hUX
          rw [sdiff_flipBit_outside_eq X U V i hiU hiV]
          exact mem_closedNbhd.mpr ⟨_, hX', Or.inr ⟨i, rfl⟩⟩
  · have hUX : U ⊆ X := UV.le_of_mem_compression_of_notMem hXcomp hXin
    have hVX : Disjoint V X := UV.disjoint_of_mem_compression_of_notMem hXcomp hXin
    have hXstar : (X ∪ V) \ U ∈ 𝒜 :=
      UV.sup_sdiff_mem_of_mem_compression_of_notMem hXcomp hXin
    rcases hYX with rfl | ⟨i, rfl⟩
    · exact mem_compression_of_swap_mem hUX hVX (subset_closedNbhd 𝒜 hXstar)
    · by_cases hiU : i ∈ U
      · have hiX : i ∈ X := hUX hiU
        have hYeq : flipBit X i = X.erase i := by simp [flipBit, hiX]
        have hNotVY : ¬ (V ⊆ flipBit X i) := by
          obtain ⟨v, hv⟩ := hUV.nonempty_right
          exact fun hsub => Finset.disjoint_left.mp hVX hv (erase_subset i X (hYeq ▸ hsub hv))
        obtain ⟨hUV', hsz'⟩ := usefulHarper_erase_left hUV hiU
        have hVsubXstar : V ⊆ (X ∪ V) \ U := subset_sdiff.mpr ⟨subset_union_right, hUV.1.symm⟩
        have hU'disjXstar : Disjoint (U.erase i) ((X ∪ V) \ U) :=
          disjoint_of_subset_left (erase_subset i U) disjoint_sdiff_self_right
        have hZ : (((X ∪ V) \ U) ∪ U.erase i) \ V ∈ 𝒜 :=
          mem_of_isCompressed (hmin _ _ hUV' hsz') hXstar hU'disjXstar hVsubXstar
        rw [sdiff_swap_erase_eq X U V i hUX hVX hUV.1 hiU, ← hYeq] at hZ
        exact mem_compression_of_mem (subset_closedNbhd 𝒜 hZ)
          (fun _ hVY => False.elim (hNotVY hVY))
      · by_cases hiV : i ∈ V
        · have hiNotX : i ∉ X := Finset.disjoint_left.mp hVX hiV
          have hYeq : flipBit X i = insert i X := by simp [flipBit, hiNotX]
          rcases Nat.eq_zero_or_pos #U with hU0 | hUpos
          · have hUemp : U = ∅ := card_eq_zero.mp hU0
            have hVpos : 1 ≤ #V := card_pos.mpr ⟨i, hiV⟩
            rcases eq_or_lt_of_le hVpos with hV1 | hV2
            · have hVeq : V = {i} := by
                obtain ⟨v, hvEq⟩ := card_eq_one.mp hV1.symm
                have : i = v := mem_singleton.mp (hvEq ▸ hiV)
                subst this; exact hvEq
              have hXstarEq : (X ∪ V) \ U = insert i X := by
                ext j; simp only [hVeq, hUemp, mem_sdiff, mem_union, mem_singleton, notMem_empty,
                  not_false_eq_true, and_true, mem_insert]
                exact or_comm
              have hYinA : flipBit X i ∈ 𝒜 := by rwa [hYeq, ← hXstarEq]
              refine mem_compression_of_mem (subset_closedNbhd 𝒜 hYinA) (fun _ _ => ?_)
              have hback : (insert i X ∪ ∅) \ {i} = flipBit (insert i X) i := by
                ext j
                by_cases hji : j = i
                · rw [hji]; simp [flipBit]
                · simp [flipBit, hji]
              rw [hYeq, hUemp, hVeq, hback]
              exact mem_closedNbhd.mpr ⟨insert i X, hXstarEq ▸ hXstar, Or.inr ⟨i, rfl⟩⟩
            · have heraseV : #(V.erase i) = #V - 1 := card_erase_of_mem hiV
              have hV'pos : #(∅ : Finset (Fin m)) < #(V.erase i) := by
                rw [card_empty, heraseV]; omega
              have hUV' : UsefulHarper ∅ (V.erase i) :=
                ⟨Finset.disjoint_empty_left _, Or.inl hV'pos⟩
              have hV'sub : V.erase i ⊆ (X ∪ V) \ U :=
                (erase_subset i V).trans (subset_sdiff.mpr ⟨subset_union_right, hUV.1.symm⟩)
              have hZ : (((X ∪ V) \ U) ∪ ∅) \ V.erase i ∈ 𝒜 :=
                mem_of_isCompressed (hmin _ _ hUV' (by rw [hUemp, card_empty, heraseV]; omega))
                  hXstar (Finset.disjoint_empty_left _) hV'sub
              have hZ' : flipBit X i ∈ 𝒜 := by
                have h1 := hZ
                rw [hUemp, sdiff_swap_empty_erase_eq X V i hVX hiV, ← hYeq] at h1
                exact h1
              have hNotVY : ¬ (V ⊆ flipBit X i) := by
                intro hsub
                obtain ⟨w, hw⟩ := card_pos.mp (by rw [heraseV]; omega : 0 < #(V.erase i))
                rcases mem_erase.mp hw with ⟨hwne, hwV⟩
                rcases mem_insert.mp (hYeq ▸ hsub hwV) with rfl | hwX
                · exact hwne rfl
                · exact Finset.disjoint_left.mp hVX hwV hwX
              exact mem_compression_of_mem (subset_closedNbhd 𝒜 hZ')
                (fun _ hVY => False.elim (hNotVY hVY))
          · obtain ⟨u₁, hu₁⟩ := card_pos.mp hUpos
            have hNotDisjUY : ¬ Disjoint U (flipBit X i) := fun hd =>
              Finset.disjoint_left.mp hd hu₁ (by rw [hYeq]; exact mem_insert_of_mem (hUX hu₁))
            by_cases h11 : #U = 1 ∧ #V = 1
            · obtain ⟨u, huEq⟩ := card_eq_one.mp h11.1
              have hVeq : V = {i} := by
                obtain ⟨v, hvEq⟩ := card_eq_one.mp h11.2
                have : i = v := mem_singleton.mp (hvEq ▸ hiV)
                subst this; exact hvEq
              have huX : u ∈ X := hUX (by simp [huEq])
              have huNeI : u ≠ i := fun h => hiU (h ▸ by simp [huEq])
              have heqFlip : insert i X = flipBit ((X ∪ {i}) \ {u}) u := by
                ext j
                simp only [mem_flipBit_iff, mem_sdiff, mem_union, mem_insert, mem_singleton]
                grind
              have hYnb : flipBit X i ∈ closedNbhd 𝒜 := by
                rw [hYeq, heqFlip, ← huEq, ← hVeq]
                exact mem_closedNbhd.mpr ⟨_, hXstar, Or.inr ⟨u, rfl⟩⟩
              exact mem_compression_of_mem hYnb (fun hUY _ => False.elim (hNotDisjUY hUY))
            · have hleUV : #U ≤ #V := by rcases hUV.2 with h1 | ⟨h2, _⟩ <;> omega
              have hbig : #U < #V ∨ (#U = #V ∧ 2 ≤ #U) := by omega
              obtain ⟨u₀, hu₀, hUV', hsz'⟩ := exists_usefulHarper_erase_both hUV hiV hUpos hbig
              have hV'sub : V.erase i ⊆ (X ∪ V) \ U :=
                (erase_subset i V).trans (subset_sdiff.mpr ⟨subset_union_right, hUV.1.symm⟩)
              have hU'disj : Disjoint (U.erase u₀) ((X ∪ V) \ U) :=
                disjoint_of_subset_left (erase_subset u₀ U) disjoint_sdiff_self_right
              have hZ : (((X ∪ V) \ U) ∪ U.erase u₀) \ V.erase i ∈ 𝒜 :=
                mem_of_isCompressed (hmin _ _ hUV' hsz') hXstar hU'disj hV'sub
              have hYnb : flipBit X i ∈ closedNbhd 𝒜 := by
                rw [hYeq, insert_eq_flipBit_swap_erase X U V i u₀ hUX hVX hUV.1 hiV hiU hu₀]
                exact mem_closedNbhd.mpr ⟨_, hZ, Or.inr ⟨u₀, rfl⟩⟩
              exact mem_compression_of_mem hYnb (fun hUY _ => False.elim (hNotDisjUY hUY))
        · have hUY : U ⊆ flipBit X i := by
            intro u hu
            have hune : u ≠ i := fun h => hiU (h ▸ hu)
            rw [mem_flipBit_iff]; simp [hune, hUX hu]
          have hVY : Disjoint V (flipBit X i) := by
            rw [Finset.disjoint_left]
            intro v hv hvY
            have hvne : v ≠ i := fun h => hiV (h ▸ hv)
            rw [mem_flipBit_iff] at hvY
            exact Finset.disjoint_left.mp hVX hv (by simpa [hvne] using hvY)
          refine mem_compression_of_swap_mem hUY hVY ?_
          rw [sdiff_flipBit_outside_eq X V U i hiV hiU]
          exact mem_closedNbhd.mpr ⟨_, hXstar, Or.inr ⟨i, rfl⟩⟩

/-! ## Terminating Iterated Compression and Harper Initial Segments -/

/-- Total Harper ranking measure of a family `𝒜`, which strictly decreases on every nontrivial
useful Harper compression. -/
def familyHarperMeasure {m : ℕ} (𝒜 : Finset (Finset (Fin m))) : ℕ :=
  ∑ A ∈ 𝒜, harperKey A

theorem familyHarperMeasure_compression_lt {m : ℕ} {U V : Finset (Fin m)}
    {𝒜 : Finset (Finset (Fin m))} (hUV : UsefulHarper U V) (hne : 𝓒 U V 𝒜 ≠ 𝒜) :
    familyHarperMeasure (𝓒 U V 𝒜) < familyHarperMeasure 𝒜 := by
  rw [UV.compression] at hne ⊢
  have hq : ∀ Q ∈ {A ∈ 𝒜 | UV.compress U V A ∉ 𝒜}, UV.compress U V Q ≠ Q := by
    intro Q hQ heq
    rcases mem_filter.mp hQ with ⟨hQ1, hQ2⟩
    rw [heq] at hQ2
    exact hQ2 hQ1
  have huA : {A ∈ 𝒜 | UV.compress U V A ∈ 𝒜} ∪ {A ∈ 𝒜 | UV.compress U V A ∉ 𝒜} = 𝒜 :=
    filter_union_filter_not_eq _ _
  have hne₂ : {A ∈ 𝒜 | UV.compress U V A ∉ 𝒜}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [filter_image, hemp, image_empty, union_empty] at hne
    rw [hemp, union_empty] at huA
    exact hne huA
  rw [familyHarperMeasure, familyHarperMeasure, sum_union UV.compress_disjoint]
  conv_rhs => rw [← huA]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  exact sum_lt_sum_of_nonempty hne₂ (fun A hA => harperKey_compress_lt hUV (hq A hA))

/-- A family `ℐ` is a Harper initial segment if it is downward-closed with respect to `harperKey`. -/
def IsHarperInitSeg {m : ℕ} (ℐ : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ ℐ, ∀ B : Finset (Fin m), harperKey B < harperKey A → B ∈ ℐ

theorem isHarperInitSeg_of_all_compressed {m : ℕ} {ℬ : Finset (Finset (Fin m))}
    (h : ∀ U V : Finset (Fin m), UsefulHarper U V → UV.IsCompressed U V ℬ) :
    IsHarperInitSeg ℬ := by
  intro A hA B hBA
  by_contra hB
  have hUV : UsefulHarper (B \ A) (A \ B) := by
    refine ⟨disjoint_sdiff_sdiff, ?_⟩
    have hcA : #(A \ B) + #(A ∩ B) = #A := card_sdiff_add_card_inter A B
    have hcB : #(B \ A) + #(A ∩ B) = #B := by
      rw [inter_comm]; exact card_sdiff_add_card_inter B A
    have hmA : bitMask A = bitMask (A \ B) + bitMask (A ∩ B) := by
      rw [← bitMask_union_disjoint (disjoint_sdiff_inter A B), sdiff_union_inter]
    have hmB : bitMask B = bitMask (B \ A) + bitMask (A ∩ B) := by
      rw [inter_comm, ← bitMask_union_disjoint (disjoint_sdiff_inter B A), sdiff_union_inter]
    rcases harperKey_lt_iff.mp hBA with hlt | ⟨heq, hmask⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  have hmem : UV.compress (B \ A) (A \ B) A ∈ 𝓒 (B \ A) (A \ B) ℬ :=
    UV.compress_mem_compression hA
  rw [UV.compress_sdiff_sdiff B A, (h _ _ hUV).eq] at hmem
  exact hB hmem

theorem isHarperInitSeg_total {m : ℕ} {ℐ₁ ℐ₂ : Finset (Finset (Fin m))}
    (h₁ : IsHarperInitSeg ℐ₁) (h₂ : IsHarperInitSeg ℐ₂) :
    ℐ₁ ⊆ ℐ₂ ∨ ℐ₂ ⊆ ℐ₁ := by
  by_cases hsub : ℐ₁ ⊆ ℐ₂
  · exact Or.inl hsub
  · right
    obtain ⟨A, hA1, hA2⟩ := not_subset.mp hsub
    intro B hB2
    by_cases hBA : B = A
    · exact False.elim (hA2 (hBA ▸ hB2))
    · rcases lt_trichotomy (harperKey B) (harperKey A) with hlt | heq | hgt
      · exact h₁ A hA1 B hlt
      · exact False.elim (hBA (harperKey_injective m heq))
      · exact False.elim (hA2 (h₂ B hB2 A hgt))

theorem isHarperInitSeg_eq_of_card_eq {m : ℕ} {ℐ₁ ℐ₂ : Finset (Finset (Fin m))}
    (h₁ : IsHarperInitSeg ℐ₁) (h₂ : IsHarperInitSeg ℐ₂) (hcard : #ℐ₁ = #ℐ₂) :
    ℐ₁ = ℐ₂ := by
  rcases isHarperInitSeg_total h₁ h₂ with hsub | hsub
  · exact eq_of_subset_of_card_le hsub (by omega)
  · exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- Iterated minimal-`(#U + #V)` UV-compression produces a fully compressed Harper initial segment
`ℬ` of the same cardinality `#ℬ = #𝒜` with `#(closedNbhd ℬ) ≤ #(closedNbhd 𝒜)`. -/
theorem exists_harperInitSeg_le_closedNbhd {m : ℕ} (𝒜 : Finset (Finset (Fin m))) :
    ∃ ℬ : Finset (Finset (Fin m)),
      #ℬ = #𝒜 ∧ #(closedNbhd ℬ) ≤ #(closedNbhd 𝒜) ∧
      (∀ U V : Finset (Fin m), UsefulHarper U V → UV.IsCompressed U V ℬ) := by
  classical
  let usable : Finset (Finset (Fin m) × Finset (Fin m)) :=
    univ.filter (fun p => UsefulHarper p.1 p.2 ∧ ¬ UV.IsCompressed p.1 p.2 𝒜)
  rcases usable.eq_empty_or_nonempty with hemp | hne
  · refine ⟨𝒜, rfl, le_rfl, fun U V hUV => ?_⟩
    by_contra hnc
    have hmem : (U, V) ∈ usable := mem_filter.mpr ⟨mem_univ _, hUV, hnc⟩
    simp [hemp] at hmem
  · obtain ⟨⟨U, V⟩, hmem, hmin_usable⟩ :=
      exists_min_image usable (fun p => #p.1 + #p.2) hne
    rcases mem_filter.mp hmem with ⟨-, hUV, hnotComp⟩
    have hmin : ∀ U' V' : Finset (Fin m), UsefulHarper U' V' →
        #U' + #V' < #U + #V → UV.IsCompressed U' V' 𝒜 := by
      intro U' V' hUV' hlt
      by_contra hnc
      exact not_le_of_gt hlt (hmin_usable (U', V') (mem_filter.mpr ⟨mem_univ _, hUV', hnc⟩))
    have hnb : #(closedNbhd (𝓒 U V 𝒜)) ≤ #(closedNbhd 𝒜) := by
      calc #(closedNbhd (𝓒 U V 𝒜))
          ≤ #(𝓒 U V (closedNbhd 𝒜)) := card_le_card (closedNbhd_compression_subset hUV hmin)
        _ = #(closedNbhd 𝒜) := UV.card_compression U V (closedNbhd 𝒜)
    have hmeas : familyHarperMeasure (𝓒 U V 𝒜) < familyHarperMeasure 𝒜 :=
      familyHarperMeasure_compression_lt hUV hnotComp
    obtain ⟨ℬ, hcard, hnb', hall⟩ := exists_harperInitSeg_le_closedNbhd (𝓒 U V 𝒜)
    exact ⟨ℬ, hcard.trans (UV.card_compression U V 𝒜), hnb'.trans hnb, hall⟩
termination_by familyHarperMeasure 𝒜

/-! ## Exact Cascade Evaluation on Harper Initial Segments -/

theorem harperCascadeAux_add_acc :
    ∀ (k curMax r acc : ℕ),
      harperCascadeAux k curMax r acc = acc + harperCascadeAux k curMax r 0
  | 0, _, _, acc => by simp [harperCascadeAux]
  | k + 1, curMax, r, acc => by
      simp only [harperCascadeAux]
      split_ifs with hr
      · omega
      · rw [harperCascadeAux_add_acc k _ _ (acc + _),
          harperCascadeAux_add_acc k _ _ (0 + _)]
        omega

/-- First `a` indices `{0, ..., a - 1}` inside `Fin m`. -/
def finPrefix (m a : ℕ) (ha : a ≤ m) : Finset (Fin m) :=
  (range a).attachFin (fun _ hj => (mem_range.mp hj).trans_le ha)

@[simp] theorem mem_finPrefix {m a : ℕ} {ha : a ≤ m} {i : Fin m} :
    i ∈ finPrefix m a ha ↔ (i : ℕ) < a := by
  simp [finPrefix]

@[simp] theorem card_finPrefix (m a : ℕ) (ha : a ≤ m) :
    #(finPrefix m a ha) = a := by
  simp [finPrefix]

theorem bitMask_lt_two_pow_iff {m a : ℕ} (E : Finset (Fin m)) :
    bitMask E < 2 ^ a ↔ ∀ i ∈ E, (i : ℕ) < a := by
  constructor
  · intro hlt i hi
    by_contra hge
    have ha : a ≤ (i : ℕ) := le_of_not_gt hge
    have h1 : 2 ^ a ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by omega) ha
    have h2 : 2 ^ (i : ℕ) ≤ bitMask E :=
      single_le_sum (f := fun j : Fin m => 2 ^ (j : ℕ)) (fun _ _ => Nat.zero_le _) hi
    omega
  · exact bitMask_lt_two_pow_of_forall_lt

theorem mem_powersetCard_finPrefix_iff {m a k : ℕ} (ha : a ≤ m) (E : Finset (Fin m)) :
    E ∈ powersetCard k (finPrefix m a ha) ↔ #E = k ∧ bitMask E < 2 ^ a := by
  rw [mem_powersetCard, bitMask_lt_two_pow_iff, and_comm]
  refine and_congr_right' ⟨fun h i hi => mem_finPrefix.mp (h hi),
    fun h i hi => mem_finPrefix.mpr (h i hi)⟩

/-- For any `bitMask`-downward-closed family `𝒞` of `k`-subsets of `finPrefix m curMax` of size
`0 < r < C(curMax, k)`, its lower shadow `∂ 𝒞` has size `harperCascadeAux k curMax r 0`. -/
theorem card_shadow_of_bitMask_initSeg :
    ∀ (k : ℕ) {m curMax r : ℕ} (hcur : curMax ≤ m) {𝒞 : Finset (Finset (Fin m))},
      1 ≤ k → 0 < r → r < Nat.choose curMax k → #𝒞 = r →
      𝒞 ⊆ powersetCard k (finPrefix m curMax hcur) →
      (∀ E ∈ 𝒞, ∀ F ∈ powersetCard k (finPrefix m curMax hcur),
        bitMask F < bitMask E → F ∈ 𝒞) →
      #(∂ 𝒞) = harperCascadeAux k curMax r 0
  | 0, _, _, _, _, _, hk, _, _, _, _, _ => by omega
  | k' + 1, m, curMax, r, hcur, 𝒞, _, hr_pos, hr_lt, hcard𝒞, hsub𝒞, hinit𝒞 => by
      have hlt_cur : k' < curMax := by
        by_contra hge
        have hcz : Nat.choose curMax (k' + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        omega
      let candidates := (Ico k' curMax).filter (fun a => Nat.choose a (k' + 1) ≤ r)
      have hk'_mem : k' ∈ candidates := by
        simp [candidates, hlt_cur]
      have hc_ne : candidates.Nonempty := ⟨k', hk'_mem⟩
      let a := candidates.sup id
      have ha_eq_max : a = candidates.max' hc_ne := by
        apply le_antisymm
        · exact Finset.sup_le (fun b hb => le_max' candidates b hb)
        · exact Finset.le_sup (f := id) (max'_mem candidates hc_ne)
      have ha_mem : a ∈ candidates := by
        rw [ha_eq_max]; exact max'_mem candidates hc_ne
      rcases mem_filter.mp ha_mem with ⟨ha_ico, ha_choose_le⟩
      rcases mem_Ico.mp ha_ico with ⟨hk'_le_a, ha_lt_cur⟩
      have hr_lt_succ : r < Nat.choose (a + 1) (k' + 1) := by
        by_cases ha1 : a + 1 < curMax
        · by_contra hge
          have hmem1 : a + 1 ∈ candidates :=
            mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ha1⟩, le_of_not_gt hge⟩
          have hle1 : a + 1 ≤ candidates.max' hc_ne := le_max' candidates (a + 1) hmem1
          rw [← ha_eq_max] at hle1
          omega
        · have heq : a + 1 = curMax := by omega
          rwa [heq]
      have hk1_le_a : k' + 1 ≤ a := by
        by_contra hlt
        have heq : a = k' := by omega
        rw [heq, Nat.choose_self] at hr_lt_succ
        omega
      have ha_le_m : a ≤ m := le_trans (le_of_lt ha_lt_cur) hcur
      have ha1_le_m : a + 1 ≤ m := le_trans ha_lt_cur hcur
      let Pa := powersetCard (k' + 1) (finPrefix m a ha_le_m)
      let Pa1 := powersetCard (k' + 1) (finPrefix m (a + 1) ha1_le_m)
      have hcard_Pa : #Pa = Nat.choose a (k' + 1) := by simp [Pa]
      have hcard_Pa1 : #Pa1 = Nat.choose (a + 1) (k' + 1) := by simp [Pa1]
      have hPa_sub_cur : Pa ⊆ powersetCard (k' + 1) (finPrefix m curMax hcur) :=
        powersetCard_mono (fun i hi => mem_finPrefix.mpr
          (lt_trans (mem_finPrefix.mp hi) ha_lt_cur))
      have hPa1_sub_cur : Pa1 ⊆ powersetCard (k' + 1) (finPrefix m curMax hcur) :=
        powersetCard_mono (fun i hi => mem_finPrefix.mpr
          (lt_of_lt_of_le (mem_finPrefix.mp hi) ha_lt_cur))
      have hPa_sub_𝒞 : Pa ⊆ 𝒞 := by
        by_contra hnsub
        obtain ⟨F, hFPa, hFn𝒞⟩ := not_subset.mp hnsub
        have hFmask : bitMask F < 2 ^ a := (mem_powersetCard_finPrefix_iff ha_le_m F).mp hFPa |>.2
        have h𝒞_sub_Pa : 𝒞 ⊆ Pa := by
          intro E hE
          have hEcur := hsub𝒞 hE
          have hEcard : #E = k' + 1 := (mem_powersetCard.mp hEcur).2
          have hFnotlt : ¬ (bitMask F < bitMask E) :=
            fun hlt => hFn𝒞 (hinit𝒞 E hE F (hPa_sub_cur hFPa) hlt)
          exact (mem_powersetCard_finPrefix_iff ha_le_m E).mpr ⟨hEcard, by omega⟩
        have hlt_card : #𝒞 < #Pa := card_lt_card ⟨h𝒞_sub_Pa, fun h => hFn𝒞 (h hFPa)⟩
        omega
      have h𝒞_sub_Pa1 : 𝒞 ⊆ Pa1 := by
        intro E hE
        by_contra hEnPa1
        have hEcur := hsub𝒞 hE
        have hEcard : #E = k' + 1 := (mem_powersetCard.mp hEcur).2
        have hEmask : 2 ^ (a + 1) ≤ bitMask E := by
          by_contra hlt
          exact hEnPa1 ((mem_powersetCard_finPrefix_iff ha1_le_m E).mpr
            ⟨hEcard, lt_of_not_ge hlt⟩)
        have hPa1_sub_𝒞 : Pa1 ⊆ 𝒞 := by
          intro F hFPa1
          have hFmask : bitMask F < 2 ^ (a + 1) :=
            (mem_powersetCard_finPrefix_iff ha1_le_m F).mp hFPa1 |>.2
          exact hinit𝒞 E hE F (hPa1_sub_cur hFPa1) (lt_of_lt_of_le hFmask hEmask)
        have hle_card : #Pa1 ≤ #𝒞 := card_le_card hPa1_sub_𝒞
        omega
      let xa : Fin m := ⟨a, ha1_le_m⟩
      have hmem_sdiff_iff : ∀ E ∈ 𝒞, E ∈ 𝒞 \ Pa ↔ xa ∈ E := by
        intro E hE
        rw [mem_sdiff]
        have hEPa1 : E ∈ Pa1 := h𝒞_sub_Pa1 hE
        rcases mem_powersetCard.mp hEPa1 with ⟨hEsub1, hEcard⟩
        refine ⟨fun ⟨_, hnPa⟩ => ?_, fun hxa => ⟨hE, fun hPa => ?_⟩⟩
        · by_contra hnxa
          apply hnPa
          refine mem_powersetCard.mpr ⟨fun i hi => mem_finPrefix.mpr ?_, hEcard⟩
          have hi1 : (i : ℕ) < a + 1 := mem_finPrefix.mp (hEsub1 hi)
          have hine : (i : ℕ) ≠ a := fun heq => hnxa ((Fin.ext heq : i = xa) ▸ hi)
          omega
        · have : (xa : ℕ) < a := mem_finPrefix.mp ((mem_powersetCard.mp hPa).1 hxa)
          simp [xa] at this
      let 𝒞' := (𝒞 \ Pa).image (fun E => E.erase xa)
      have hinj_erase : Set.InjOn (fun E : Finset (Fin m) => E.erase xa) ↑(𝒞 \ Pa) := by
        intro E₁ hE₁ E₂ hE₂ heq
        dsimp at heq
        have hx1 : xa ∈ E₁ := (hmem_sdiff_iff E₁ (mem_sdiff.mp hE₁).1).mp hE₁
        have hx2 : xa ∈ E₂ := (hmem_sdiff_iff E₂ (mem_sdiff.mp hE₂).1).mp hE₂
        rw [← insert_erase hx1, heq, insert_erase hx2]
      have hcard_𝒞' : #𝒞' = r - Nat.choose a (k' + 1) := by
        rw [card_image_of_injOn hinj_erase, card_sdiff_of_subset hPa_sub_𝒞, hcard𝒞, hcard_Pa]
      have h𝒞'_sub : 𝒞' ⊆ powersetCard k' (finPrefix m a ha_le_m) := by
        intro H hH
        rcases mem_image.mp hH with ⟨E, hEsdiff, rfl⟩
        have hE : E ∈ 𝒞 := (mem_sdiff.mp hEsdiff).1
        have hxa : xa ∈ E := (hmem_sdiff_iff E hE).mp hEsdiff
        rcases mem_powersetCard.mp (h𝒞_sub_Pa1 hE) with ⟨hEsub1, hEcard⟩
        refine mem_powersetCard.mpr ⟨fun i hi => mem_finPrefix.mpr ?_, ?_⟩
        · rcases mem_erase.mp hi with ⟨hine, hiE⟩
          have hi1 : (i : ℕ) < a + 1 := mem_finPrefix.mp (hEsub1 hiE)
          have hvalne : (i : ℕ) ≠ a := fun heq => hine (Fin.ext heq)
          omega
        · rw [card_erase_of_mem hxa, hEcard, Nat.add_sub_cancel]
      have hmem_𝒞'_iff : ∀ H ∈ powersetCard k' (finPrefix m a ha_le_m),
          H ∈ 𝒞' ↔ insert xa H ∈ 𝒞 := by
        intro H hH
        have hxa_not_H : xa ∉ H := by
          intro hmem
          have : (xa : ℕ) < a := mem_finPrefix.mp ((mem_powersetCard.mp hH).1 hmem)
          simp [xa] at this
        constructor
        · intro hH𝒞'
          rcases mem_image.mp hH𝒞' with ⟨E, hEsdiff, heq⟩
          have hE : E ∈ 𝒞 := (mem_sdiff.mp hEsdiff).1
          have hxaE : xa ∈ E := (hmem_sdiff_iff E hE).mp hEsdiff
          rwa [← heq, insert_erase hxaE]
        · intro hins
          have hnPa : insert xa H ∉ Pa := by
            intro hPa
            have : (xa : ℕ) < a :=
              mem_finPrefix.mp ((mem_powersetCard.mp hPa).1 (mem_insert_self xa H))
            simp [xa] at this
          have hmem : (insert xa H).erase xa ∈ 𝒞' :=
            mem_image_of_mem _ (mem_sdiff.mpr ⟨hins, hnPa⟩)
          rwa [erase_insert hxa_not_H] at hmem
      -- Split ∂ 𝒞 into sets without xa and sets with xa:
      let S₀ := (∂ 𝒞).filter (fun G => xa ∉ G)
      let S₁ := (∂ 𝒞).filter (fun G => xa ∈ G)
      have hdisj_S : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro G h0 h1
        exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
      have hpart_shadow : #(∂ 𝒞) = #S₀ + #S₁ := by
        rw [← card_union_of_disjoint hdisj_S]
        congr 1
        ext G
        simp only [S₀, S₁, mem_union, mem_filter]
        tauto
      have hS₀_eq : S₀ = powersetCard k' (finPrefix m a ha_le_m) := by
        ext G
        simp only [S₀, mem_filter, mem_shadow_iff_insert_mem, mem_powersetCard]
        constructor
        · rintro ⟨⟨y, hyG, hins𝒞⟩, hxaG⟩
          have hinsPa1 : insert y G ∈ Pa1 := h𝒞_sub_Pa1 hins𝒞
          rcases mem_powersetCard.mp hinsPa1 with ⟨hsub1, hcard1⟩
          refine ⟨fun i hiG => mem_finPrefix.mpr ?_, ?_⟩
          · have hi1 : (i : ℕ) < a + 1 := mem_finPrefix.mp (hsub1 (mem_insert_of_mem hiG))
            have hine : (i : ℕ) ≠ a := fun heq => hxaG ((Fin.ext heq : i = xa) ▸ hiG)
            omega
          · rw [card_insert_of_notMem hyG] at hcard1
            omega
        · rintro ⟨hGsub, hGcard⟩
          have hxaG : xa ∉ G := fun hmem => by
            have := mem_finPrefix.mp (hGsub hmem); simp [xa] at this
          have hsdiff_pos : 0 < #(finPrefix m a ha_le_m \ G) := by
            rw [card_sdiff_of_subset hGsub, card_finPrefix, hGcard]; omega
          obtain ⟨y, hy⟩ := card_pos.mp hsdiff_pos
          rcases mem_sdiff.mp hy with ⟨hyPref, hyNotG⟩
          have hinsPa : insert y G ∈ Pa := by
            refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hyPref, hGsub⟩, ?_⟩
            rw [card_insert_of_notMem hyNotG, hGcard]
          exact ⟨⟨y, hyNotG, hPa_sub_𝒞 hinsPa⟩, hxaG⟩
      have hcard_S₀ : #S₀ = Nat.choose a k' := by
        rw [hS₀_eq]; simp
      -- Evaluate harperCascadeAux (k' + 1) curMax r 0:
      have haux_unfold : harperCascadeAux (k' + 1) curMax r 0 =
          Nat.choose a k' + harperCascadeAux k' a (r - Nat.choose a (k' + 1)) 0 := by
        have hr_ne : r ≠ 0 := by omega
        show (if r = 0 then 0 else
          harperCascadeAux k' a (r - Nat.choose a (k' + 1)) (0 + Nat.choose a k')) = _
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hr_ne h)), zero_add,
          harperCascadeAux_add_acc]
      rw [hpart_shadow, hcard_S₀, haux_unfold]
      rcases Nat.eq_zero_or_pos (r - Nat.choose a (k' + 1)) with hr'0 | hr'_pos
      · -- r = C(a, k' + 1), so 𝒞 = Pa and S₁ = ∅!
        have h𝒞_eq_Pa : 𝒞 = Pa :=
          (eq_of_subset_of_card_le hPa_sub_𝒞 (by omega)).symm
        have hS₁_emp : S₁ = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro G hG
          rcases mem_filter.mp hG with ⟨hGsh, hxaG⟩
          rcases mem_shadow_iff_insert_mem.mp hGsh with ⟨y, _, hins⟩
          rw [h𝒞_eq_Pa] at hins
          have : (xa : ℕ) < a :=
            mem_finPrefix.mp ((mem_powersetCard.mp hins).1 (mem_insert_of_mem hxaG))
          simp [xa] at this
        have haux0 : harperCascadeAux k' a 0 0 = 0 := by
          cases k' <;> simp [harperCascadeAux]
        rw [hr'0, hS₁_emp, card_empty, haux0]
      · -- 0 < r' < C(a, k'), so k' ≥ 1 and S₁ = (∂ 𝒞').image (insert xa)!
        have hr'_lt : r - Nat.choose a (k' + 1) < Nat.choose a k' := by
          have hpascal : Nat.choose (a + 1) (k' + 1) =
              Nat.choose a k' + Nat.choose a (k' + 1) := by
            cases k' with
            | zero => simp; omega
            | succ k'' => rw [Nat.choose_succ_succ a (k'' + 1), add_comm]
          omega
        have hk'_pos : 1 ≤ k' := by
          by_contra hk0
          have hk0' : k' = 0 := by omega
          have h1 := hr'_lt
          have h2 := hr'_pos
          rw [hk0'] at h1 h2
          rw [Nat.choose_zero_right] at h1
          omega
        have h𝒞'_init : ∀ E' ∈ 𝒞', ∀ F' ∈ powersetCard k' (finPrefix m a ha_le_m),
            bitMask F' < bitMask E' → F' ∈ 𝒞' := by
          intro E' hE' F' hF' hlt
          have hE'sub := h𝒞'_sub hE'
          have hxaE' : xa ∉ E' := fun h => by
            have := mem_finPrefix.mp ((mem_powersetCard.mp hE'sub).1 h); simp [xa] at this
          have hxaF' : xa ∉ F' := fun h => by
            have := mem_finPrefix.mp ((mem_powersetCard.mp hF').1 h); simp [xa] at this
          have hinsE' : insert xa E' ∈ 𝒞 := (hmem_𝒞'_iff E' hE'sub).mp hE'
          have hinsF'_cur : insert xa F' ∈ powersetCard (k' + 1) (finPrefix m curMax hcur) := by
            apply hPa1_sub_cur
            rcases mem_powersetCard.mp hF' with ⟨hsub, hcard⟩
            refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr
              ⟨mem_finPrefix.mpr (by simp [xa]), fun i hi =>
                mem_finPrefix.mpr (Nat.lt_succ_of_lt (mem_finPrefix.mp (hsub hi)))⟩, ?_⟩
            rw [card_insert_of_notMem hxaF', hcard]
          have hmask_ins : bitMask (insert xa F') < bitMask (insert xa E') := by
            have hm1 : bitMask (insert xa F') = 2 ^ a + bitMask F' := by
              rw [← singleton_union, bitMask_union_disjoint (disjoint_singleton_left.mpr hxaF')]
              simp [bitMask, xa]
            have hm2 : bitMask (insert xa E') = 2 ^ a + bitMask E' := by
              rw [← singleton_union, bitMask_union_disjoint (disjoint_singleton_left.mpr hxaE')]
              simp [bitMask, xa]
            omega
          exact (hmem_𝒞'_iff F' hF').mpr (hinit𝒞 _ hinsE' _ hinsF'_cur hmask_ins)
        have hS₁_eq : S₁ = (∂ 𝒞').image (insert xa) := by
          ext G
          simp only [S₁, mem_filter, mem_image]
          constructor
          · rintro ⟨hGsh, hxaG⟩
            rcases mem_shadow_iff_insert_mem.mp hGsh with ⟨y, hyNotG, hins𝒞⟩
            have hy_ne_xa : y ≠ xa := fun heq => hyNotG (heq ▸ hxaG)
            have hxa_ins : xa ∈ insert y G := mem_insert_of_mem hxaG
            have hins_sdiff : insert y G ∈ 𝒞 \ Pa :=
              (hmem_sdiff_iff (insert y G) hins𝒞).mpr hxa_ins
            have herase_mem : (insert y G).erase xa ∈ 𝒞' :=
              mem_image_of_mem _ hins_sdiff
            have herase_eq : (insert y G).erase xa = insert y (G.erase xa) := by
              ext j; simp only [mem_erase, mem_insert]; grind
            rw [herase_eq] at herase_mem
            have hy_not_erase : y ∉ G.erase xa := fun h => hyNotG (erase_subset xa G h)
            exact ⟨G.erase xa, mem_shadow_iff_insert_mem.mpr ⟨y, hy_not_erase, herase_mem⟩,
              insert_erase hxaG⟩
          · rintro ⟨H, hHsh, rfl⟩
            rcases mem_shadow_iff_insert_mem.mp hHsh with ⟨y, hyNotH, hinsH⟩
            have hins_sub := h𝒞'_sub hinsH
            have hxa_not_insH : xa ∉ insert y H := fun h => by
              have := mem_finPrefix.mp ((mem_powersetCard.mp hins_sub).1 h); simp [xa] at this
            have hy_ne_xa : y ≠ xa := fun heq => hxa_not_insH (heq ▸ mem_insert_self y H)
            have hxa_not_H : xa ∉ H := fun h => hxa_not_insH (mem_insert_of_mem h)
            have hins_𝒞 : insert xa (insert y H) ∈ 𝒞 := (hmem_𝒞'_iff _ hins_sub).mp hinsH
            have hcomm : insert xa (insert y H) = insert y (insert xa H) := insert_comm xa y H
            rw [hcomm] at hins_𝒞
            have hy_not_ins : y ∉ insert xa H := by simp [hy_ne_xa, hyNotH]
            exact ⟨mem_shadow_iff_insert_mem.mpr ⟨y, hy_not_ins, hins_𝒞⟩, mem_insert_self xa H⟩
        have hinj_ins : Set.InjOn (insert xa) ((∂ 𝒞' : Finset (Finset (Fin m))) :
            Set (Finset (Fin m))) := by
          intro H₁ hH₁ H₂ hH₂ heq
          have hH₁' : H₁ ∈ ∂ 𝒞' := hH₁
          have hH₂' : H₂ ∈ ∂ 𝒞' := hH₂
          have hx1 : xa ∉ H₁ := by
            rcases mem_shadow_iff_insert_mem.mp hH₁' with ⟨y, _, hins1⟩
            intro h
            have := mem_finPrefix.mp
              ((mem_powersetCard.mp (h𝒞'_sub hins1)).1 (mem_insert_of_mem h))
            simp [xa] at this
          have hx2 : xa ∉ H₂ := by
            rcases mem_shadow_iff_insert_mem.mp hH₂' with ⟨y, _, hins2⟩
            intro h
            have := mem_finPrefix.mp
              ((mem_powersetCard.mp (h𝒞'_sub hins2)).1 (mem_insert_of_mem h))
            simp [xa] at this
          rw [← erase_insert hx1, heq, erase_insert hx2]
        have hcard_S₁ : #S₁ = #(∂ 𝒞') := by
          rw [hS₁_eq]
          exact Finset.card_image_of_injOn hinj_ins
        have hih := card_shadow_of_bitMask_initSeg k' ha_le_m hk'_pos hr'_pos hr'_lt
          hcard_𝒞' h𝒞'_sub h𝒞'_init
        omega

private theorem findWeight_spec (m : ℕ) :
    ∀ (fuel w rem : ℕ),
      w + fuel = m + 1 →
      (∑ i ∈ range w, Nat.choose m i) + rem < 2 ^ m →
      let wr := harperCascade.findWeight m w rem fuel
      wr.1 ≤ m ∧
      (∑ i ∈ range wr.1, Nat.choose m i) + wr.2 = (∑ i ∈ range w, Nat.choose m i) + rem ∧
      wr.2 < Nat.choose m wr.1
  | 0, w, rem, hfuel, hlt => by
      have hw : w = m + 1 := by omega
      subst hw
      have hsum : ∑ i ∈ range (m + 1), Nat.choose m i = 2 ^ m := Nat.sum_range_choose m
      omega
  | fuel' + 1, w, rem, hfuel, hlt => by
      simp only [harperCascade.findWeight]
      have hw_le : w ≤ m := by omega
      split_ifs with hcond
      · have hsum_succ : (∑ i ∈ range (w + 1), Nat.choose m i) + (rem - Nat.choose m w) =
            (∑ i ∈ range w, Nat.choose m i) + rem := by
          rw [sum_range_succ]
          omega
        have hih := findWeight_spec m fuel' (w + 1) (rem - Nat.choose m w)
          (by omega) (by omega)
        exact ⟨hih.1, hih.2.1.trans hsum_succ, hih.2.2⟩
      · have hlt_ch : rem < Nat.choose m w := by
          by_contra hge
          exact hcond ⟨hw_le, le_of_not_gt hge⟩
        exact ⟨hw_le, rfl, hlt_ch⟩

private theorem card_filter_card_lt (m w : ℕ) :
    #(univ.filter (fun A : Finset (Fin m) => #A < w)) =
      ∑ i ∈ range w, Nat.choose m i := by
  induction w with
  | zero => simp
  | succ w ih =>
      have hsplit : univ.filter (fun A : Finset (Fin m) => #A < w + 1) =
          univ.filter (fun A : Finset (Fin m) => #A < w) ∪
          univ.powersetCard w := by
        ext A
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
        omega
      have hdisj : Disjoint (univ.filter (fun A : Finset (Fin m) => #A < w))
          (univ.powersetCard w) := by
        rw [Finset.disjoint_left]
        intro A h1 h2
        have c1 := (mem_filter.mp h1).2
        have c2 := (mem_powersetCard.mp h2).2
        omega
      rw [hsplit, card_union_of_disjoint hdisj, ih, sum_range_succ, card_powersetCard,
        card_univ, Fintype.card_fin]

private theorem bitMask_add_compl {m : ℕ} (A : Finset (Fin m)) :
    bitMask A + bitMask Aᶜ = 2 ^ m - 1 := by
  have hunion : A ∪ Aᶜ = (univ : Finset (Fin m)) := union_compl A
  have hdisj : Disjoint A Aᶜ := disjoint_compl_right
  have hsum : bitMask (A ∪ Aᶜ) = bitMask A + bitMask Aᶜ := bitMask_union_disjoint hdisj
  rw [hunion] at hsum
  have hgeom : ∀ n : ℕ, ∑ i ∈ range n, 2 ^ i = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [sum_range_succ, ih, pow_succ]
        have := Nat.two_pow_pos k
        omega
  have huniv : bitMask (univ : Finset (Fin m)) = 2 ^ m - 1 := by
    change (∑ i : Fin m, 2 ^ (i : ℕ)) = 2 ^ m - 1
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) m]
    exact hgeom m
  omega

/-- Every Harper initial segment `ℐ` on `Fin m` has closed-neighborhood cardinality equal to
`harperCascade m #ℐ`. -/
theorem card_closedNbhd_of_isHarperInitSeg {m : ℕ} {ℐ : Finset (Finset (Fin m))}
    (hℐ : IsHarperInitSeg ℐ) :
    #(closedNbhd ℐ) = harperCascade m #ℐ := by
  have hle_max : #ℐ ≤ 2 ^ m := by
    calc #ℐ ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ ℐ
      _ = 2 ^ m := by simp
  rcases Nat.eq_zero_or_pos #ℐ with hs0 | hs_pos
  · have hemp : ℐ = ∅ := card_eq_zero.mp hs0
    simp [hemp, closedNbhd, harperCascade]
  · rcases eq_or_lt_of_le hle_max with hs_full | hs_lt
    · have huniv : ℐ = univ := eq_univ_of_card ℐ (by simpa using hs_full)
      have hnb_univ : closedNbhd (univ : Finset (Finset (Fin m))) = univ :=
        eq_univ_iff_forall.mpr (fun A => subset_closedNbhd univ (mem_univ A))
      simp [huniv, hnb_univ, harperCascade]
    · -- Main regime: 0 < #ℐ < 2^m.
      let wr := harperCascade.findWeight m 0 #ℐ (m + 1)
      let w := wr.1
      let rem := wr.2
      have hspec := findWeight_spec m (m + 1) 0 #ℐ (by omega) (by simpa using hs_lt)
      have hw_le_m : w ≤ m := hspec.1
      have hsum_eq : (∑ i ∈ range w, Nat.choose m i) + rem = #ℐ := by
        simpa [w, rem, wr] using hspec.2.1
      have hrem_lt : rem < Nat.choose m w := hspec.2.2
      let B_lt := univ.filter (fun A : Finset (Fin m) => #A < w)
      let B_le := univ.filter (fun A : Finset (Fin m) => #A < w + 1)
      have hcard_Blt : #B_lt = ∑ i ∈ range w, Nat.choose m i := card_filter_card_lt m w
      have hcard_Ble : #B_le = ∑ i ∈ range (w + 1), Nat.choose m i :=
        card_filter_card_lt m (w + 1)
      have hBlt_sub_ℐ : B_lt ⊆ ℐ := by
        by_contra hnsub
        obtain ⟨B, hBBlt, hBnℐ⟩ := not_subset.mp hnsub
        have hBcard : #B < w := (mem_filter.mp hBBlt).2
        have hℐ_sub_Blt : ℐ ⊆ B_lt := by
          intro A hA
          refine mem_filter.mpr ⟨mem_univ A, ?_⟩
          by_contra hge
          have hlt_BA : #B < #A := lt_of_lt_of_le hBcard (le_of_not_gt hge)
          exact hBnℐ (hℐ A hA B (harperKey_lt_iff.mpr (Or.inl hlt_BA)))
        have hlt_c : #ℐ < #B_lt := card_lt_card ⟨hℐ_sub_Blt, fun h => hBnℐ (h hBBlt)⟩
        omega
      have hℐ_sub_Ble : ℐ ⊆ B_le := by
        intro A hA
        refine mem_filter.mpr ⟨mem_univ A, ?_⟩
        by_contra hge
        have hBle_sub_ℐ : B_le ⊆ ℐ := by
          intro B hBBle
          have hBcard : #B < w + 1 := (mem_filter.mp hBBle).2
          have hlt_BA : #B < #A := lt_of_lt_of_le hBcard (le_of_not_gt hge)
          exact hℐ A hA B (harperKey_lt_iff.mpr (Or.inl hlt_BA))
        have hle_c : #B_le ≤ #ℐ := card_le_card hBle_sub_ℐ
        rw [hcard_Ble, sum_range_succ] at hle_c
        omega
      let 𝒲 := ℐ.filter (fun A => #A = w)
      have hℐ_decomp : ℐ = B_lt ∪ 𝒲 := by
        ext A
        simp only [B_lt, 𝒲, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro hA
          have hle1 : #A < w + 1 := (mem_filter.mp (hℐ_sub_Ble hA)).2
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hle1) with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨hA, heq⟩
        · rintro (hlt | ⟨hA, _⟩)
          · exact hBlt_sub_ℐ (mem_filter.mpr ⟨mem_univ A, hlt⟩)
          · exact hA
      have hdisj_BW : Disjoint B_lt 𝒲 := by
        rw [Finset.disjoint_left]
        intro A h1 h2
        have c1 := (mem_filter.mp h1).2
        have c2 := (mem_filter.mp h2).2
        omega
      have hcard_𝒲 : #𝒲 = rem := by
        have hc : #ℐ = #B_lt + #𝒲 := by rw [hℐ_decomp, card_union_of_disjoint hdisj_BW]
        omega
      have hw_lt_m_or_eq : min (m + 1) (w + 1) = w + 1 := Nat.min_eq_right (by omega)
      -- Closed neighborhood of B_lt when w ≥ 1 is B_le:
      have hnb_Blt : 1 ≤ w → closedNbhd B_lt = B_le := by
        intro hw1
        ext C
        simp only [B_le, mem_filter, mem_univ, true_and]
        constructor
        · intro hC
          rcases mem_closedNbhd.mp hC with ⟨Z, hZB, rfl | ⟨i, rfl⟩⟩
          · have := (mem_filter.mp hZB).2; omega
          · have hZlt : #Z < w := (mem_filter.mp hZB).2
            by_cases hi : i ∈ Z
            · simp [flipBit, hi, card_erase_of_mem hi]; omega
            · simp [flipBit, hi, card_insert_of_notMem hi]; omega
        · intro hCle
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hCle) with hlt | heq
          · exact subset_closedNbhd B_lt (mem_filter.mpr ⟨mem_univ C, hlt⟩)
          · obtain ⟨i, hiC⟩ := card_pos.mp (by omega : 0 < #C)
            have hCerase : C.erase i ∈ B_lt := by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rw [card_erase_of_mem hiC]; omega
            have hflip : C = flipBit (C.erase i) i := by
              simp [flipBit, insert_erase hiC]
            exact mem_closedNbhd.mpr ⟨C.erase i, hCerase, Or.inr ⟨i, hflip⟩⟩
      -- Evaluate harperCascade m #ℐ:
      have hcasc_unfold : harperCascade m #ℐ =
          if rem = 0 ∨ w = m then ∑ i ∈ range (w + 1), Nat.choose m i
          else harperCascadeAux (m - w) m rem (∑ i ∈ range (w + 1), Nat.choose m i) := by
        have hne0 : #ℐ ≠ 0 := by omega
        have hnot_ge : ¬ (2 ^ m ≤ #ℐ) := by omega
        simp only [harperCascade, hne0, ↓reduceIte, hnot_ge]
        change (if rem = 0 ∨ w = m then
          ∑ i ∈ range (min (m + 1) (w + 1)), Nat.choose m i
        else harperCascadeAux (m - w) m rem
          (∑ i ∈ range (min (m + 1) (w + 1)), Nat.choose m i)) = _
        rw [hw_lt_m_or_eq]
      rw [hcasc_unfold]
      rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
      · -- rem = 0: 𝒲 = ∅, ℐ = B_lt, and w ≥ 1 since #ℐ > 0!
        have hw1 : 1 ≤ w := by
          by_contra hw0
          have h0 : w = 0 := by omega
          have hsum0 := hsum_eq
          rw [h0, hrem0] at hsum0
          simp at hsum0
          omega
        have h𝒲_emp : 𝒲 = ∅ := card_eq_zero.mp (hcard_𝒲.trans hrem0)
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inl hrem0))),
          hℐ_decomp, h𝒲_emp, union_empty, hnb_Blt hw1, hcard_Ble]
      · -- rem > 0: notice w ≠ 0 and w ≠ m (since C(m, 0) = 1 and C(m, m) = 1)!
        have hw_pos : 1 ≤ w := by
          by_contra hw0
          have h0 : w = 0 := by omega
          have hlt0 : rem < Nat.choose m 0 := h0 ▸ hrem_lt
          simp at hlt0
          omega
        have hw_lt_m : w < m := by
          by_contra hwm
          have heq : w = m := by omega
          have hltm : rem < Nat.choose m m := heq ▸ hrem_lt
          simp at hltm
          omega
        have hnot_or : ¬ (rem = 0 ∨ w = m) := by omega
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot_or h)), harperCascadeAux_add_acc]
        let U_up := univ.filter (fun D : Finset (Fin m) => #D = w + 1 ∧ ∃ A ∈ 𝒲, A ⊆ D)
        have hnb_decomp : closedNbhd ℐ = B_le ∪ U_up := by
          ext D
          simp only [B_le, U_up, mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro hD
            rcases mem_closedNbhd.mp hD with ⟨Z, hZℐ, rfl | ⟨i, rfl⟩⟩
            · exact Or.inl (mem_filter.mp (hℐ_sub_Ble hZℐ)).2
            · rw [hℐ_decomp, mem_union] at hZℐ
              rcases hZℐ with hZB | hZW
              · left
                have := (mem_closedNbhd.mpr ⟨Z, hZB, Or.inr ⟨i, rfl⟩⟩)
                rw [hnb_Blt hw_pos] at this
                exact (mem_filter.mp this).2
              · have hZcard : #Z = w := (mem_filter.mp hZW).2
                by_cases hi : i ∈ Z
                · left
                  simp only [flipBit, hi, ↓reduceIte, card_erase_of_mem hi, hZcard]
                  omega
                · right
                  simp only [flipBit, hi, ↓reduceIte]
                  exact ⟨by rw [card_insert_of_notMem hi, hZcard], Z, hZW, subset_insert i Z⟩
          · rintro (hDle | ⟨hDcard, A, hAW, hAD⟩)
            · have hDBle : D ∈ B_le := mem_filter.mpr ⟨mem_univ D, hDle⟩
              rw [← hnb_Blt hw_pos] at hDBle
              rcases mem_closedNbhd.mp hDBle with ⟨Z, hZB, hZD⟩
              exact mem_closedNbhd.mpr ⟨Z, hBlt_sub_ℐ hZB, hZD⟩
            · have hAcard : #A = w := (mem_filter.mp hAW).2
              have hsdiff_pos : 0 < #(D \ A) := by
                rw [card_sdiff_of_subset hAD, hDcard, hAcard]; omega
              obtain ⟨i, hi⟩ := card_pos.mp hsdiff_pos
              rcases mem_sdiff.mp hi with ⟨hiD, hiNotA⟩
              have hins_eq : insert i A = D :=
                eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hiD, hAD⟩)
                  (by rw [card_insert_of_notMem hiNotA, hAcard, hDcard])
              have hflip : D = flipBit A i := by simp [flipBit, hiNotA, hins_eq]
              exact mem_closedNbhd.mpr ⟨A, (mem_filter.mp hAW).1, Or.inr ⟨i, hflip⟩⟩
        have hdisj_BU : Disjoint B_le U_up := by
          rw [Finset.disjoint_left]
          intro D h1 h2
          have c1 := (mem_filter.mp h1).2
          have c2 := (mem_filter.mp h2).2.1
          omega
        rw [hnb_decomp, card_union_of_disjoint hdisj_BU, hcard_Ble]
        -- Map 𝒲 to 𝒞 = 𝒲.image compl and U_up to ∂ 𝒞 via compl:
        let k := m - w
        have hk_pos : 1 ≤ k := by omega
        let 𝒞 := 𝒲.image (fun A => Aᶜ)
        have hinj_compl : Function.Injective (fun A : Finset (Fin m) => Aᶜ) :=
          compl_involutive.injective
        have hcard_𝒞 : #𝒞 = rem := by
          rw [card_image_of_injective 𝒲 hinj_compl, hcard_𝒲]
        have hfin_univ : finPrefix m m le_rfl = univ := by
          ext i; simp [finPrefix]
        have h𝒞_sub : 𝒞 ⊆ powersetCard k (finPrefix m m le_rfl) := by
          rw [hfin_univ]
          intro E hE
          rcases mem_image.mp hE with ⟨A, hAW, rfl⟩
          have hAcard : #A = w := (mem_filter.mp hAW).2
          refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
          rw [card_compl, Fintype.card_fin, hAcard]
        have h𝒞_init : ∀ E ∈ 𝒞, ∀ F ∈ powersetCard k (finPrefix m m le_rfl),
            bitMask F < bitMask E → F ∈ 𝒞 := by
          intro E hE F hF hlt_FE
          rcases mem_image.mp hE with ⟨A, hAW, rfl⟩
          rcases mem_filter.mp hAW with ⟨hAℐ, hAcard⟩
          have hFcard : #F = k := (mem_powersetCard.mp hF).2
          have hFc_card : #(Fᶜ) = w := by
            rw [card_compl, Fintype.card_fin, hFcard]; omega
          have hm1 := bitMask_add_compl A
          have hm2 := bitMask_add_compl (Fᶜ)
          rw [compl_compl] at hm2
          have hmask_AFc : bitMask A < bitMask (Fᶜ) := by omega
          have hkey : harperKey (Fᶜ) < harperKey A :=
            harperKey_lt_iff.mpr (Or.inr ⟨by omega, hmask_AFc⟩)
          have hFc_W : Fᶜ ∈ 𝒲 := mem_filter.mpr ⟨hℐ A hAℐ (Fᶜ) hkey, hFc_card⟩
          have hmem : (Fᶜ)ᶜ ∈ 𝒞 := mem_image_of_mem _ hFc_W
          rwa [compl_compl] at hmem
        have hU_eq_shadow : U_up.image (fun D => Dᶜ) = ∂ 𝒞 := by
          ext G
          simp only [U_up, 𝒞, mem_image, mem_filter, mem_univ, true_and,
            mem_shadow_iff_insert_mem]
          constructor
          · rintro ⟨D, ⟨hDcard, A, hAW, hAD⟩, rfl⟩
            have hAcard : #A = w := (mem_filter.mp hAW).2
            have hsdiff_pos : 0 < #(D \ A) := by
              rw [card_sdiff_of_subset hAD, hDcard, hAcard]; omega
            obtain ⟨i, hi⟩ := card_pos.mp hsdiff_pos
            rcases mem_sdiff.mp hi with ⟨hiD, hiNotA⟩
            have hins_eq : insert i A = D :=
              eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hiD, hAD⟩)
                (by rw [card_insert_of_notMem hiNotA, hAcard, hDcard])
            have hiNotDc : i ∉ Dᶜ := by simp [hiD]
            have hins_compl : insert i (Dᶜ) = Aᶜ := by
              ext j
              rw [← hins_eq]
              simp only [mem_insert, mem_compl]
              grind
            exact ⟨i, hiNotDc, A, hAW, hins_compl.symm⟩
          · rintro ⟨i, hiNotG, A, hAW, hAc_eq⟩
            have hAcard : #A = w := (mem_filter.mp hAW).2
            have hGc_card : #(Gᶜ) = w + 1 := by
              have hc1 : #(insert i G) = k := by
                rw [← hAc_eq, card_compl, Fintype.card_fin, hAcard]
              rw [card_insert_of_notMem hiNotG] at hc1
              rw [card_compl, Fintype.card_fin]; omega
            have hA_sub_Gc : A ⊆ Gᶜ := by
              intro j hj
              have hjNotAc : j ∉ Aᶜ := by simp [hj]
              rw [hAc_eq] at hjNotAc
              have hjNotG : j ∉ G := fun h => hjNotAc (mem_insert_of_mem h)
              simpa using hjNotG
            exact ⟨Gᶜ, ⟨hGc_card, A, hAW, hA_sub_Gc⟩, compl_compl G⟩
        have hcard_U : #U_up = #(∂ 𝒞) := by
          rw [← hU_eq_shadow, card_image_of_injective U_up hinj_compl]
        have hrem_lt_k : rem < Nat.choose m k := by
          have hsymm : Nat.choose m k = Nat.choose m w := Nat.choose_symm hw_le_m
          omega
        rw [hcard_U, card_shadow_of_bitMask_initSeg k le_rfl hk_pos hrem_pos hrem_lt_k
          hcard_𝒞 h𝒞_sub h𝒞_init]

/-- **Harper's Vertex-Isoperimetric Theorem**:
Every family `𝒜 ⊆ {0, 1}^m` has closed hypercube neighborhood of cardinality at least
`harperCascade m #𝒜`. -/
theorem harper_isoperimetric {m : ℕ} (𝒜 : Finset (Finset (Fin m))) :
    harperCascade m #𝒜 ≤ #(closedNbhd 𝒜) := by
  obtain ⟨ℬ, hcard, hnb, hall⟩ := exists_harperInitSeg_le_closedNbhd 𝒜
  have hinit : IsHarperInitSeg ℬ := isHarperInitSeg_of_all_compressed hall
  rw [← hcard, ← card_closedNbhd_of_isHarperInitSeg hinit]
  exact hnb

/-- Existence of a Harper initial segment of every valid cardinality `s ≤ 2^m`. -/
theorem exists_isHarperInitSeg_card (m : ℕ) {s : ℕ} (hs : s ≤ 2 ^ m) :
    ∃ ℐ : Finset (Finset (Fin m)), #ℐ = s ∧ IsHarperInitSeg ℐ := by
  have hcard_univ : #(univ : Finset (Finset (Fin m))) = 2 ^ m := by simp
  obtain ⟨𝒜, _, hcard⟩ := exists_subset_card_eq (hcard_univ ▸ hs)
  obtain ⟨ℬ, hcardℬ, _, hall⟩ := exists_harperInitSeg_le_closedNbhd 𝒜
  exact ⟨ℬ, hcardℬ.trans hcard, isHarperInitSeg_of_all_compressed hall⟩

/-- `harperCascade m` is monotone nondecreasing in `s`. -/
theorem harperCascade_mono (m : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    harperCascade m s₁ ≤ harperCascade m s₂ := by
  by_cases hs₂ : s₂ ≤ 2 ^ m
  · obtain ⟨ℐ₁, hc₁, hi₁⟩ := exists_isHarperInitSeg_card m (h.trans hs₂)
    obtain ⟨ℐ₂, hc₂, hi₂⟩ := exists_isHarperInitSeg_card m hs₂
    have hsub : ℐ₁ ⊆ ℐ₂ := by
      rcases isHarperInitSeg_total hi₁ hi₂ with h12 | h21
      · exact h12
      · have hle : #ℐ₂ ≤ #ℐ₁ := card_le_card h21
        exact (isHarperInitSeg_eq_of_card_eq hi₁ hi₂ (by omega)).le
    rw [← hc₁, ← hc₂, ← card_closedNbhd_of_isHarperInitSeg hi₁,
      ← card_closedNbhd_of_isHarperInitSeg hi₂]
    exact card_le_card (biUnion_subset_biUnion_of_subset_left vertexClosedNbhd hsub)
  · have h2 : 2 ^ m ≤ s₂ := by omega
    have hge : harperCascade m s₂ = 2 ^ m := by
      have hne0 : s₂ ≠ 0 := by have := Nat.two_pow_pos m; omega
      simp [harperCascade, hne0, h2]
    rw [hge]
    by_cases hs₁ : s₁ ≤ 2 ^ m
    · obtain ⟨ℐ₁, hc₁, hi₁⟩ := exists_isHarperInitSeg_card m hs₁
      rw [← hc₁, ← card_closedNbhd_of_isHarperInitSeg hi₁]
      calc #(closedNbhd ℐ₁) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
        _ = 2 ^ m := by simp
    · have h1 : 2 ^ m ≤ s₁ := by omega
      have hne0 : s₁ ≠ 0 := by have := Nat.two_pow_pos m; omega
      simp [harperCascade, hne0, h1]

end TruthMines.SeparatedSubsetSumsHarperBound
