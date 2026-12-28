module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.BranchAndBoundSoundness
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalSliceChecker

/-!
# Soundness of Compositional Prefix-Slice Decomposition

Proves that `verifyPrefixSlice`, `verifyGapRange`, and `verifyBranchHeader` compose into
a global `finsetReciprocalSum F < target / certScale` bound across arbitrary nested branch splits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- Semantic soundness of a verified child interval `[xLo, xHi)` at prefix state
`(kLen, sumMask, recScaled)`: every sorted sum-free list `xs` matching the prefix invariant
with `kLen + 1 ≤ xs.length` and `xLo ≤ nthElem xs (kLen + 1) < xHi` satisfies
`tailRecipSum xs 1 (xs.length + 1) * certScale < target`. -/
def SliceSound (target kLen sumMask recScaled xLo xHi : ℕ) : Prop :=
  ∀ {xs : List ℕ}, IsSortedSumFreeList xs →
    MaskSound xs kLen sumMask →
    kLen + 1 ≤ xs.length →
    tailRecipSum xs 1 (kLen + 1) * (certScale : ℝ) ≤ (recScaled : ℝ) →
    xLo ≤ nthElem xs (kLen + 1) →
    nthElem xs (kLen + 1) < xHi →
    tailRecipSum xs 1 (xs.length + 1) * (certScale : ℝ) < (target : ℝ)

/-- Concatenation of adjacent verified intervals `[xLo, xMid)` and `[xMid, xHi)`. -/
theorem sliceSound_merge {target kLen sumMask recScaled xLo xMid xHi : ℕ}
    (h1 : SliceSound target kLen sumMask recScaled xLo xMid)
    (h2 : SliceSound target kLen sumMask recScaled xMid xHi) :
    SliceSound target kLen sumMask recScaled xLo xHi := by
  intro xs hxs hm hkle hpre hlo hhi
  by_cases hlt : nthElem xs (kLen + 1) < xMid
  · exact h1 hxs hm hkle hpre hlo hlt
  · exact h2 hxs hm hkle hpre (by omega) hhi

/-- A skipped gap range `[xLo, xHi)` certified by `verifyGapRange` is vacuously `SliceSound`. -/
theorem sliceSound_of_verifyGapRange {target kLen sumMask recScaled xLo xHi : ℕ}
    (hgap : verifyGapRange kLen sumMask xLo xHi = true) :
    SliceSound target kLen sumMask recScaled xLo xHi := by
  intro xs hxs hm hkle _ hlo hhi
  unfold verifyGapRange at hgap
  have hc := Bool.and_eq_true_iff.mp hgap
  have hor := hc.2
  rw [Bool.or_eq_true] at hor
  rcases hor with heq_b | hand_b
  · have := Nat.beq_eq.mp heq_b; omega
  · have hand := Bool.and_eq_true_iff.mp hand_b
    have hbit := allRangeInMask_sound hand.2 hlo hhi
    exact False.elim (maskSound_not_nthElem hxs hm (Nat.ble_eq.mp hand.1) hkle hbit)

/-- Inductive wrapper around `BTreeSound` preventing elaborator/kernel `whnf` from unfolding
large `TmplBTree` trees across compositional slice theorems. -/
inductive IsVerifiedBTree (btree : TmplBTree) : Prop
  | mk : BTreeSound btree → IsVerifiedBTree btree

theorem isVerifiedBTree_build {ts : List TmplSpec} (h : AllTemplatesVerified ts) :
    IsVerifiedBTree (buildTmplBTree treeFuel16 ts) :=
  ⟨buildTmplBTree_sound treeFuel16 h⟩

/-- Soundness of `verifyPrefixSlice` for any `1 ≤ xLo`. -/
theorem sliceSound_of_verifyPrefixSlice
    {btree : TmplBTree} (hvbt : IsVerifiedBTree btree)
    {target kLen sumMask recScaled nChildren xLo xHi : ℕ} {packedSlice : ChunkTree}
    (hx1 : 1 ≤ xLo)
    (hslice : verifyPrefixSlice btree target kLen sumMask recScaled nChildren xLo xHi packedSlice = true) :
    SliceSound target kLen sumMask recScaled xLo xHi := by
  rcases hvbt with ⟨hbt⟩
  intro xs hxs hm hkle hpre hlo hhi
  unfold verifyPrefixSlice at hslice
  match hv : verifyPackedChildren (verifyPackedNode btree target treeFuel16)
      kLen sumMask recScaled xHi childFuel256 nChildren xLo (initStream packedSlice) with
  | none => rw [hv] at hslice; simp at hslice
  | some s' =>
    exact verifyPackedChildren_sound hxs
      (fun k' mask' rec' xS' sa sb hm' hpre' hxS' hr =>
        verifyPackedNode_sound hxs hbt treeFuel16 hm' hpre' hxS' hr)
      hm hkle hpre hhi childFuel256 nChildren xLo (initStream packedSlice) s'
      hx1 hlo hv

/-- Soundness of an interior `BRANCH` header + child interval `[xStart, xCut)` for any prefix state:
if `verifyBranchHeader btree target kLen sumMask recScaled xStart xCut packedHead = true`
and `SliceSound target kLen sumMask recScaled xStart xCut`, then every sorted sum-free list `xs`
matching `(kLen, sumMask, recScaled)` with `(kLen + 1 ≤ xs.length → xStart ≤ nthElem xs (kLen + 1))`
satisfies `tailRecipSum xs 1 (xs.length + 1) * certScale < target`. -/
theorem branchSplit_sound
    {btree : TmplBTree} (hbt : BTreeSound btree)
    {target kLen sumMask recScaled xStart xCut : ℕ} {packedHead : ChunkTree}
    (hhead : verifyBranchHeader btree target kLen sumMask recScaled xStart xCut packedHead = true)
    (hchildren : SliceSound target kLen sumMask recScaled xStart xCut)
    {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    (hm : MaskSound xs kLen sumMask)
    (hpre : tailRecipSum xs 1 (kLen + 1) * (certScale : ℝ) ≤ (recScaled : ℝ))
    (hxstart : kLen + 1 ≤ xs.length → xStart ≤ nthElem xs (kLen + 1)) :
    tailRecipSum xs 1 (xs.length + 1) * (certScale : ℝ) < (target : ℝ) := by
  unfold verifyBranchHeader at hhead
  by_cases hchk : (Nat.ble 1 xStart && Nat.blt recScaled target && Nat.ble xStart xCut) = true
  · rw [hchk] at hhead
    simp only [↓reduceIte] at hhead
    have hc1 := Bool.and_eq_true_iff.mp hchk
    have hc2 := Bool.and_eq_true_iff.mp hc1.1
    have hx1 : 1 ≤ xStart := Nat.ble_eq.mp hc2.1
    have hrec_lt : recScaled < target := Nat.blt_eq.mp hc2.2
    have hxcut_ge : xStart ≤ xCut := Nat.ble_eq.mp hc1.2
    match hcl : decodePackedClique kLen sumMask (initStream packedHead) with
    | none => rw [hcl] at hhead; simp at hhead
    | some (csz, cspan, s3) =>
      rw [hcl] at hhead
      dsimp only at hhead
      set tailOpt : Option WordStream :=
        if Nat.ble 1 kLen then
          checkPackedLeafWitness btree recScaled kLen csz cspan xCut target s3
        else
          checkPackedLeafWitness btree (recipUpper xCut) 0 2 0 (xCut + 1) target s3
      match htail : tailOpt with
      | none => simp at hhead
      | some _ =>
        by_cases hkle : kLen + 1 ≤ xs.length
        · by_cases hge_cut : xCut ≤ nthElem xs (kLen + 1)
          · dsimp only [tailOpt] at htail
            by_cases hk1 : 1 ≤ kLen
            · have hk1_b : Nat.ble 1 kLen = true := Nat.ble_eq.mpr hk1
              rw [hk1_b] at htail
              simp only [↓reduceIte] at htail
              have hpre_min :
                  tailRecipSum xs 1 (min (if 1 ≤ kLen then kLen + 1 else 2) (xs.length + 1)) *
                      (certScale : ℝ) ≤ (recScaled : ℝ) := by
                simp only [hk1, ↓reduceIte]
                rw [min_eq_left (by omega)]
                exact hpre
              have hxmin_cut : (if 1 ≤ kLen then kLen + 1 else 2) ≤ xs.length →
                  xCut ≤ nthElem xs (if 1 ≤ kLen then kLen + 1 else 2) := by
                simp only [hk1, ↓reduceIte]; intro _; exact hge_cut
              exact checkPackedLeafWitness_sound hxs hbt hpre_min hxmin_cut
                (decodePackedClique_sound hxs hm hcl) htail
            · have hk0 : kLen = 0 := by omega
              have hk1_b : Nat.ble 1 kLen = false :=
                Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using hk1)
              rw [hk1_b] at htail
              simp only [Bool.false_eq_true, ↓reduceIte] at htail
              rw [hk0] at hkle hge_cut
              have hpre0 :
                  tailRecipSum xs 1 (min (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) (xs.length + 1)) *
                      (certScale : ℝ) ≤ (recipUpper xCut : ℝ) := by
                have hmin2 : min (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) (xs.length + 1) = 2 := by
                  simp; omega
                rw [hmin2]
                have h12 : tailRecipSum xs 1 2 = (1 : ℝ) / (nthElem xs 1 : ℝ) := by
                  rw [tailRecipSum_succ_left (by omega : 1 < 2),
                      tailRecipSum_eq_zero_of_le le_rfl, add_zero]
                rw [h12]
                exact one_div_le_recipUpper_div_certScale (by omega : 0 < xCut) hge_cut
              have hxmin0 : (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) ≤ xs.length →
                  xCut + 1 ≤ nthElem xs (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) := by
                have hcond2 : (if 1 ≤ (0 : ℕ) then 0 + 1 else 2) = 2 := by decide
                rw [hcond2]
                intro h2le
                simp only [Nat.zero_add] at hge_cut
                have hlt12 := nthElem_strictMono hxs le_rfl (by omega : 1 < 2) h2le
                omega
              exact checkPackedLeafWitness_sound hxs hbt hpre0 hxmin0
                (fun h10 => by omega) htail
          · exact hchildren hxs hm hkle hpre (hxstart hkle) (by omega)
        · have hlen_eq : xs.length = kLen := by have := hm.1; omega
          rw [hlen_eq]
          exact lt_of_le_of_lt hpre (by exact_mod_cast hrec_lt)
  · rw [Bool.eq_false_iff.mpr hchk] at hhead; simp at hhead

/-- Lifts a split child `BRANCH` at `xChild` into a singleton `[xChild, xChild + 1)` `SliceSound`. -/
theorem sliceSound_of_splitBranch
    {btree : TmplBTree} (hvbt : IsVerifiedBTree btree)
    {target kLen sumMask recScaled xChild xCut nextK nextMask nextRec nextX : ℕ}
    {packedHead : ChunkTree}
    (hx1 : 1 ≤ xChild)
    (hnextK : nextK = kLen + 1)
    (hnextM : nextMask = Nat.lor sumMask (Nat.shiftLeft sumMask xChild))
    (hnextR : nextRec = recScaled + recipUpper xChild)
    (hnextX : nextX = xChild + 1)
    (hhead : verifyBranchHeader btree target nextK nextMask nextRec nextX xCut packedHead = true)
    (hchildren : SliceSound target nextK nextMask nextRec nextX xCut) :
    SliceSound target kLen sumMask recScaled xChild nextX := by
  subst hnextK hnextM hnextR hnextX
  rcases hvbt with ⟨hbt⟩
  intro xs hxs hm hkle hpre hlo hhi
  have heq : nthElem xs (kLen + 1) = xChild := by omega
  have hm_next : MaskSound xs (kLen + 1) (Nat.lor sumMask (Nat.shiftLeft sumMask xChild)) := by
    rw [← heq]
    exact maskSound_step hxs hm hkle
  have hrec_next : tailRecipSum xs 1 (kLen + 1 + 1) * (certScale : ℝ) ≤
      ((recScaled + recipUpper xChild : ℕ) : ℝ) := by
    have hsplit : tailRecipSum xs 1 (kLen + 1 + 1) =
        tailRecipSum xs 1 (kLen + 1) + (1 : ℝ) / (nthElem xs (kLen + 1) : ℝ) := by
      rw [tailRecipSum_split (xs := xs) (by omega : 1 ≤ kLen + 1) (by omega : kLen + 1 ≤ kLen + 1 + 1)]
      congr 1
      unfold tailRecipSum
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hterm : (1 : ℝ) / (nthElem xs (kLen + 1) : ℝ) * (certScale : ℝ) ≤
        (recipUpper xChild : ℝ) := by
      rw [heq]
      exact one_div_le_recipUpper_div_certScale (by omega : 0 < xChild) le_rfl
    rw [hsplit, add_mul]
    push_cast
    linarith
  have hxS_next : kLen + 1 + 1 ≤ xs.length → xChild + 1 ≤ nthElem xs (kLen + 1 + 1) := by
    intro hk2
    rw [← heq]
    exact nthElem_strictMono hxs (by omega : 1 ≤ kLen + 1) (by omega) hk2
  exact branchSplit_sound hbt hhead hchildren hxs hm_next hrec_next hxS_next

/-- Top-level root-split soundness theorem yielding `finsetReciprocalSum F < target / certScale`. -/
theorem finsetReciprocalSum_lt_of_rootSplit
    {btree : TmplBTree} {target xStart xCut : ℕ} {rootHead : ChunkTree}
    (hvbt : IsVerifiedBTree btree)
    (hhead : verifyBranchHeader btree target 0 1 0 xStart xCut rootHead = true)
    (hchildren : SliceSound target 0 1 0 xStart xCut)
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F) (hmin : ∀ x ∈ F, xStart ≤ x) :
    finsetReciprocalSum F < (target : ℝ) / (certScale : ℝ) := by
  rcases hvbt with ⟨hbt⟩
  rw [finsetReciprocalSum_eq_tailRecipSum F]
  set xs := F.sort (· ≤ ·)
  have hxs : IsSortedSumFreeList xs := finset_sort_isSortedSumFreeList hF
  have hpre0 : tailRecipSum xs 1 (0 + 1) * (certScale : ℝ) ≤ ((0 : ℕ) : ℝ) := by
    rw [tailRecipSum_eq_zero_of_le le_rfl, zero_mul]; simp
  have hxS0 : 0 + 1 ≤ xs.length → xStart ≤ nthElem xs (0 + 1) := by
    intro h1le
    exact hmin _ ((Finset.mem_sort (· ≤ ·)).mp (nthElem_mem le_rfl h1le))
  have hlt := branchSplit_sound hbt hhead hchildren hxs (maskSound_zero xs) hpre0 hxS0
  exact (lt_div_iff₀ (show (0 : ℝ) < certScale by unfold certScale; norm_num)).mpr hlt

end TruthMines.SumFreeSequenceReciprocalSum
