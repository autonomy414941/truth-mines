/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ThreeAgentMMS.CutAndChoose

/-!
# 27-Atom Tensor Compression, 48-Fold Commuting Symmetry Breaking, and Paired Cut-and-Choose

For three agents with nonnegative additive valuations over an arbitrary finite item set `M`,
intersecting optimal 3-partitions `P₀, P₁, P₂ : Fin 3 → Finset M` of the three agents partitions
`M` into `3³ = 27` pairwise disjoint atomic cells

`atomCell P₀ P₁ P₂ (r, c, l) = P₀ r ∩ P₁ c ∩ P₂ l`

indexed by `Atom27 := Fin 3 × Fin 3 × Fin 3` (cf. Feige and Norkin, `arXiv:2205.05363`, §2.2,
Proposition 9 and Theorem 10, who compress to the 27-cell `AES` system before relaxing one agent's
maximin share to her proportional share to obtain `11 / 12`).

Working directly on the unrelaxed 81-variable 27-atom tensor `w : Fin 3 → Atom27 → ℝ`, we prove:
1. **Lossless 27-Atom Unit-Slice & Hard-Slice Reduction (`exists_alphaMMSGoods_of_hardSliceTensor27`)**:
   universal `α`-MMS existence (`α ≤ 1`) over all finite item sets `M` reduces to `IsHardSliceTensor27Goods α`.
2. **48-Fold Commuting Symmetry Breaking (`threeAgentAdditiveGoodsMMS_of_noSymHardTensor27`)**:
   acting first by the diagonal `S₃` permutation of agents and coordinates (fixing `(0, 0, 0)`) to
   order `w 2 (0, 0, 0) ≤ w 1 (0, 0, 0) ≤ w 0 (0, 0, 0)`, and second by independent `(ℤ/2)³`
   transpositions `1 ↔ 2` on each coordinate `d ∈ {0, 1, 2}` (which fix `(0, 0, 0)` and preserve
   slice sums along `d' ≠ d`) to order `w_{d+1}(slice(d, 2)) ≤ w_{d+1}(slice(d, 1))`, together with
   singleton elimination `w i idx < α`, reduces `ThreeAgentAdditiveGoodsMMS α` to emptiness of
   `IsSymHardTensor27Goods α`.
3. **Paired Single-Slice Cut-and-Choose Dichotomy (`IsSymHardTensor27Goods.paired_cnc_dichotomy`)**:
   for any `S ⊆ atomSlice i₁ sk` (`α ≤ 1`) and `{j₁, j₂} = {0, 1, 2} \ {i₁}`, failure of both
   opposite Cut-and-Choose role assignments forces either both `w_{j₁}(S), w_{j₂}(S) < α` or both
   `w_{j₁}(S), w_{j₂}(S) > 3 - 2 * α`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ThreeAgentMMS

/-- Index type `Fin 3 × Fin 3 × Fin 3` of the `3³ = 27` atomic intersections of three 3-partitions. -/
abbrev Atom27 : Type := Fin 3 × Fin 3 × Fin 3

/-- Agent `i`'s coordinate projection `(r, c, l) ↦ r` (`i = 0`), `c` (`i = 1`), or `l` (`i = 2`). -/
def atomCoord (i : Fin 3) (idx : Atom27) : Fin 3 :=
  match i with
  | 0 => idx.1
  | 1 => idx.2.1
  | 2 => idx.2.2

/-- The `k`-th coordinate slice `{idx : Atom27 | atomCoord i idx = k}` of `Atom27` for agent `i`. -/
def atomSlice (i : Fin 3) (k : Fin 3) : Finset Atom27 :=
  Finset.univ.filter (fun idx => atomCoord i idx = k)

lemma mem_atomSlice {i k : Fin 3} {idx : Atom27} :
    idx ∈ atomSlice i k ↔ atomCoord i idx = k := by
  simp [atomSlice]

lemma isPartition_atomSlice (i : Fin 3) : IsPartition 3 (atomSlice i) := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro idx ha hb
    rw [mem_atomSlice] at ha hb
    exact hab (ha.symm.trans hb)
  · ext idx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_atomSlice]
    exact ⟨atomCoord i idx, rfl⟩

lemma card_atomSlice (i k : Fin 3) : (atomSlice i k).card = 9 := by
  fin_cases i <;> fin_cases k <;> decide

section Compression

/-- The `(r, c, l)` atomic cell `P 0 r ∩ P 1 c ∩ P 2 l` determined by three 3-partitions. -/
def atomCell {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M) (idx : Atom27) :
    Finset M :=
  P 0 idx.1 ∩ P 1 idx.2.1 ∩ P 2 idx.2.2

lemma mem_atomCell {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M)
    (idx : Atom27) (e : M) :
    e ∈ atomCell P idx ↔ e ∈ P 0 idx.1 ∧ e ∈ P 1 idx.2.1 ∧ e ∈ P 2 idx.2.2 := by
  simp [atomCell]

lemma disjoint_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    {idx₁ idx₂ : Atom27} (hne : idx₁ ≠ idx₂) :
    Disjoint (atomCell P idx₁) (atomCell P idx₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_atomCell] at h1 h2
  apply hne
  rcases idx₁ with ⟨r₁, c₁, l₁⟩
  rcases idx₂ with ⟨r₂, c₂, l₂⟩
  have hr : r₁ = r₂ := by
    by_contra h
    exact Finset.disjoint_left.mp ((hP 0).1 r₁ r₂ h) h1.1 h2.1
  have hc : c₁ = c₂ := by
    by_contra h
    exact Finset.disjoint_left.mp ((hP 1).1 c₁ c₂ h) h1.2.1 h2.2.1
  have hl : l₁ = l₂ := by
    by_contra h
    exact Finset.disjoint_left.mp ((hP 2).1 l₁ l₂ h) h1.2.2 h2.2.2
  simp [hr, hc, hl]

lemma biUnion_atomSlice_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    (i k : Fin 3) :
    (atomSlice i k).biUnion (atomCell P) = P i k := by
  ext e
  simp only [Finset.mem_biUnion, mem_atomSlice, mem_atomCell]
  rcases (hP 0).exists_mem e with ⟨r₀, hr₀⟩
  rcases (hP 1).exists_mem e with ⟨c₀, hc₀⟩
  rcases (hP 2).exists_mem e with ⟨l₀, hl₀⟩
  fin_cases i
  · constructor
    · rintro ⟨⟨r, c, l⟩, rfl, he, _, _⟩
      exact he
    · intro he
      exact ⟨(k, c₀, l₀), rfl, he, hc₀, hl₀⟩
  · constructor
    · rintro ⟨⟨r, c, l⟩, rfl, _, he, _⟩
      exact he
    · intro he
      exact ⟨(r₀, k, l₀), rfl, hr₀, he, hl₀⟩
  · constructor
    · rintro ⟨⟨r, c, l⟩, rfl, _, _, he⟩
      exact he
    · intro he
      exact ⟨(r₀, c₀, k), rfl, hr₀, hc₀, he⟩

lemma biUnion_univ_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i)) :
    (Finset.univ : Finset Atom27).biUnion (atomCell P) = Finset.univ := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_atomCell]
  rcases (hP 0).exists_mem e with ⟨r, hr⟩
  rcases (hP 1).exists_mem e with ⟨c, hc⟩
  rcases (hP 2).exists_mem e with ⟨l, hl⟩
  exact ⟨(r, c, l), hr, hc, hl⟩

/-- Compressed 27-atom weight function `idx ↦ bundleVal (v i) (atomCell P idx)`. -/
def compressWeights27 {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M)
    (v : Fin 3 → M → ℝ) : Fin 3 → Atom27 → ℝ :=
  fun i idx => bundleVal (v i) (atomCell P idx)

/-- Lift a 3-partition `Q : Fin 3 → Finset Atom27` back to a 3-partition of `M`. -/
def expandAtom27Partition {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M)
    (Q : Fin 3 → Finset Atom27) : Fin 3 → Finset M :=
  fun i => (Q i).biUnion (atomCell P)

lemma bundleVal_biUnion_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    (w : M → ℝ) (S : Finset Atom27) :
    bundleVal w (S.biUnion (atomCell P)) = ∑ idx ∈ S, bundleVal w (atomCell P idx) := by
  have hdisj : (↑S : Set Atom27).PairwiseDisjoint (atomCell P) :=
    fun a _ b _ hab => disjoint_atomCell hP hab
  simpa [bundleVal] using Finset.sum_biUnion hdisj

lemma bundleVal_compressWeights27_atomSlice {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    (v : Fin 3 → M → ℝ) (i k : Fin 3) :
    bundleVal (compressWeights27 P v i) (atomSlice i k) = bundleVal (v i) (P i k) := by
  have h1 : bundleVal (compressWeights27 P v i) (atomSlice i k) =
      ∑ idx ∈ atomSlice i k, bundleVal (v i) (atomCell P idx) := rfl
  rw [h1, ← bundleVal_biUnion_atomCell hP (v i) (atomSlice i k),
    biUnion_atomSlice_atomCell hP i k]

lemma isPartition_expandAtom27Partition {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    {Q : Fin 3 → Finset Atom27} (hQ : IsPartition 3 Q) :
    IsPartition 3 (expandAtom27Partition P Q) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e hei hej
    simp only [expandAtom27Partition, Finset.mem_biUnion] at hei hej
    rcases hei with ⟨idx₁, h1mem, he1⟩
    rcases hej with ⟨idx₂, h2mem, he2⟩
    by_cases hidx : idx₁ = idx₂
    · subst hidx
      exact Finset.disjoint_left.mp (hQ.1 i j hij) h1mem h2mem
    · exact Finset.disjoint_left.mp (disjoint_atomCell hP hidx) he1 he2
  · ext e
    simp only [expandAtom27Partition, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have he : e ∈ (Finset.univ : Finset Atom27).biUnion (atomCell P) := by
      rw [biUnion_univ_atomCell hP]; exact Finset.mem_univ e
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨idx, _, he_idx⟩
    rcases hQ.exists_mem idx with ⟨i, hi⟩
    exact ⟨i, idx, hi, he_idx⟩

end Compression

section UnitAndHardSliceReduction

/-- A 3-agent 27-atom tensor `w : Fin 3 → Atom27 → ℝ` lies in the **unit-slice polytope**
`Δ₂₇³ ⊂ [0, 1]⁸¹` if all weights are nonnegative and each agent's three coordinate slices sum to
`1` (so every agent has `maximinShare = proportionalShare = 1`). -/
def IsUnitSliceTensor27 (w : Fin 3 → Atom27 → ℝ) : Prop :=
  (∀ (i : Fin 3) (idx : Atom27), 0 ≤ w i idx) ∧
  (∀ (i k : Fin 3), bundleVal (w i) (atomSlice i k) = 1)

lemma IsUnitSliceTensor27.sum_univ_eq_three {w : Fin 3 → Atom27 → ℝ} (hw : IsUnitSliceTensor27 w)
    (i : Fin 3) : ∑ idx : Atom27, w i idx = 3 := by
  rw [← sum_bundleVal_of_isPartition (isPartition_atomSlice i) (w i)]
  simp [hw.2 i]

lemma IsUnitSliceTensor27.maximinShare_eq_one {w : Fin 3 → Atom27 → ℝ} (hw : IsUnitSliceTensor27 w)
    (i : Fin 3) : maximinShare 3 (w i) = 1 := by
  have h3 : 0 < 3 := by decide
  apply le_antisymm
  · have hps := maximinShare_le_proportionalShare h3 (w i)
    rw [proportionalShare, hw.sum_univ_eq_three i] at hps
    norm_num at hps ⊢
    exact hps
  · exact le_maximinShare_of_isPartition h3 (isPartition_atomSlice i) (fun k => (hw.2 i k).ge)

/-- Reduction of arbitrary 3-agent additive goods instances to `IsUnitSliceTensor27`. -/
theorem exists_alphaMMSGoods_of_unitSliceTensor27 {α : ℝ}
    (hUnit : ∀ w : Fin 3 → Atom27 → ℝ, IsUnitSliceTensor27 w →
      ∃ Q : Fin 3 → Finset Atom27, IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i))
    {M : Type*} [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ)
    (hv : ∀ (i : Fin 3) (e : M), 0 ≤ v i e) :
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A := by
  have h3 : 0 < 3 := by decide
  choose P hP_part _ hP_mms using fun i : Fin 3 => exists_isPartition_maximinShare h3 (v i)
  let raw : Fin 3 → Atom27 → ℝ := compressWeights27 P v
  have hraw_nn : ∀ i idx, 0 ≤ raw i idx := fun i idx => bundleVal_nonneg (hv i) _
  let S : Fin 3 → Fin 3 → ℝ := fun i k => bundleVal (raw i) (atomSlice i k)
  have hS_eq : ∀ i k, S i k = bundleVal (v i) (P i k) :=
    fun i k => bundleVal_compressWeights27_atomSlice hP_part v i k
  have hS_ge : ∀ i k, maximinShare 3 (v i) ≤ S i k := by
    intro i k; rw [hS_eq]; exact hP_mms i k
  let w : Fin 3 → Atom27 → ℝ := fun i idx =>
    if 0 < maximinShare 3 (v i) then raw i idx / S i (atomCoord i idx) else 1 / 9
  have hw_unit : IsUnitSliceTensor27 w := by
    refine ⟨fun i idx => ?_, fun i k => ?_⟩
    · simp only [w]
      split_ifs with hpos
      · exact div_nonneg (hraw_nn i idx) (le_trans (le_of_lt hpos) (hS_ge i _))
      · norm_num
    · simp only [bundleVal, w]
      split_ifs with hpos
      · have hSik_pos : 0 < S i k := lt_of_lt_of_le hpos (hS_ge i k)
        have hcongr : ∑ idx ∈ atomSlice i k, raw i idx / S i (atomCoord i idx) =
            (∑ idx ∈ atomSlice i k, raw i idx) / S i k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          rw [mem_atomSlice.mp hidx]
        rw [hcongr]
        exact div_self (ne_of_gt hSik_pos)
      · simp [card_atomSlice]
  rcases hUnit w hw_unit with ⟨Q, hQ_part, hQ_val⟩
  refine ⟨expandAtom27Partition P Q, isPartition_expandAtom27Partition hP_part hQ_part, fun i => ?_⟩
  rw [expandAtom27Partition, bundleVal_biUnion_atomCell hP_part (v i) (Q i)]
  have hmms_nn : 0 ≤ maximinShare 3 (v i) := maximinShare_nonneg 3 (hv i)
  rcases eq_or_lt_of_le hmms_nn with hmms0 | hmms_pos
  · rw [← hmms0, mul_zero]
    exact Finset.sum_nonneg fun idx _ => hraw_nn i idx
  · calc
      α * maximinShare 3 (v i)
          ≤ bundleVal (w i) (Q i) * maximinShare 3 (v i) :=
            mul_le_mul_of_nonneg_right (hQ_val i) (le_of_lt hmms_pos)
      _ = ∑ idx ∈ Q i, (raw i idx / S i (atomCoord i idx)) * maximinShare 3 (v i) := by
            simp [bundleVal, w, hmms_pos, Finset.sum_mul]
      _ ≤ ∑ idx ∈ Q i, raw i idx := by
            refine Finset.sum_le_sum fun idx _ => ?_
            have hSik_ge : maximinShare 3 (v i) ≤ S i (atomCoord i idx) := hS_ge i _
            have hSik_pos : 0 < S i (atomCoord i idx) := lt_of_lt_of_le hmms_pos hSik_ge
            rw [div_mul_eq_mul_div, div_le_iff₀ hSik_pos]
            exact mul_le_mul_of_nonneg_left hSik_ge (hraw_nn i idx)

/-- Coordinatewise action of three `Fin 3` permutations on `Atom27 = Fin 3 × Fin 3 × Fin 3`. -/
def permAtom27 (σ : Fin 3 → Equiv.Perm (Fin 3)) : Equiv.Perm Atom27 :=
  (σ 0).prodCongr ((σ 1).prodCongr (σ 2))

lemma atomCoord_permAtom27 (σ : Fin 3 → Equiv.Perm (Fin 3)) (i : Fin 3) (idx : Atom27) :
    atomCoord i (permAtom27 σ idx) = σ i (atomCoord i idx) := by
  rcases idx with ⟨r, c, l⟩
  fin_cases i <;> rfl

lemma map_permAtom27_atomSlice (σ : Fin 3 → Equiv.Perm (Fin 3)) (i m : Fin 3) :
    (atomSlice i m).map (permAtom27 σ).toEmbedding = atomSlice i (σ i m) := by
  ext idx
  simp only [Finset.mem_map_equiv, mem_atomSlice]
  constructor
  · intro h
    have h1 := atomCoord_permAtom27 σ i ((permAtom27 σ).symm idx)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, h]
  · intro h
    have h1 := atomCoord_permAtom27 σ i ((permAtom27 σ).symm idx)
    simp only [Equiv.apply_symm_apply] at h1
    exact (σ i).injective (h1.symm.trans h)

private def shiftFin3Perm (d : Fin 3) : Equiv.Perm (Fin 3) where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d

private lemma eq_add_one_or_add_two_of_ne (d j : Fin 3) (h : d ≠ j) :
    j = d + 1 ∨ j = d + 2 := by
  fin_cases d <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- The **hard-slice 27-atom polytope** for 3-agent additive goods at ratio `α`:
every agent's three slices sum to `1`, and for every divider `d` and other agent `j ≠ d`, both
slices `1` and `2` of `d` have `j`-value strictly below `α`. -/
def IsHardSliceTensor27Goods (α : ℝ) (w : Fin 3 → Atom27 → ℝ) : Prop :=
  IsUnitSliceTensor27 w ∧
    ∀ (d j : Fin 3), d ≠ j →
      bundleVal (w j) (atomSlice d 1) < α ∧ bundleVal (w j) (atomSlice d 2) < α

/-- Reduction of 3-agent additive goods MMS (`α ≤ 1`) to `IsHardSliceTensor27Goods α`. -/
theorem exists_alphaMMSGoods_of_hardSliceTensor27 {α : ℝ} (hα1 : α ≤ 1)
    (hHard : ∀ w : Fin 3 → Atom27 → ℝ, IsHardSliceTensor27Goods α w →
      ∃ Q : Fin 3 → Finset Atom27, IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i))
    {M : Type*} [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ)
    (hv : ∀ (i : Fin 3) (e : M), 0 ≤ v i e) :
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A := by
  refine exists_alphaMMSGoods_of_unitSliceTensor27 (fun w hw => ?_) v hv
  by_contra hno
  have hex_slice : ∀ d : Fin 3, ∃ kd : Fin 3,
      ∀ (j k : Fin 3), d ≠ j → k ≠ kd → bundleVal (w j) (atomSlice d k) < α := by
    intro d
    let j₁ : Fin 3 := d + 1
    let j₂ : Fin 3 := d + 2
    let π : Equiv.Perm (Fin 3) := shiftFin3Perm d
    have hπ0 : π 0 = d := by simp [π, shiftFin3Perm]
    have hπ1 : π 1 = j₁ := by simp [π, shiftFin3Perm, j₁, add_comm]
    have hπ2 : π 2 = j₂ := by simp [π, shiftFin3Perm, j₂, add_comm]
    have hsum1 : ∑ k : Fin 3, bundleVal (w j₁) (atomSlice d k) = 3 := by
      rw [sum_bundleVal_of_isPartition (isPartition_atomSlice d) (w j₁), hw.sum_univ_eq_three j₁]
    have hsum2 : ∑ k : Fin 3, bundleVal (w j₂) (atomSlice d k) = 3 := by
      rw [sum_bundleVal_of_isPartition (isPartition_atomSlice d) (w j₂), hw.sum_univ_eq_three j₂]
    have hex1 : ∃ kd : Fin 3, α ≤ bundleVal (w j₁) (atomSlice d kd) := by
      by_contra hall1
      push Not at hall1
      have : bundleVal (w j₁) (atomSlice d 0) + bundleVal (w j₁) (atomSlice d 1) +
          bundleVal (w j₁) (atomSlice d 2) = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum1
      linarith [hall1 0, hall1 1, hall1 2]
    have hex2 : ∃ kd' : Fin 3, α ≤ bundleVal (w j₂) (atomSlice d kd') := by
      by_contra hall2
      push Not at hall2
      have : bundleVal (w j₂) (atomSlice d 0) + bundleVal (w j₂) (atomSlice d 1) +
          bundleVal (w j₂) (atomSlice d 2) = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum2
      linarith [hall2 0, hall2 1, hall2 2]
    rcases hex1 with ⟨kd, hkd1⟩
    rcases hex2 with ⟨kd', hkd2⟩
    have hd_ok : ∀ k : Fin 3, α ≤ bundleVal (w (π 0)) (atomSlice d k) := by
      intro k; rw [hπ0, hw.2 d k]; exact hα1
    have hkd_eq : kd' = kd := by
      by_contra hne
      exact hno (exists_three_agent_of_distinct_bundles_goods w (fun _ => α) π
        (isPartition_atomSlice d) hd_ok (Ne.symm hne)
        (by simpa [hπ1] using hkd1) (by simpa [hπ2] using hkd2))
    rw [hkd_eq] at hkd2
    refine ⟨kd, fun j k hdj hkk => ?_⟩
    rcases eq_add_one_or_add_two_of_ne d j hdj with rfl | rfl
    · by_contra hge
      push Not at hge
      exact hno (exists_three_agent_of_distinct_bundles_goods w (fun _ => α) π
        (isPartition_atomSlice d) hd_ok hkk
        (by simpa [hπ1] using hge) (by simpa [hπ2] using hkd2))
    · by_contra hge
      push Not at hge
      exact hno (exists_three_agent_of_distinct_bundles_goods w (fun _ => α) π
        (isPartition_atomSlice d) hd_ok (Ne.symm hkk)
        (by simpa [hπ1] using hkd1) (by simpa [hπ2] using hge))
  choose kd hkd using hex_slice
  let σ : Fin 3 → Equiv.Perm (Fin 3) := fun d => Equiv.swap 0 (kd d)
  let Φ : Equiv.Perm Atom27 := permAtom27 σ
  let w' : Fin 3 → Atom27 → ℝ := fun i idx => w i (Φ idx)
  have hw'_hard : IsHardSliceTensor27Goods α w' := by
    refine ⟨⟨fun i idx => hw.1 i (Φ idx), fun i m => ?_⟩, fun d j hdj => ⟨?_, ?_⟩⟩
    · rw [← bundleVal_map Φ (w i) (atomSlice i m), map_permAtom27_atomSlice]
      exact hw.2 i (σ i m)
    · rw [← bundleVal_map Φ (w j) (atomSlice d 1), map_permAtom27_atomSlice]
      refine hkd d j (σ d 1) hdj ?_
      have hne0 : (1 : Fin 3) ≠ 0 := by decide
      exact fun h => hne0 ((σ d).injective (h.trans (Equiv.swap_apply_left 0 (kd d)).symm))
    · rw [← bundleVal_map Φ (w j) (atomSlice d 2), map_permAtom27_atomSlice]
      refine hkd d j (σ d 2) hdj ?_
      have hne0 : (2 : Fin 3) ≠ 0 := by decide
      exact fun h => hne0 ((σ d).injective (h.trans (Equiv.swap_apply_left 0 (kd d)).symm))
  rcases hHard w' hw'_hard with ⟨Q', hQ'_part, hQ'_val⟩
  refine hno ⟨mapPartition Φ Q', isPartition_mapPartition Φ hQ'_part, fun i => ?_⟩
  rw [mapPartition, bundleVal_map]
  exact hQ'_val i

end UnitAndHardSliceReduction

section SymmetryAndPairedCnC

/-- Every real triple `a : Fin 3 → ℝ` admits a permutation `π : Equiv.Perm (Fin 3)` sorting `a`
into nonincreasing order `a (π 2) ≤ a (π 1) ≤ a (π 0)`. -/
private lemma exists_sort3_perm (a : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), a (π 1) ≤ a (π 0) ∧ a (π 2) ≤ a (π 1) := by
  have haux : ∀ b : Fin 3 → ℝ, b 1 ≤ b 0 →
      ∃ π : Equiv.Perm (Fin 3), b (π 1) ≤ b (π 0) ∧ b (π 2) ≤ b (π 1) := by
    intro b hb01
    by_cases hb12 : b 2 ≤ b 1
    · exact ⟨Equiv.refl (Fin 3), hb01, hb12⟩
    · by_cases hb02 : b 2 ≤ b 0
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          rw [h0, h1]; exact hb02
        · have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h1, h2]; exact le_of_not_ge hb12
      · let π : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)
        have hπ0 : π 0 = 2 := by decide
        have hπ1 : π 1 = 0 := by decide
        have hπ2 : π 2 = 1 := by decide
        refine ⟨π, ?_, ?_⟩
        · rw [hπ0, hπ1]; exact le_of_not_ge hb02
        · rw [hπ1, hπ2]; exact hb01
  by_cases h01 : a 1 ≤ a 0
  · exact haux a h01
  · rcases haux (fun i => a (Equiv.swap 0 1 i)) (by simpa using le_of_not_ge h01) with
      ⟨π', h1, h2⟩
    exact ⟨π'.trans (Equiv.swap 0 1), h1, h2⟩

/-- Canonical equivalence between `Atom27 = Fin 3 × Fin 3 × Fin 3` and `Fin 3 → Fin 3`. -/
def atomEquivPi : Atom27 ≃ (Fin 3 → Fin 3) where
  toFun idx i := atomCoord i idx
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl

/-- Coordinate-index permutation of `Atom27` moving coordinate `d` to `π.symm d` so that
`atomCoord (π d) (coordPermAtom27 π idx) = atomCoord d idx`. -/
def coordPermAtom27 (π : Equiv.Perm (Fin 3)) : Equiv.Perm Atom27 where
  toFun idx := atomEquivPi.symm (fun i => atomEquivPi idx (π.symm i))
  invFun idx := atomEquivPi.symm (fun i => atomEquivPi idx (π i))
  left_inv idx := by simp
  right_inv idx := by simp

@[simp]
lemma coordPermAtom27_zero (π : Equiv.Perm (Fin 3)) :
    coordPermAtom27 π (0, 0, 0) = (0, 0, 0) := by
  have h (k : Fin 3) : atomCoord k (0, 0, 0) = 0 := by fin_cases k <;> rfl
  change (atomCoord (π.symm 0) (0, 0, 0), atomCoord (π.symm 1) (0, 0, 0),
    atomCoord (π.symm 2) (0, 0, 0)) = (0, 0, 0)
  rw [h, h, h]

lemma atomCoord_coordPermAtom27 (π : Equiv.Perm (Fin 3)) (j : Fin 3) (idx : Atom27) :
    atomCoord j (coordPermAtom27 π idx) = atomCoord (π.symm j) idx := by
  fin_cases j <;> rfl

lemma map_coordPermAtom27_atomSlice (π : Equiv.Perm (Fin 3)) (d s : Fin 3) :
    (atomSlice d s).map (coordPermAtom27 π).toEmbedding = atomSlice (π d) s := by
  ext idx
  simp only [Finset.mem_map_equiv, mem_atomSlice]
  have h := atomCoord_coordPermAtom27 π (π d) ((coordPermAtom27 π).symm idx)
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
  rw [h]

/-- The **48-fold symmetry-broken irreducible 27-atom counterexample space** at ratio `α`:
an 81-variable unit-slice tensor `w` with no `α`-good 3-partition, all singletons `< α`, all
non-apex off-diagonal slices `< α`, apex weights ordered `w 2 (0,0,0) ≤ w 1 (0,0,0) ≤ w 0 (0,0,0)`,
and cyclic non-zero slice pairs ordered `w_{d+1}(slice(d, 2)) ≤ w_{d+1}(slice(d, 1))`. -/
structure IsSymHardTensor27Goods (α : ℝ) (w : Fin 3 → Atom27 → ℝ) : Prop where
  unitSlice : IsUnitSliceTensor27 w
  singleton_lt : ∀ (i : Fin 3) (idx : Atom27), w i idx < α
  hardSlice_lt : ∀ (d j : Fin 3), d ≠ j →
    bundleVal (w j) (atomSlice d 1) < α ∧ bundleVal (w j) (atomSlice d 2) < α
  apex_01 : w 1 (0, 0, 0) ≤ w 0 (0, 0, 0)
  apex_12 : w 2 (0, 0, 0) ≤ w 1 (0, 0, 0)
  slice_sym0 : bundleVal (w 1) (atomSlice 0 2) ≤ bundleVal (w 1) (atomSlice 0 1)
  slice_sym1 : bundleVal (w 2) (atomSlice 1 2) ≤ bundleVal (w 2) (atomSlice 1 1)
  slice_sym2 : bundleVal (w 0) (atomSlice 2 2) ≤ bundleVal (w 0) (atomSlice 2 1)
  no_partition : ¬ ∃ Q : Fin 3 → Finset Atom27,
    IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i)

/-- **48-Fold Commuting Symmetry Reduction**:
For `α ≤ 1`, if `IsSymHardTensor27Goods α` is empty, then `ThreeAgentAdditiveGoodsMMS α` holds over
every finite set of indivisible goods `M`. -/
theorem threeAgentAdditiveGoodsMMS_of_noSymHardTensor27 {α : ℝ} (hα1 : α ≤ 1)
    (hNo : ¬ ∃ w : Fin 3 → Atom27 → ℝ, IsSymHardTensor27Goods α w) :
    ThreeAgentAdditiveGoodsMMS α := by
  intro M _ _ v hv
  refine exists_alphaMMSGoods_of_hardSliceTensor27 hα1 (fun w₀ hw₀ => ?_) v hv
  by_contra hno₀
  -- Step 1: Permute agents and their corresponding Atom27 coordinates simultaneously to sort `(0,0,0)`.
  rcases exists_sort3_perm (fun i => w₀ i (0, 0, 0)) with ⟨π, hπ01, hπ12⟩
  let Ψ : Equiv.Perm Atom27 := coordPermAtom27 π
  let w₁ : Fin 3 → Atom27 → ℝ := fun i idx => w₀ (π i) (Ψ idx)
  have hw₁_hard : IsHardSliceTensor27Goods α w₁ := by
    refine ⟨⟨fun i idx => hw₀.1.1 (π i) (Ψ idx), fun i s => ?_⟩, fun d j hdj => ⟨?_, ?_⟩⟩
    · rw [← bundleVal_map Ψ (w₀ (π i)) (atomSlice i s), map_coordPermAtom27_atomSlice]
      exact hw₀.1.2 (π i) s
    · rw [← bundleVal_map Ψ (w₀ (π j)) (atomSlice d 1), map_coordPermAtom27_atomSlice]
      exact (hw₀.2 (π d) (π j) (π.injective.ne hdj)).1
    · rw [← bundleVal_map Ψ (w₀ (π j)) (atomSlice d 2), map_coordPermAtom27_atomSlice]
      exact (hw₀.2 (π d) (π j) (π.injective.ne hdj)).2
  have hno₁ : ¬ ∃ Q₁ : Fin 3 → Finset Atom27,
      IsPartition 3 Q₁ ∧ ∀ i : Fin 3, α ≤ bundleVal (w₁ i) (Q₁ i) := by
    rintro ⟨Q₁, hQ₁_part, hQ₁_val⟩
    let Q₀ : Fin 3 → Finset Atom27 := fun i => (Q₁ (π.symm i)).map Ψ.toEmbedding
    have hQ₀_part : IsPartition 3 Q₀ :=
      isPartition_mapPartition Ψ (isPartition_comp_perm hQ₁_part π.symm)
    refine hno₀ ⟨Q₀, hQ₀_part, fun i => ?_⟩
    have h := hQ₁_val (π.symm i)
    simpa [Q₀, w₁, bundleVal_map] using h
  -- Step 2: Independently reflect `1 ↔ 2` along each coordinate `d ∈ {0, 1, 2}` (fixing `(0,0,0)`).
  let σ : Fin 3 → Equiv.Perm (Fin 3) := fun
    | 0 => if bundleVal (w₁ 1) (atomSlice 0 2) ≤ bundleVal (w₁ 1) (atomSlice 0 1) then
             Equiv.refl (Fin 3) else Equiv.swap 1 2
    | 1 => if bundleVal (w₁ 2) (atomSlice 1 2) ≤ bundleVal (w₁ 2) (atomSlice 1 1) then
             Equiv.refl (Fin 3) else Equiv.swap 1 2
    | 2 => if bundleVal (w₁ 0) (atomSlice 2 2) ≤ bundleVal (w₁ 0) (atomSlice 2 1) then
             Equiv.refl (Fin 3) else Equiv.swap 1 2
  have hσ_zero : ∀ d : Fin 3, σ d 0 = 0 := by
    intro d; fin_cases d <;> (dsimp only [σ]; split_ifs <;> decide)
  have hσ_12 : ∀ (d : Fin 3) (s : Fin 3), (s = 1 ∨ s = 2) → (σ d s = 1 ∨ σ d s = 2) := by
    intro d s hs
    fin_cases d <;> (
      dsimp only [σ]
      split_ifs
      · exact hs
      · rcases hs with rfl | rfl <;> decide)
  let Φ : Equiv.Perm Atom27 := permAtom27 σ
  have hΦ_zero : Φ (0, 0, 0) = (0, 0, 0) := by
    simp [Φ, permAtom27, hσ_zero 0, hσ_zero 1, hσ_zero 2]
  let w₂ : Fin 3 → Atom27 → ℝ := fun i idx => w₁ i (Φ idx)
  have hw₂_unit : IsUnitSliceTensor27 w₂ := by
    refine ⟨fun i idx => hw₁_hard.1.1 i (Φ idx), fun i m => ?_⟩
    rw [← bundleVal_map Φ (w₁ i) (atomSlice i m), map_permAtom27_atomSlice]
    exact hw₁_hard.1.2 i (σ i m)
  have hno₂ : ¬ ∃ Q₂ : Fin 3 → Finset Atom27,
      IsPartition 3 Q₂ ∧ ∀ i : Fin 3, α ≤ bundleVal (w₂ i) (Q₂ i) := by
    rintro ⟨Q₂, hQ₂_part, hQ₂_val⟩
    refine hno₁ ⟨mapPartition Φ Q₂, isPartition_mapPartition Φ hQ₂_part, fun i => ?_⟩
    rw [mapPartition, bundleVal_map]
    exact hQ₂_val i
  have hw₂_sing : ∀ (i : Fin 3) (idx : Atom27), w₂ i idx < α := by
    intro i idx
    by_contra hge
    push Not at hge
    have hmms1 : maximinShare 3 (w₂ i) = 1 := hw₂_unit.maximinShare_eq_one i
    rcases alphaMMSGoods_of_singleton hα1 w₂ hw₂_unit.1
      (by simpa [hmms1] using hge : α * maximinShare 3 (w₂ i) ≤ w₂ i idx) with ⟨Q₂, hQ₂p, hQ₂v⟩
    refine hno₂ ⟨Q₂, hQ₂p, fun j => ?_⟩
    have hj := hQ₂v j
    rw [hw₂_unit.maximinShare_eq_one j, mul_one] at hj
    exact hj
  have hw₂_hard : ∀ (d j : Fin 3), d ≠ j →
      bundleVal (w₂ j) (atomSlice d 1) < α ∧ bundleVal (w₂ j) (atomSlice d 2) < α := by
    intro d j hdj
    constructor
    · rw [← bundleVal_map Φ (w₁ j) (atomSlice d 1), map_permAtom27_atomSlice]
      rcases hσ_12 d 1 (Or.inl rfl) with h1 | h2
      · rw [h1]; exact (hw₁_hard.2 d j hdj).1
      · rw [h2]; exact (hw₁_hard.2 d j hdj).2
    · rw [← bundleVal_map Φ (w₁ j) (atomSlice d 2), map_permAtom27_atomSlice]
      rcases hσ_12 d 2 (Or.inr rfl) with h1 | h2
      · rw [h1]; exact (hw₁_hard.2 d j hdj).1
      · rw [h2]; exact (hw₁_hard.2 d j hdj).2
  refine hNo ⟨w₂, {
    unitSlice := hw₂_unit
    singleton_lt := hw₂_sing
    hardSlice_lt := hw₂_hard
    apex_01 := by simpa [w₂, hΦ_zero, w₁, Ψ] using hπ01
    apex_12 := by simpa [w₂, hΦ_zero, w₁, Ψ] using hπ12
    slice_sym0 := by
      rw [← bundleVal_map Φ (w₁ 1) (atomSlice 0 2), ← bundleVal_map Φ (w₁ 1) (atomSlice 0 1),
        map_permAtom27_atomSlice, map_permAtom27_atomSlice]
      dsimp only [σ]
      split_ifs with h
      · exact h
      · have h1 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        have h2 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
        rw [h1, h2]
        exact le_of_not_ge h
    slice_sym1 := by
      rw [← bundleVal_map Φ (w₁ 2) (atomSlice 1 2), ← bundleVal_map Φ (w₁ 2) (atomSlice 1 1),
        map_permAtom27_atomSlice, map_permAtom27_atomSlice]
      dsimp only [σ]
      split_ifs with h
      · exact h
      · have h1 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        have h2 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
        rw [h1, h2]
        exact le_of_not_ge h
    slice_sym2 := by
      rw [← bundleVal_map Φ (w₁ 0) (atomSlice 2 2), ← bundleVal_map Φ (w₁ 0) (atomSlice 2 1),
        map_permAtom27_atomSlice, map_permAtom27_atomSlice]
      dsimp only [σ]
      split_ifs with h
      · exact h
      · have h1 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        have h2 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
        rw [h1, h2]
        exact le_of_not_ge h
    no_partition := hno₂
  }⟩

/-- Helper building an explicit `Equiv.Perm (Fin 3)` sending `(0, 1, 2) ↦ (a, b, c)` for three
pairwise distinct elements `a, b, c : Fin 3`. -/
private noncomputable def permOfTriple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) := by
  let f : Fin 3 → Fin 3 := fun
    | 0 => a
    | 1 => b
    | 2 => c
  have hinj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy hab
    · exact absurd hxy hac
    · exact absurd hxy.symm hab
    · rfl
    · exact absurd hxy hbc
    · exact absurd hxy.symm hac
    · exact absurd hxy.symm hbc
    · rfl
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

/-- **Paired Single-Slice Cut-and-Choose Dichotomy**:
For any `w` satisfying `IsSymHardTensor27Goods α w` (`α ≤ 1`), cutter `i₁ : Fin 3`, slice
`sk : Fin 3`, subset `S ⊆ atomSlice i₁ sk`, and distinct remaining agents `j₁, j₂`, either both
`bundleVal (w j₁) S < α` and `bundleVal (w j₂) S < α`, or both `3 - 2 * α < bundleVal (w j₁) S`
and `3 - 2 * α < bundleVal (w j₂) S`. -/
theorem IsSymHardTensor27Goods.paired_cnc_dichotomy {α : ℝ} {w : Fin 3 → Atom27 → ℝ}
    (hw : IsSymHardTensor27Goods α w) (hα1 : α ≤ 1)
    {i₁ sk j₁ j₂ : Fin 3} (hj₁ : j₁ ≠ i₁) (hj₂ : j₂ ≠ i₁) (hj₁₂ : j₁ ≠ j₂)
    {S : Finset Atom27} (hS : S ⊆ atomSlice i₁ sk) :
    (bundleVal (w j₁) S < α ∧ bundleVal (w j₂) S < α) ∨
      (3 - 2 * α < bundleVal (w j₁) S ∧ 3 - 2 * α < bundleVal (w j₂) S) := by
  let sk₁ : Fin 3 := sk + 1
  let sk₂ : Fin 3 := sk + 2
  have hsk₁ : sk₁ ≠ sk := by fin_cases sk <;> decide
  have hsk₂ : sk₂ ≠ sk := by fin_cases sk <;> decide
  have hsk₁₂ : sk₂ ≠ sk₁ := by fin_cases sk <;> decide
  let X : Finset Atom27 := atomSlice i₁ sk₁
  have hX_sub : X ⊆ Finset.univ \ S := by
    intro idx hidx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hmemS
    exact Finset.disjoint_left.mp ((isPartition_atomSlice i₁).1 sk₁ sk hsk₁) hidx (hS hmemS)
  have hY_sub : atomSlice i₁ sk₂ ⊆ (Finset.univ \ S) \ X := by
    intro idx hidx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun hmemS =>
        Finset.disjoint_left.mp ((isPartition_atomSlice i₁).1 sk₂ sk hsk₂) hidx (hS hmemS),
      fun hmemX => Finset.disjoint_left.mp ((isPartition_atomSlice i₁).1 sk₂ sk₁ hsk₁₂) hidx hmemX⟩
  have hcutX : α ≤ bundleVal (w i₁) X := by
    rw [hw.unitSlice.2 i₁ sk₁]; exact hα1
  have hcutY : α ≤ bundleVal (w i₁) ((Finset.univ \ S) \ X) := by
    refine le_trans ?_ (bundleVal_mono (hw.unitSlice.1 i₁) hY_sub)
    rw [hw.unitSlice.2 i₁ sk₂]; exact hα1
  have hcompl (j : Fin 3) : bundleVal (w j) (Finset.univ \ S) = 3 - bundleVal (w j) S := by
    rw [bundleVal_sdiff (w j) (Finset.subset_univ S)]
    have huniv : bundleVal (w j) Finset.univ = 3 := hw.unitSlice.sum_univ_eq_three j
    rw [huniv]
  -- Role 1: `j₁` recipient, `i₁` cutter, `j₂` chooser cannot succeed
  have hfail1 : ¬ (α ≤ bundleVal (w j₁) S ∧ bundleVal (w j₂) S ≤ 3 - 2 * α) := by
    rintro ⟨h1, h2⟩
    let π₁ : Equiv.Perm (Fin 3) := permOfTriple hj₁ hj₁₂ hj₂.symm
    have hp0 : π₁ 0 = j₁ := rfl
    have hp1 : π₁ 1 = i₁ := rfl
    have hp2 : π₁ 2 = j₂ := rfl
    refine hw.no_partition (exists_three_agent_of_bundle_goods w (fun _ => α) π₁ hX_sub
      (by simpa [hp0] using h1) (by simpa [hp1] using hcutX) (by simpa [hp1] using hcutY) ?_)
    rw [hp2, hcompl j₂]; linarith
  -- Role 2: `j₂` recipient, `i₁` cutter, `j₁` chooser cannot succeed
  have hfail2 : ¬ (α ≤ bundleVal (w j₂) S ∧ bundleVal (w j₁) S ≤ 3 - 2 * α) := by
    rintro ⟨h2, h1⟩
    let π₂ : Equiv.Perm (Fin 3) := permOfTriple hj₂ hj₁₂.symm hj₁.symm
    have hp0 : π₂ 0 = j₂ := rfl
    have hp1 : π₂ 1 = i₁ := rfl
    have hp2 : π₂ 2 = j₁ := rfl
    refine hw.no_partition (exists_three_agent_of_bundle_goods w (fun _ => α) π₂ hX_sub
      (by simpa [hp0] using h2) (by simpa [hp1] using hcutX) (by simpa [hp1] using hcutY) ?_)
    rw [hp2, hcompl j₁]; linarith
  by_cases hx : bundleVal (w j₁) S < α
  · left
    refine ⟨hx, ?_⟩
    by_contra hy
    push Not at hy
    exact hfail2 ⟨hy, by linarith⟩
  · right
    push Not at hx
    have hy : 3 - 2 * α < bundleVal (w j₂) S := by
      by_contra hle
      push Not at hle
      exact hfail1 ⟨hx, hle⟩
    refine ⟨?_, hy⟩
    by_contra hle1
    push Not at hle1
    exact hfail2 ⟨by linarith, hle1⟩

end SymmetryAndPairedCnC

end TruthMines.ThreeAgentMMS
