module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import TruthMines.Results.GracefulSupertreeLeafCompression.LeadingLeafCompression

/-!
# In-Span Graceful Supertree Completion of Height-Ordered BFS Level Systems

Given any finite tree `T : SimpleGraph V` realized by a height-ordered BFS level system
`S : HeightOrderedLevelSystem h` (`HeightOrderedTreeRealization T S`), this module constructs the
completed supertree `hostGraph T R` on `M + 1` vertices (`M = S.compressedSpan =
2m + 1 - h - t_h - ∑_{i = 1}^{h - 1} jf(i)`) together with its graceful labeling
`hostLabel S : HostVertex S → Fin (M + 1)`:

* **Exact vertex partition (`hostLabel_bijective`)**: Original tree coordinates
  `OrigCoord S = Σ i : Fin (h + 1), Fin (S.t i)` and compressed auxiliary coordinates
  `AuxCoord S = Σ i : Fin h, Fin (S.auxCount i)` have combined cardinality `M + 1` and map
  injectively—hence bijectively—onto `Fin (M + 1)`.
* **Strict acyclic host termination (`auxHost_strict_level`)**: Every auxiliary vertex `a` at
  intermediate level `i` attaches to `auxHost S a = (labelEquiv S).symm (auxTargetVal S a)`; by
  `host_raw_strict_acyclic_window`, whenever `auxHost S a = Sum.inr a'`, `a.1.val < a'.1.val`,
  guaranteeing connectivity into `OrigCoord S` in at most `h - i` steps and ruling out loops.
* **Exact edge-difference separation and tree structure (`hasGracefulSupertreeOfSize_of_realization`)**:
  All original and auxiliary edges carry pairwise distinct differences in `{1, ..., M}`, giving
  `IsGracefulLabeling (hostGraph T R) M (hostLabel S)`; combining `edgeCard_le_of_isRangeRelaxedGraceful`
  (`|E| ≤ M`) with `(hostGraph T R).Connected` (`M + 1 ≤ |E| + 1`) yields `|E| + 1 = M + 1` and
  hence `(hostGraph T R).IsTree` via `SimpleGraph.isTree_iff_connected_and_card`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GracefulSupertreeLeafCompression

section CoordinatesAndVertexBijection

variable {h : ℕ} (S : HeightOrderedLevelSystem h)

/-- Original tree vertex coordinates `(i, j)` with `0 ≤ i ≤ h` and `0 ≤ j < t_i`. -/
abbrev OrigCoord : Type :=
  Σ i : Fin (h + 1), Fin (S.t i.val)

/-- Number of compressed auxiliary vertices at level `i`: `t_i - 1 - jf(i)` for `1 ≤ i < h`,
and `0` otherwise. -/
def HeightOrderedLevelSystem.auxCount (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i < h then S.t i - 1 - S.jf i else 0

/-- Compressed auxiliary vertex coordinates `(i, k)` with `1 ≤ i < h` and
`0 ≤ k < t_i - 1 - jf(i)` (representing level-`i` rank `j = jf(i) + 1 + k`). -/
abbrev AuxCoord : Type :=
  Σ i : Fin h, Fin (S.auxCount i.val)

/-- Disjoint union of original tree coordinates and compressed auxiliary coordinates. -/
abbrev HostVertex : Type :=
  OrigCoord S ⊕ AuxCoord S

theorem auxCoord_level_bounds (a : AuxCoord S) :
    1 ≤ a.1.val ∧ a.1.val < h ∧ a.2.val < S.t a.1.val - 1 - S.jf a.1.val := by
  have hk := a.2.isLt
  unfold HeightOrderedLevelSystem.auxCount at hk
  split_ifs at hk with hcond
  · exact ⟨hcond.1, hcond.2, hk⟩
  · omega

/-- Rank `j = jf(i) + 1 + k` at level `i` associated to an auxiliary vertex `a = ⟨i, k⟩`. -/
def auxRank (a : AuxCoord S) : ℕ :=
  S.jf a.1.val + 1 + a.2.val

theorem auxRank_bounds (a : AuxCoord S) :
    S.jf a.1.val < auxRank S a ∧ auxRank S a < S.t a.1.val := by
  obtain ⟨_, hih, hk⟩ := auxCoord_level_bounds S a
  have hjf := S.hjf_lt a.1.val hih
  unfold auxRank
  omega

theorem card_origCoord : Fintype.card (OrigCoord S) = S.edgeCount + 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => S.t i) (h + 1)]
  rw [Finset.sum_range_succ', S.ht_zero]
  unfold HeightOrderedLevelSystem.edgeCount
  omega

private theorem prefix_auxCount_sum (k : ℕ) :
    k < h →
      ∑ i ∈ Finset.Ico 1 (k + 1), (S.t i - 1 - S.jf i) =
        S.prefixEdges (k + 1) + 1 - (k + 1) - S.t (k + 1) - S.prefixSaving k := by
  induction k with
  | zero =>
    intro _
    simp [HeightOrderedLevelSystem.prefixEdges_one, HeightOrderedLevelSystem.prefixSaving_zero]
  | succ k ih =>
    intro hk1
    have ihk := ih (by omega)
    rw [Finset.sum_Ico_succ_top (by omega), ihk]
    have hpe2 : S.prefixEdges (k + 2) = S.prefixEdges (k + 1) + S.t (k + 2) :=
      S.prefixEdges_succ (k + 1)
    have hex_k := S.prefixSaving_add_le_prefixEdges k (by omega)
    have hex_k1 := S.prefixSaving_add_le_prefixEdges (k + 1) hk1
    have hjf := S.hjf_lt (k + 1) (by omega)
    have htk1 := S.ht_pos (k + 1) (by omega)
    have htk2 := S.ht_pos (k + 2) (by omega)
    rw [show k + 1 + 1 = k + 2 from rfl] at hex_k1 ⊢
    rw [S.prefixSaving_succ, hpe2]
    rw [S.prefixSaving_succ, hpe2] at hex_k1
    omega

theorem card_auxCoord :
    Fintype.card (AuxCoord S) = S.compressedSpan - S.edgeCount := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => S.auxCount i) h]
  have hrange : ∑ i ∈ Finset.range h, S.auxCount i =
      ∑ i ∈ Finset.Ico 1 h, (S.t i - 1 - S.jf i) := by
    have hsplit : Finset.range h = insert 0 (Finset.Ico 1 h) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := S.hh
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hz : S.auxCount 0 = 0 := by simp [HeightOrderedLevelSystem.auxCount]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    simp [HeightOrderedLevelSystem.auxCount, hi.1, hi.2]
  rw [hrange]
  obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by have := S.hh; omega⟩
  have hstep := prefix_auxCount_sum S k (by omega)
  have hIco : Finset.Ico 1 h = Finset.Ico 1 (k + 1) := by rw [hk]
  have hps : S.prefixSaving k = S.leadingLeafSaving := by
    rw [← S.prefixSaving_pred_h]; congr 1; omega
  have hpe : S.prefixEdges (k + 1) = S.edgeCount := by
    rw [← congrArg S.prefixEdges hk, S.prefixEdges_h]
  have hth : S.t (k + 1) = S.t h := congrArg S.t hk.symm
  have hex := S.leadingLeafSaving_le_interiorExcess
  rw [hIco, hstep]
  unfold HeightOrderedLevelSystem.compressedSpan HeightOrderedLevelSystem.okechukwuSpan
  omega

theorem card_hostVertex :
    Fintype.card (HostVertex S) = S.compressedSpan + 1 := by
  rw [Fintype.card_sum, card_origCoord, card_auxCoord]
  have hb := S.compressedSpan_bounds.1
  omega

/-- Maximum raw label on the even-level parity branch (`[0, evenMax]`). -/
def evenMax : ℕ :=
  if h % 2 = 0 then S.levelPos h + S.t h - 1 else S.levelPos (h - 1) + S.t (h - 1) - 1

/-- Maximum raw label on the odd-level parity branch (`[1, oddMax]`, reflected to
`[evenMax + 1, compressedSpan]`). -/
def oddMax : ℕ :=
  if h % 2 = 1 then S.levelPos h + S.t h - 1 else S.levelPos (h - 1) + S.t (h - 1) - 1

theorem evenMax_add_oddMax : evenMax S + oddMax S = S.compressedSpan := by
  unfold evenMax oddMax
  have hp := S.parity_endpoint_sum_eq_compressedSpan
  rcases Nat.mod_two_eq_zero_or_one h with h0 | h1
  · simp [h0]
    omega
  · simp [h1]
    omega

theorem levelPos_mono_same_parity (d : ℕ) :
    ∀ i : ℕ, i + 2 * d ≤ h → S.levelPos i ≤ S.levelPos (i + 2 * d) := by
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hle
    have ihd := ih i (by omega)
    have hstep := S.levelPos_step_ge_t (i := i + 2 * d) (by omega)
    have hidx : i + 2 * d + 2 = i + 2 * (d + 1) := by ring
    rw [hidx] at hstep
    omega

theorem levelPos_pos_of_odd {i : ℕ} (hi : i ≤ h) (hodd : i % 2 = 1) :
    1 ≤ S.levelPos i := by
  obtain ⟨d, rfl⟩ : ∃ d, i = 1 + 2 * d := ⟨i / 2, by omega⟩
  have hm := levelPos_mono_same_parity S d 1 hi
  rw [S.levelPos_one] at hm
  exact hm

theorem level_end_le_evenMax {i : ℕ} (hi : i ≤ h) (heven : i % 2 = 0) :
    S.levelPos i + S.t i - 1 ≤ evenMax S := by
  unfold evenMax
  rcases Nat.mod_two_eq_zero_or_one h with h0 | h1
  · simp only [h0, ↓reduceIte]
    obtain ⟨d, hd⟩ : ∃ d, h = i + 2 * d := ⟨(h - i) / 2, by omega⟩
    have hm := S.levelPos_end_mono_same_parity d i (by omega)
    rwa [← hd] at hm
  · have hne : ¬ h % 2 = 0 := by omega
    simp only [hne, ↓reduceIte]
    have hle1 : i ≤ h - 1 := by omega
    obtain ⟨d, hd⟩ : ∃ d, h - 1 = i + 2 * d := ⟨(h - 1 - i) / 2, by omega⟩
    have hm := S.levelPos_end_mono_same_parity d i (by omega)
    rwa [← hd] at hm

theorem level_end_le_oddMax {i : ℕ} (hi : i ≤ h) (hodd : i % 2 = 1) :
    S.levelPos i + S.t i - 1 ≤ oddMax S := by
  unfold oddMax
  rcases Nat.mod_two_eq_zero_or_one h with h0 | h1
  · have hne : ¬ h % 2 = 1 := by omega
    simp only [hne, ↓reduceIte]
    have hle1 : i ≤ h - 1 := by have := S.hh; omega
    obtain ⟨d, hd⟩ : ∃ d, h - 1 = i + 2 * d := ⟨(h - 1 - i) / 2, by have := S.hh; omega⟩
    have hm := S.levelPos_end_mono_same_parity d i (by omega)
    rwa [← hd] at hm
  · simp only [h1, ↓reduceIte]
    obtain ⟨d, hd⟩ : ∃ d, h = i + 2 * d := ⟨(h - i) / 2, by omega⟩
    have hm := S.levelPos_end_mono_same_parity d i (by omega)
    rwa [← hd] at hm

/-- Raw unreflected label: `levelPos i + j` for original `(i, j)`, and
`levelPos (i - 1) + t_{i - 1} + k` for auxiliary `(i, k)`. -/
def hostRaw : HostVertex S → ℕ
  | Sum.inl p => S.levelPos p.1.val + p.2.val
  | Sum.inr a => S.levelPos (a.1.val - 1) + S.t (a.1.val - 1) + a.2.val

/-- Parity branch indicator (`true` = Even-Side `[0, evenMax]`, `false` = Odd-Side
`[evenMax + 1, compressedSpan]`). -/
def isEvenSide : HostVertex S → Bool
  | Sum.inl p => p.1.val % 2 == 0
  | Sum.inr a => a.1.val % 2 == 1

/-- Base level index on the vertex's own parity branch (`i` for original `(i, j)`, `i - 1` for
auxiliary `(i, k)`). -/
def sideBaseLevel : HostVertex S → ℕ
  | Sum.inl p => p.1.val
  | Sum.inr a => a.1.val - 1

theorem hostRaw_evenSide_le (x : HostVertex S) (he : isEvenSide S x = true) :
    hostRaw S x ≤ evenMax S := by
  rcases x with ⟨i, j⟩ | a
  · simp only [isEvenSide, beq_iff_eq] at he
    have hi : i.val ≤ h := Nat.le_of_lt_succ i.isLt
    have hj : j.val < S.t i.val := j.isLt
    have hle := level_end_le_evenMax S hi he
    dsimp only [hostRaw]
    omega
  · simp only [isEvenSide, beq_iff_eq] at he
    obtain ⟨hi1, hih, hk⟩ := auxCoord_level_bounds S a
    have hgap := S.levelPos_gap_width hi1 hih
    have hev1 : (a.1.val + 1) % 2 = 0 := by omega
    have hle := level_end_le_evenMax S (by omega) hev1
    have ht := S.ht_pos (a.1.val + 1) (by omega)
    dsimp only [hostRaw]
    omega

theorem hostRaw_oddSide_bounds (x : HostVertex S) (ho : isEvenSide S x = false) :
    1 ≤ hostRaw S x ∧ hostRaw S x ≤ oddMax S := by
  rcases x with ⟨i, j⟩ | a
  · simp only [isEvenSide, beq_eq_false_iff_ne] at ho
    have hodd : i.val % 2 = 1 := by omega
    have hi : i.val ≤ h := Nat.le_of_lt_succ i.isLt
    have hj : j.val < S.t i.val := j.isLt
    have hpos := levelPos_pos_of_odd S hi hodd
    have hle := level_end_le_oddMax S hi hodd
    dsimp only [hostRaw]
    omega
  · simp only [isEvenSide, beq_eq_false_iff_ne] at ho
    obtain ⟨hi1, hih, hk⟩ := auxCoord_level_bounds S a
    have hodd_prev : (a.1.val - 1) % 2 = 1 := by omega
    have hodd_next : (a.1.val + 1) % 2 = 1 := by omega
    have hpos := levelPos_pos_of_odd S (by omega) hodd_prev
    have hgap := S.levelPos_gap_width hi1 hih
    have hle := level_end_le_oddMax S (by omega) hodd_next
    have ht := S.ht_pos (a.1.val + 1) (by omega)
    dsimp only [hostRaw]
    omega

/-- Underlying natural-number label of `x : HostVertex S`: `hostRaw` on the even side, and
`compressedSpan + 1 - hostRaw` on the odd side. -/
def hostLabelVal (x : HostVertex S) : ℕ :=
  if isEvenSide S x = true then hostRaw S x else S.compressedSpan + 1 - hostRaw S x

theorem hostLabelVal_of_evenSide {x : HostVertex S} (he : isEvenSide S x = true) :
    hostLabelVal S x = hostRaw S x := by
  simp [hostLabelVal, he]

theorem hostLabelVal_of_oddSide {x : HostVertex S} (ho : isEvenSide S x = false) :
    hostLabelVal S x = S.compressedSpan + 1 - hostRaw S x := by
  simp [hostLabelVal, ho]

theorem hostLabelVal_lt (x : HostVertex S) : hostLabelVal S x < S.compressedSpan + 1 := by
  cases hs : isEvenSide S x
  · rw [hostLabelVal_of_oddSide S hs]
    have h1 := hostRaw_oddSide_bounds S x hs
    omega
  · rw [hostLabelVal_of_evenSide S hs]
    have h1 := hostRaw_evenSide_le S x hs
    have h2 := evenMax_add_oddMax S
    omega

/-- Vertex label in `Fin (S.compressedSpan + 1)`: `hostRaw` on the even side, and
`compressedSpan + 1 - hostRaw` on the odd side. -/
def hostLabel (x : HostVertex S) : Fin (S.compressedSpan + 1) :=
  ⟨hostLabelVal S x, hostLabelVal_lt S x⟩

theorem hostLabel_evenSide_le (x : HostVertex S) (he : isEvenSide S x = true) :
    (hostLabel S x).val ≤ evenMax S := by
  change hostLabelVal S x ≤ evenMax S
  rw [hostLabelVal_of_evenSide S he]
  exact hostRaw_evenSide_le S x he

theorem hostLabel_oddSide_gt (x : HostVertex S) (ho : isEvenSide S x = false) :
    evenMax S < (hostLabel S x).val := by
  change evenMax S < hostLabelVal S x
  rw [hostLabelVal_of_oddSide S ho]
  have hb := hostRaw_oddSide_bounds S x ho
  have hsum := evenMax_add_oddMax S
  omega

private theorem sideBaseLevel_parity_and_window (x : HostVertex S) :
    sideBaseLevel S x ≤ h ∧
    (isEvenSide S x = true → (sideBaseLevel S x) % 2 = 0) ∧
    (isEvenSide S x = false → (sideBaseLevel S x) % 2 = 1) ∧
    S.levelPos (sideBaseLevel S x) ≤ hostRaw S x ∧
    (sideBaseLevel S x + 1 < h → hostRaw S x < S.levelPos (sideBaseLevel S x + 2)) := by
  rcases x with ⟨i, j⟩ | a
  · dsimp only [sideBaseLevel, hostRaw, isEvenSide]
    refine ⟨Nat.le_of_lt_succ i.isLt, ?_, ?_, by omega, ?_⟩
    · intro h1; exact beq_iff_eq.mp h1
    · intro h1; have := beq_eq_false_iff_ne.mp h1; omega
    · intro h2
      have hstep := S.levelPos_step_ge_t h2
      have hj := j.isLt
      omega
  · obtain ⟨hi1, hih, hk⟩ := auxCoord_level_bounds S a
    dsimp only [sideBaseLevel, hostRaw, isEvenSide]
    refine ⟨by omega, ?_, ?_, by omega, ?_⟩
    · intro h1; have := beq_iff_eq.mp h1; omega
    · intro h1; have := beq_eq_false_iff_ne.mp h1; omega
    · intro _
      have hgap := S.levelPos_gap_width hi1 hih
      have hidx : a.1.val - 1 + 2 = a.1.val + 1 := by omega
      rw [hidx]
      omega

private theorem hostRaw_inj_of_same_side {x y : HostVertex S}
    (hside : isEvenSide S x = isEvenSide S y) (hraw : hostRaw S x = hostRaw S y) :
    x = y := by
  have wx := sideBaseLevel_parity_and_window S x
  have wy := sideBaseLevel_parity_and_window S y
  have hb_par : (sideBaseLevel S x) % 2 = (sideBaseLevel S y) % 2 := by
    cases hs : isEvenSide S x
    · have hsy : isEvenSide S y = false := by rw [← hside, hs]
      rw [wx.2.2.1 hs, wy.2.2.1 hsy]
    · have hsy : isEvenSide S y = true := by rw [← hside, hs]
      rw [wx.2.1 hs, wy.2.1 hsy]
  have hb_eq : sideBaseLevel S x = sideBaseLevel S y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : sideBaseLevel S x + 2 ≤ sideBaseLevel S y := by omega
      obtain ⟨d, hd⟩ : ∃ d, sideBaseLevel S y = (sideBaseLevel S x + 2) + 2 * d :=
        ⟨(sideBaseLevel S y - (sideBaseLevel S x + 2)) / 2, by omega⟩
      have hlt_raw : hostRaw S x < S.levelPos (sideBaseLevel S x + 2) :=
        wx.2.2.2.2 (by omega)
      have hmono := levelPos_mono_same_parity S d (sideBaseLevel S x + 2) (by omega)
      rw [← hd] at hmono
      have hley := wy.2.2.2.1
      omega
    · have h2 : sideBaseLevel S y + 2 ≤ sideBaseLevel S x := by omega
      obtain ⟨d, hd⟩ : ∃ d, sideBaseLevel S x = (sideBaseLevel S y + 2) + 2 * d :=
        ⟨(sideBaseLevel S x - (sideBaseLevel S y + 2)) / 2, by omega⟩
      have hlt_raw : hostRaw S y < S.levelPos (sideBaseLevel S y + 2) :=
        wy.2.2.2.2 (by omega)
      have hmono := levelPos_mono_same_parity S d (sideBaseLevel S y + 2) (by omega)
      rw [← hd] at hmono
      have hlex := wx.2.2.2.1
      omega
  rcases x with ⟨ix, jx⟩ | ax <;> rcases y with ⟨iy, jy⟩ | ay
  · dsimp only [sideBaseLevel] at hb_eq
    have hi_eq : ix = iy := Fin.ext hb_eq
    subst hi_eq
    dsimp only [hostRaw] at hraw
    have hj_eq : jx = jy := Fin.ext (by omega)
    rw [hj_eq]
  · exfalso
    dsimp only [sideBaseLevel] at hb_eq
    dsimp only [hostRaw] at hraw
    have hj := jx.isLt
    have hlp : S.levelPos ix.val = S.levelPos (ay.1.val - 1) := congrArg S.levelPos hb_eq
    have htx : S.t ix.val = S.t (ay.1.val - 1) := congrArg S.t hb_eq
    omega
  · exfalso
    dsimp only [sideBaseLevel] at hb_eq
    dsimp only [hostRaw] at hraw
    have hj := jy.isLt
    have hlp : S.levelPos (ax.1.val - 1) = S.levelPos iy.val := congrArg S.levelPos hb_eq
    have hty : S.t (ax.1.val - 1) = S.t iy.val := congrArg S.t hb_eq
    omega
  · dsimp only [sideBaseLevel] at hb_eq
    obtain ⟨hx1, _, _⟩ := auxCoord_level_bounds S ax
    obtain ⟨hy1, _, _⟩ := auxCoord_level_bounds S ay
    have hi_eq : ax.1 = ay.1 := Fin.ext (by omega)
    rcases ax with ⟨iax, kax⟩
    rcases ay with ⟨iay, kay⟩
    dsimp only at hi_eq
    subst hi_eq
    dsimp only [hostRaw] at hraw
    have hk_eq : kax = kay := Fin.ext (by omega)
    rw [hk_eq]

theorem hostLabel_injective : Function.Injective (hostLabel S) := by
  intro x y hxy
  have hval : hostLabelVal S x = hostLabelVal S y := congrArg Fin.val hxy
  cases hsx : isEvenSide S x <;> cases hsy : isEvenSide S y
  · -- both false (odd side)
    have hbx := hostRaw_oddSide_bounds S x hsx
    have hby := hostRaw_oddSide_bounds S y hsy
    have hsum := evenMax_add_oddMax S
    rw [hostLabelVal_of_oddSide S hsx, hostLabelVal_of_oddSide S hsy] at hval
    have hraw : hostRaw S x = hostRaw S y := by omega
    exact hostRaw_inj_of_same_side S (by rw [hsx, hsy]) hraw
  · -- x odd, y even: impossible
    have hgt := hostLabel_oddSide_gt S x hsx
    have hle := hostLabel_evenSide_le S y hsy
    have hval' : (hostLabel S x).val = (hostLabel S y).val := hval
    omega
  · -- x even, y odd: impossible
    have hle := hostLabel_evenSide_le S x hsx
    have hgt := hostLabel_oddSide_gt S y hsy
    have hval' : (hostLabel S x).val = (hostLabel S y).val := hval
    omega
  · -- both true (even side)
    rw [hostLabelVal_of_evenSide S hsx, hostLabelVal_of_evenSide S hsy] at hval
    exact hostRaw_inj_of_same_side S (by rw [hsx, hsy]) hval

/-- **`hostLabel S` is a bijection onto `Fin (S.compressedSpan + 1)`**. -/
theorem hostLabel_bijective : Function.Bijective (hostLabel S) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hostLabel_injective S, by rw [card_hostVertex, Fintype.card_fin]⟩

end CoordinatesAndVertexBijection

section HostAttachmentsAndCanonicalSupertree

variable {h : ℕ} (S : HeightOrderedLevelSystem h)

/-- Canonical equivalence `HostVertex S ≃ Fin (S.compressedSpan + 1)`. -/
noncomputable def labelEquiv : HostVertex S ≃ Fin (S.compressedSpan + 1) :=
  Equiv.ofBijective (hostLabel S) (hostLabel_bijective S)

theorem hostLabel_labelEquiv_symm (z : Fin (S.compressedSpan + 1)) :
    hostLabel S ((labelEquiv S).symm z) = z :=
  (labelEquiv S).apply_symm_apply z

/-- Raw unreflected host coordinate `levelPos i + t_i + childPrefix i (auxRank a) - 1` for
auxiliary vertex `a`. -/
def auxTargetRaw (a : AuxCoord S) : ℕ :=
  S.levelPos a.1.val + S.t a.1.val + S.childPrefix a.1.val (auxRank S a) - 1

theorem auxTargetRaw_window (a : AuxCoord S) :
    S.levelPos a.1.val + S.t a.1.val ≤ auxTargetRaw S a ∧
      auxTargetRaw S a < S.compressedSpan + 1 - S.levelPos (a.1.val + 1) := by
  obtain ⟨_, hih, _⟩ := auxCoord_level_bounds S a
  obtain ⟨hgt, hlt⟩ := auxRank_bounds S a
  exact S.host_raw_strict_acyclic_window hih hgt hlt

theorem auxTargetRaw_pos_and_le (a : AuxCoord S) :
    1 ≤ auxTargetRaw S a ∧ auxTargetRaw S a ≤ S.compressedSpan := by
  obtain ⟨_, hih, _⟩ := auxCoord_level_bounds S a
  obtain ⟨hlo, hhi⟩ := auxTargetRaw_window S a
  have hti := S.ht_pos a.1.val (le_of_lt hih)
  have hpos1 : 1 ≤ S.levelPos (a.1.val + 1) := by
    rcases Nat.mod_two_eq_zero_or_one (a.1.val + 1) with hev | hod
    · obtain ⟨_, hih', _⟩ := auxCoord_level_bounds S a
      have ha_odd : a.1.val % 2 = 1 := by omega
      have hpos_a := levelPos_pos_of_odd S (le_of_lt hih') ha_odd
      have hgap := S.levelPos_gap_width (by omega) hih'
      have ht_prev := S.ht_pos (a.1.val - 1) (by omega)
      omega
    · exact levelPos_pos_of_odd S hih hod
  omega

/-- Target host label in `Fin (S.compressedSpan + 1)` to which auxiliary vertex `a` attaches. -/
def auxTargetLabel (a : AuxCoord S) : Fin (S.compressedSpan + 1) :=
  if a.1.val % 2 = 0 then
    ⟨auxTargetRaw S a, by have := (auxTargetRaw_pos_and_le S a).2; omega⟩
  else
    ⟨S.compressedSpan + 1 - auxTargetRaw S a, by have := (auxTargetRaw_pos_and_le S a).1; omega⟩

/-- Unique host vertex in `HostVertex S` carrying label `auxTargetLabel S a`. -/
noncomputable def auxHost (a : AuxCoord S) : HostVertex S :=
  (labelEquiv S).symm (auxTargetLabel S a)

theorem hostLabel_auxHost (a : AuxCoord S) :
    hostLabel S (auxHost S a) = auxTargetLabel S a :=
  hostLabel_labelEquiv_symm S (auxTargetLabel S a)

/-- **Strict Acyclic Level Advance**:
Whenever the host of an auxiliary vertex `a` is another auxiliary vertex `a'`, its first (level)
coordinate strictly increases (`a.1.val < a'.1.val`). -/
theorem auxHost_strict_level (a a' : AuxCoord S) (hEq : auxHost S a = Sum.inr a') :
    a.1.val < a'.1.val := by
  by_contra hnot
  have hle : a'.1.val ≤ a.1.val := by omega
  obtain ⟨ha1, hah, _⟩ := auxCoord_level_bounds S a
  obtain ⟨ha'1, ha'h, hk'⟩ := auxCoord_level_bounds S a'
  obtain ⟨hwin_lo, hwin_hi⟩ := auxTargetRaw_window S a
  have hlbl : hostLabelVal S (Sum.inr a') = (auxTargetLabel S a).val := by
    change (hostLabel S (Sum.inr a')).val = (auxTargetLabel S a).val
    rw [← hEq, hostLabel_auxHost]
  have hgap' := S.levelPos_gap_width ha'1 ha'h
  have hraw'_lt : hostRaw S (Sum.inr a') < S.levelPos (a'.1.val + 1) := by
    dsimp only [hostRaw]
    omega
  rcases Nat.mod_two_eq_zero_or_one a.1.val with ha_ev | ha_od
  · -- a.1 is even: auxTargetLabel = auxTargetRaw
    have htarget : (auxTargetLabel S a).val = auxTargetRaw S a := by
      unfold auxTargetLabel; simp [ha_ev]
    rcases Nat.mod_two_eq_zero_or_one a'.1.val with ha'_ev | ha'_od
    · -- a'.1 is even: Sum.inr a' is on Odd-Side (isEvenSide = false)
      have hs' : isEvenSide S (Sum.inr a') = false := by
        simp [isEvenSide, ha'_ev]
      rw [hostLabelVal_of_oddSide S hs', htarget] at hlbl
      obtain ⟨d, hd⟩ : ∃ d, a.1.val + 1 = (a'.1.val + 1) + 2 * d :=
        ⟨(a.1.val - a'.1.val) / 2, by omega⟩
      have hmono := levelPos_mono_same_parity S d (a'.1.val + 1) (by omega)
      rw [← hd] at hmono
      have hb' := hostRaw_oddSide_bounds S (Sum.inr a') hs'
      have hsum := evenMax_add_oddMax S
      omega
    · -- a'.1 is odd: Sum.inr a' is on Even-Side (isEvenSide = true), and a'.1 + 1 ≤ a.1
      have hs' : isEvenSide S (Sum.inr a') = true := by
        simp [isEvenSide, ha'_od]
      rw [hostLabelVal_of_evenSide S hs', htarget] at hlbl
      have hle_even : a'.1.val + 1 ≤ a.1.val := by omega
      obtain ⟨d, hd⟩ : ∃ d, a.1.val = (a'.1.val + 1) + 2 * d :=
        ⟨(a.1.val - (a'.1.val + 1)) / 2, by omega⟩
      have hmono := levelPos_mono_same_parity S d (a'.1.val + 1) (by omega)
      rw [← hd] at hmono
      have hti := S.ht_pos a.1.val (le_of_lt hah)
      omega
  · -- a.1 is odd: auxTargetLabel = M + 1 - auxTargetRaw
    have htarget : (auxTargetLabel S a).val = S.compressedSpan + 1 - auxTargetRaw S a := by
      unfold auxTargetLabel
      have hne0 : ¬ a.1.val % 2 = 0 := by omega
      simp [hne0]
    rcases Nat.mod_two_eq_zero_or_one a'.1.val with ha'_ev | ha'_od
    · -- a'.1 is even: Sum.inr a' is on Odd-Side, and a'.1 + 1 ≤ a.1
      have hs' : isEvenSide S (Sum.inr a') = false := by
        simp [isEvenSide, ha'_ev]
      rw [hostLabelVal_of_oddSide S hs', htarget] at hlbl
      have hle_odd : a'.1.val + 1 ≤ a.1.val := by omega
      obtain ⟨d, hd⟩ : ∃ d, a.1.val = (a'.1.val + 1) + 2 * d :=
        ⟨(a.1.val - (a'.1.val + 1)) / 2, by omega⟩
      have hmono := levelPos_mono_same_parity S d (a'.1.val + 1) (by omega)
      rw [← hd] at hmono
      have hb' := hostRaw_oddSide_bounds S (Sum.inr a') hs'
      have hsum := evenMax_add_oddMax S
      have htb := auxTargetRaw_pos_and_le S a
      have hti := S.ht_pos a.1.val (le_of_lt hah)
      omega
    · -- a'.1 is odd: Sum.inr a' is on Even-Side
      have hs' : isEvenSide S (Sum.inr a') = true := by
        simp [isEvenSide, ha'_od]
      rw [hostLabelVal_of_evenSide S hs', htarget] at hlbl
      obtain ⟨d, hd⟩ : ∃ d, a.1.val + 1 = (a'.1.val + 1) + 2 * d :=
        ⟨(a.1.val - a'.1.val) / 2, by omega⟩
      have hmono := levelPos_mono_same_parity S d (a'.1.val + 1) (by omega)
      rw [← hd] at hmono
      have htb := auxTargetRaw_pos_and_le S a
      omega

theorem auxHost_ne_self (a : AuxCoord S) : auxHost S a ≠ Sum.inr a :=
  fun hEq => Nat.lt_irrefl a.1.val (auxHost_strict_level S a a hEq)

/-- Directed parent-child relation in `OrigCoord S`: `p = (i, j)` at level `i < h` is the parent
of `q = (i + 1, r)` when `childPrefix i j ≤ r < childPrefix i j + c_{i, j}`. -/
def isParentChild (p q : OrigCoord S) : Prop :=
  p.1.val < h ∧
    q.1.val = p.1.val + 1 ∧
    S.childPrefix p.1.val p.2.val ≤ q.2.val ∧
    q.2.val < S.childPrefix p.1.val p.2.val + S.c p.1.val p.2.val

theorem isParentChild_jf_le {p q : OrigCoord S} (hpc : isParentChild S p q) :
    S.jf p.1.val ≤ p.2.val := by
  by_contra hlt
  have hz := S.hjf_zero p.1.val p.2.val hpc.1 (by omega)
  have h1 := hpc.2.2.1
  have h2 := hpc.2.2.2
  omega

/-- Canonical completed graph on `HostVertex S` combining the original parent-child tree edges on
`OrigCoord S` with the auxiliary edges `Sum.inr a ~ auxHost S a`. -/
noncomputable def canonicalHostGraph : SimpleGraph (HostVertex S) where
  Adj x y :=
    (∃ p q : OrigCoord S,
      isParentChild S p q ∧
        ((x = Sum.inl p ∧ y = Sum.inl q) ∨ (x = Sum.inl q ∧ y = Sum.inl p))) ∨
    (∃ a : AuxCoord S,
      (x = Sum.inr a ∧ y = auxHost S a) ∨ (y = Sum.inr a ∧ x = auxHost S a))
  symm := ⟨fun _ _ hxy => by
    rcases hxy with ⟨p, q, hpc, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨a, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact Or.inl ⟨p, q, hpc, Or.inr ⟨hy, hx⟩⟩
    · exact Or.inl ⟨p, q, hpc, Or.inl ⟨hy, hx⟩⟩
    · exact Or.inr ⟨a, Or.inr ⟨hx, hy⟩⟩
    · exact Or.inr ⟨a, Or.inl ⟨hx, hy⟩⟩⟩
  loopless := ⟨fun x hx => by
    rcases hx with ⟨p, q, hpc, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ | ⟨a, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩
    · have hpq : p = q := Sum.inl.inj (hx1.symm.trans hx2)
      have := hpc.2.1
      rw [hpq] at this
      omega
    · have hpq : q = p := Sum.inl.inj (hx1.symm.trans hx2)
      have := hpc.2.1
      rw [hpq] at this
      omega
    · exact auxHost_ne_self S a (hx2.symm.trans hx1)
    · exact auxHost_ne_self S a (hx2.symm.trans hx1)⟩

/-- Tag type indexing every edge of `canonicalHostGraph S`: either a directed parent-child pair or
an auxiliary vertex. -/
abbrev EdgeTag : Type :=
  { pq : OrigCoord S × OrigCoord S // isParentChild S pq.1 pq.2 } ⊕ AuxCoord S

/-- Unordered edge in `Sym2 (HostVertex S)` corresponding to an `EdgeTag`. -/
noncomputable def edgeOfTag : EdgeTag S → Sym2 (HostVertex S)
  | Sum.inl pq => s(Sum.inl pq.1.1, Sum.inl pq.1.2)
  | Sum.inr a => s(Sum.inr a, auxHost S a)

theorem exists_edgeTag_of_mem_edgeSet {e : Sym2 (HostVertex S)}
    (he : e ∈ (canonicalHostGraph S).edgeSet) :
    ∃ t : EdgeTag S, edgeOfTag S t = e := by
  rcases e with ⟨x, y⟩
  have hadj : (canonicalHostGraph S).Adj x y := he
  rcases hadj with ⟨p, q, hpc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨Sum.inl ⟨(p, q), hpc⟩, rfl⟩
  · exact ⟨Sum.inl ⟨(p, q), hpc⟩, Sym2.eq_swap⟩
  · exact ⟨Sum.inr a, rfl⟩
  · exact ⟨Sum.inr a, Sym2.eq_swap⟩

/-- Provisional edge sum `q ∈ {1, ..., compressedSpan}` associated to an `EdgeTag`, related to
the actual label difference by `diff = compressedSpan + 1 - edgeProvSum`. -/
def edgeProvSum : EdgeTag S → ℕ
  | Sum.inl pq =>
    S.levelPos pq.1.1.1.val + S.levelPos (pq.1.1.1.val + 1) + pq.1.1.2.val + pq.1.2.2.val
  | Sum.inr a =>
    S.levelPos a.1.val + S.levelPos (a.1.val + 1) + auxRank S a +
      S.childPrefix a.1.val (auxRank S a) - 1

/-- Transition level `i < h` of an `EdgeTag`. -/
def edgeTransLevel : EdgeTag S → ℕ
  | Sum.inl pq => pq.1.1.1.val
  | Sum.inr a => a.1.val

/-- Parent block rank `j` (`jf(i) ≤ j < t_i`) at transition level `i` of an `EdgeTag`. -/
def edgeBlockRank : EdgeTag S → ℕ
  | Sum.inl pq => pq.1.1.2.val
  | Sum.inr a => auxRank S a

/-- Transition interval starting value `levelPos i + levelPos (i + 1) + jf(i)`. -/
def transStart (i : ℕ) : ℕ :=
  S.levelPos i + S.levelPos (i + 1) + S.jf i

theorem transStart_succ {i : ℕ} (hi : i + 1 < h) :
    transStart S (i + 1) =
      S.levelPos i + S.levelPos (i + 1) + S.t i + S.t (i + 1) - 1 := by
  unfold transStart
  have hpos2 : S.levelPos (i + 2) =
      S.levelPos i + S.t i + S.t (i + 1) - 1 - S.jf (i + 1) := S.levelPos_add_two i
  have hjf1 := S.hjf_lt (i + 1) hi
  have hti := S.ht_pos i (by omega)
  rw [show i + 1 + 1 = i + 2 from rfl, hpos2]
  omega

theorem transStart_mono : ∀ d i : ℕ, i + d < h → transStart S i ≤ transStart S (i + d)
  | 0, _, _ => le_rfl
  | d + 1, i, hlt => by
    have ih := transStart_mono d i (by omega)
    have hstep : transStart S (i + d) ≤ transStart S (i + d + 1) := by
      have hsucc := transStart_succ S (i := i + d) (by omega)
      have hjf := S.hjf_lt (i + d) (by omega)
      have ht1 := S.ht_pos (i + d + 1) (by omega)
      rw [hsucc]
      unfold transStart
      omega
    rw [show i + (d + 1) = i + d + 1 from by omega]
    exact le_trans ih hstep

theorem levelPos_adj_sum_pos {i : ℕ} (hi : i < h) :
    1 ≤ S.levelPos i + S.levelPos (i + 1) := by
  rcases Nat.mod_two_eq_zero_or_one i with hev | hod
  · have hod1 : (i + 1) % 2 = 1 := by omega
    have := levelPos_pos_of_odd S (i := i + 1) (by omega) hod1
    omega
  · have := levelPos_pos_of_odd S (i := i) (le_of_lt hi) hod
    omega

theorem childPrefix_mono {i j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    S.childPrefix i j₁ + S.c i j₁ ≤ S.childPrefix i j₂ + (if j₁ = j₂ then S.c i j₁ else 0) := by
  by_cases heq : j₁ = j₂
  · subst heq; simp
  · have hlt : j₁ + 1 ≤ j₂ := by omega
    simp only [heq, ↓reduceIte, add_zero]
    unfold HeightOrderedLevelSystem.childPrefix
    have h1 : ∑ k ∈ Finset.range (j₁ + 1), S.c i k =
        (∑ k ∈ Finset.range j₁, S.c i k) + S.c i j₁ := Finset.sum_range_succ _ j₁
    have h2 : ∑ k ∈ Finset.range (j₁ + 1), S.c i k ≤ ∑ k ∈ Finset.range j₂, S.c i k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) (fun _ _ _ => Nat.zero_le _)
    omega

theorem edgeProvSum_bounds_and_diff (t : EdgeTag S) :
    1 ≤ edgeProvSum S t ∧
      edgeProvSum S t ≤ S.compressedSpan ∧
      edgeLabelDiff (fun w => (hostLabel S w).val) (edgeOfTag S t) =
        S.compressedSpan + 1 - edgeProvSum S t := by
  rcases t with ⟨⟨p, q⟩, hpc⟩ | a
  · dsimp [edgeProvSum, edgeOfTag, edgeLabelDiff_mk] at hpc ⊢
    have hi : p.1.val < h := hpc.1
    have hq1 : q.1.val = p.1.val + 1 := hpc.2.1
    have hj : p.2.val < S.t p.1.val := p.2.isLt
    have hq2 : q.2.val < S.t (p.1.val + 1) := by
      have hqt : S.t q.1.val = S.t (p.1.val + 1) := congrArg S.t hq1
      have := q.2.isLt
      omega
    have hadj_sum := S.adjacent_levels_end_sum_le_compressedSpan hi
    have hpos1 := levelPos_adj_sum_pos S hi
    have hlp_q : S.levelPos q.1.val = S.levelPos (p.1.val + 1) := congrArg S.levelPos hq1
    refine ⟨by omega, by omega, ?_⟩
    change Nat.dist (hostLabelVal S (Sum.inl p)) (hostLabelVal S (Sum.inl q)) = _
    rcases Nat.mod_two_eq_zero_or_one p.1.val with hev | hod
    · -- p even, q odd
      have hsp : isEvenSide S (Sum.inl p) = true := by simp [isEvenSide, hev]
      have hsq : isEvenSide S (Sum.inl q) = false := by
        simp only [isEvenSide, hq1, beq_eq_false_iff_ne]; omega
      rw [hostLabelVal_of_evenSide S hsp, hostLabelVal_of_oddSide S hsq]
      dsimp only [hostRaw]
      unfold Nat.dist
      omega
    · -- p odd, q even
      have hsp : isEvenSide S (Sum.inl p) = false := by simp [isEvenSide, hod]
      have hsq : isEvenSide S (Sum.inl q) = true := by
        simp only [isEvenSide, hq1, beq_iff_eq]; omega
      rw [hostLabelVal_of_oddSide S hsp, hostLabelVal_of_evenSide S hsq]
      dsimp only [hostRaw]
      unfold Nat.dist
      omega
  · dsimp [edgeProvSum, edgeOfTag, edgeLabelDiff_mk]
    obtain ⟨ha1, hah, hk⟩ := auxCoord_level_bounds S a
    obtain ⟨hgt, hlt⟩ := auxRank_bounds S a
    obtain ⟨hp_lo, hp_hi⟩ := S.childPrefix_strict_bounds hah hgt hlt
    have hadj_sum := S.adjacent_levels_end_sum_le_compressedSpan hah
    have hgap := S.levelPos_gap_width ha1 hah
    have hti := S.ht_pos a.1.val (le_of_lt hah)
    have hti1 := S.ht_pos (a.1.val + 1) hah
    refine ⟨by omega, by omega, ?_⟩
    rw [hostLabel_auxHost]
    change Nat.dist (hostLabelVal S (Sum.inr a)) (auxTargetLabel S a).val = _
    rcases Nat.mod_two_eq_zero_or_one a.1.val with hev | hod
    · -- a.1 even: Sum.inr a is on Odd-Side, auxTargetLabel = auxTargetRaw
      have hsa : isEvenSide S (Sum.inr a) = false := by simp [isEvenSide, hev]
      have hly : (auxTargetLabel S a).val =
          S.levelPos a.1.val + S.t a.1.val + S.childPrefix a.1.val (auxRank S a) - 1 := by
        unfold auxTargetLabel auxTargetRaw; simp [hev]
      rw [hostLabelVal_of_oddSide S hsa, hly]
      dsimp only [hostRaw]
      unfold auxRank at *
      unfold Nat.dist
      omega
    · -- a.1 odd: Sum.inr a is on Even-Side, auxTargetLabel = M + 1 - auxTargetRaw
      have hsa : isEvenSide S (Sum.inr a) = true := by simp [isEvenSide, hod]
      have hne0 : ¬ a.1.val % 2 = 0 := by omega
      have hly : (auxTargetLabel S a).val =
          S.compressedSpan + 1 -
            (S.levelPos a.1.val + S.t a.1.val + S.childPrefix a.1.val (auxRank S a) - 1) := by
        unfold auxTargetLabel auxTargetRaw; simp [hne0]
      rw [hostLabelVal_of_evenSide S hsa, hly]
      dsimp only [hostRaw]
      unfold auxRank at *
      unfold Nat.dist
      omega

private theorem edgeTag_trans_window (t : EdgeTag S) :
    edgeTransLevel S t < h ∧
      transStart S (edgeTransLevel S t) ≤ edgeProvSum S t ∧
      edgeProvSum S t ≤
        S.levelPos (edgeTransLevel S t) + S.levelPos (edgeTransLevel S t + 1) +
          S.t (edgeTransLevel S t) + S.t (edgeTransLevel S t + 1) - 2 := by
  rcases t with ⟨⟨p, q⟩, hpc⟩ | a
  · dsimp [edgeTransLevel, edgeProvSum] at hpc ⊢
    have hjf_le := isParentChild_jf_le S hpc
    have hp := p.2.isLt
    have hqt : S.t q.1.val = S.t (p.1.val + 1) := congrArg S.t hpc.2.1
    have hq := q.2.isLt
    unfold transStart
    exact ⟨hpc.1, by omega, by omega⟩
  · dsimp [edgeTransLevel, edgeProvSum]
    obtain ⟨_, hah, _⟩ := auxCoord_level_bounds S a
    obtain ⟨hgt, hlt⟩ := auxRank_bounds S a
    obtain ⟨hp_lo, hp_hi⟩ := S.childPrefix_strict_bounds hah hgt hlt
    have hti1 := S.ht_pos (a.1.val + 1) hah
    unfold transStart
    exact ⟨hah, by omega, by omega⟩

private theorem edgeTag_block_window (t : EdgeTag S) :
    S.levelPos (edgeTransLevel S t) + S.levelPos (edgeTransLevel S t + 1) +
        edgeBlockRank S t + S.childPrefix (edgeTransLevel S t) (edgeBlockRank S t) - 1 ≤
      edgeProvSum S t ∧
    edgeProvSum S t ≤
      S.levelPos (edgeTransLevel S t) + S.levelPos (edgeTransLevel S t + 1) +
        edgeBlockRank S t + S.childPrefix (edgeTransLevel S t) (edgeBlockRank S t) +
        S.c (edgeTransLevel S t) (edgeBlockRank S t) - 1 := by
  rcases t with ⟨⟨p, q⟩, hpc⟩ | a
  · dsimp [edgeTransLevel, edgeBlockRank, edgeProvSum] at hpc ⊢
    have h1 := hpc.2.2.1
    have h2 := hpc.2.2.2
    omega
  · dsimp [edgeTransLevel, edgeBlockRank, edgeProvSum]
    omega

theorem edgeProvSum_injective : Function.Injective (edgeProvSum S) := by
  intro t₁ t₂ hEq
  obtain ⟨hw₁_lt, hw₁_lo, hw₁_hi⟩ := edgeTag_trans_window S t₁
  obtain ⟨hw₂_lt, hw₂_lo, hw₂_hi⟩ := edgeTag_trans_window S t₂
  have hi_eq : edgeTransLevel S t₁ = edgeTransLevel S t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := transStart_succ S (i := edgeTransLevel S t₁) (by omega)
      have ht_a := S.ht_pos (edgeTransLevel S t₁) (by omega)
      have ht_b := S.ht_pos (edgeTransLevel S t₁ + 1) (by omega)
      have hm := transStart_mono S (edgeTransLevel S t₂ - (edgeTransLevel S t₁ + 1))
        (edgeTransLevel S t₁ + 1) (by omega)
      have hidx : edgeTransLevel S t₁ + 1 +
          (edgeTransLevel S t₂ - (edgeTransLevel S t₁ + 1)) = edgeTransLevel S t₂ := by omega
      rw [hidx] at hm
      omega
    · have h1 := transStart_succ S (i := edgeTransLevel S t₂) (by omega)
      have ht_a := S.ht_pos (edgeTransLevel S t₂) (by omega)
      have ht_b := S.ht_pos (edgeTransLevel S t₂ + 1) (by omega)
      have hm := transStart_mono S (edgeTransLevel S t₁ - (edgeTransLevel S t₂ + 1))
        (edgeTransLevel S t₂ + 1) (by omega)
      have hidx : edgeTransLevel S t₂ + 1 +
          (edgeTransLevel S t₁ - (edgeTransLevel S t₂ + 1)) = edgeTransLevel S t₁ := by omega
      rw [hidx] at hm
      omega
  -- Same transition level i; now compare block rank j = edgeBlockRank
  obtain ⟨hbw₁_lo, hbw₁_hi⟩ := edgeTag_block_window S t₁
  obtain ⟨hbw₂_lo, hbw₂_hi⟩ := edgeTag_block_window S t₂
  rw [← hi_eq] at hbw₂_lo hbw₂_hi
  have hA := levelPos_adj_sum_pos S hw₁_lt
  have hj_eq : edgeBlockRank S t₁ = edgeBlockRank S t₂ := by
    by_contra hj_ne
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hm := childPrefix_mono S (i := edgeTransLevel S t₁) (j₁ := edgeBlockRank S t₁)
        (j₂ := edgeBlockRank S t₂) (by omega)
      have hne_if : ¬ edgeBlockRank S t₁ = edgeBlockRank S t₂ := by omega
      simp only [hne_if, ↓reduceIte, add_zero] at hm
      omega
    · have hm := childPrefix_mono S (i := edgeTransLevel S t₁) (j₁ := edgeBlockRank S t₂)
        (j₂ := edgeBlockRank S t₁) (by omega)
      have hne_if : ¬ edgeBlockRank S t₂ = edgeBlockRank S t₁ := by omega
      simp only [hne_if, ↓reduceIte, add_zero] at hm
      omega
  rcases t₁ with ⟨⟨p₁, q₁⟩, hpc₁⟩ | a₁ <;> rcases t₂ with ⟨⟨p₂, q₂⟩, hpc₂⟩ | a₂
  · dsimp [edgeTransLevel] at hi_eq hpc₁ hpc₂
    dsimp [edgeBlockRank] at hj_eq
    have hp1_eq : p₁.1 = p₂.1 := Fin.ext hi_eq
    rcases p₁ with ⟨ip₁, jp₁⟩
    rcases p₂ with ⟨ip₂, jp₂⟩
    dsimp at hp1_eq hj_eq hpc₁ hpc₂
    subst hp1_eq
    have hjp_eq : jp₁ = jp₂ := Fin.ext hj_eq
    subst hjp_eq
    dsimp [edgeProvSum] at hEq
    have hq1_val : q₁.1.val = q₂.1.val := by
      have h1 := hpc₁.2.1
      have h2 := hpc₂.2.1
      omega
    have hq1_eq : q₁.1 = q₂.1 := Fin.ext hq1_val
    rcases q₁ with ⟨iq₁, jq₁⟩
    rcases q₂ with ⟨iq₂, jq₂⟩
    dsimp at hq1_eq hEq
    subst hq1_eq
    have hjq_eq : jq₁ = jq₂ := Fin.ext (by omega)
    subst hjq_eq
    rfl
  · exfalso
    dsimp [edgeTransLevel] at hi_eq hpc₁
    dsimp [edgeBlockRank] at hj_eq
    dsimp [edgeProvSum] at hEq
    have hq_lo := hpc₁.2.2.1
    obtain ⟨_, hah2, _⟩ := auxCoord_level_bounds S a₂
    obtain ⟨hgt2, hlt2⟩ := auxRank_bounds S a₂
    obtain ⟨hp_lo2, _⟩ := S.childPrefix_strict_bounds hah2 hgt2 hlt2
    rw [← hi_eq, ← hj_eq] at hEq hp_lo2
    omega
  · exfalso
    dsimp [edgeTransLevel] at hi_eq hpc₂
    dsimp [edgeBlockRank] at hj_eq
    dsimp [edgeProvSum] at hEq
    have hq_lo := hpc₂.2.2.1
    obtain ⟨_, hah1, _⟩ := auxCoord_level_bounds S a₁
    obtain ⟨hgt1, hlt1⟩ := auxRank_bounds S a₁
    obtain ⟨hp_lo1, _⟩ := S.childPrefix_strict_bounds hah1 hgt1 hlt1
    rw [hi_eq, hj_eq] at hEq hp_lo1
    omega
  · dsimp [edgeTransLevel] at hi_eq
    dsimp [edgeBlockRank, auxRank] at hj_eq
    have ha1_eq : a₁.1 = a₂.1 := Fin.ext hi_eq
    rcases a₁ with ⟨ia₁, ka₁⟩
    rcases a₂ with ⟨ia₂, ka₂⟩
    dsimp at ha1_eq hj_eq
    subst ha1_eq
    have hka_eq : ka₁ = ka₂ := Fin.ext (by omega)
    subst hka_eq
    rfl

/-- **`hostLabel S` is a graceful labeling of `canonicalHostGraph S`**. -/
theorem canonicalHostGraph_isGracefulLabeling :
    IsGracefulLabeling (canonicalHostGraph S) S.compressedSpan (hostLabel S) := by
  refine ⟨hostLabel_bijective S, ?_⟩
  intro e₁ h₁ e₂ h₂ hDiffEq
  obtain ⟨t₁, rfl⟩ := exists_edgeTag_of_mem_edgeSet S h₁
  obtain ⟨t₂, rfl⟩ := exists_edgeTag_of_mem_edgeSet S h₂
  obtain ⟨hb₁_lo, hb₁_hi, hd₁⟩ := edgeProvSum_bounds_and_diff S t₁
  obtain ⟨hb₂_lo, hb₂_hi, hd₂⟩ := edgeProvSum_bounds_and_diff S t₂
  rw [hd₁, hd₂] at hDiffEq
  have hsum_eq : edgeProvSum S t₁ = edgeProvSum S t₂ := by omega
  rw [edgeProvSum_injective S hsum_eq]

/-- A **height-ordered BFS tree realization** identifies `T : SimpleGraph V` (`T.IsTree`) with the
parent-child graph of a `HeightOrderedLevelSystem h`. -/
structure HeightOrderedTreeRealization {V : Type*} (T : SimpleGraph V)
    {h : ℕ} (S : HeightOrderedLevelSystem h) where
  hTree : T.IsTree
  coord : V ≃ OrigCoord S
  hadj_imp : ∀ ⦃u v : V⦄, T.Adj u v →
    isParentChild S (coord u) (coord v) ∨ isParentChild S (coord v) (coord u)

theorem canonicalHostGraph_connected_of_realization {V : Type*} {T : SimpleGraph V}
    (R : HeightOrderedTreeRealization T S) :
    (canonicalHostGraph S).Connected := by
  have hOrigReach : ∀ p q : OrigCoord S,
      (canonicalHostGraph S).Reachable (Sum.inl p) (Sum.inl q) := by
    intro p q
    have hw := R.hTree.connected (R.coord.symm p) (R.coord.symm q)
    rcases hw with ⟨w⟩
    have liftWalk : ∀ {u v : V}, T.Walk u v →
        (canonicalHostGraph S).Reachable (Sum.inl (R.coord u)) (Sum.inl (R.coord v)) := by
      intro u v wuv
      induction wuv with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hadjH : (canonicalHostGraph S).Adj (Sum.inl (R.coord a)) (Sum.inl (R.coord b)) := by
          rcases R.hadj_imp hab with h1 | h2
          · exact Or.inl ⟨R.coord a, R.coord b, h1, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨R.coord b, R.coord a, h2, Or.inr ⟨rfl, rfl⟩⟩
        exact hadjH.reachable.trans ih
    have hr := liftWalk w
    simpa [Equiv.apply_symm_apply] using hr
  have p₀ : OrigCoord S := ⟨⟨0, Nat.zero_lt_succ h⟩, ⟨0, by rw [S.ht_zero]; exact Nat.zero_lt_one⟩⟩
  have hAuxToOrig : ∀ rem : ℕ, ∀ a : AuxCoord S, h - a.1.val ≤ rem →
      ∃ p : OrigCoord S, (canonicalHostGraph S).Reachable (Sum.inr a) (Sum.inl p) := by
    intro rem
    induction rem with
    | zero =>
      intro a hrem
      have := a.1.isLt
      omega
    | succ rem ih =>
      intro a hrem
      have hadj : (canonicalHostGraph S).Adj (Sum.inr a) (auxHost S a) :=
        Or.inr ⟨a, Or.inl ⟨rfl, rfl⟩⟩
      cases hhost : auxHost S a with
      | inl p =>
        rw [hhost] at hadj
        exact ⟨p, hadj.reachable⟩
      | inr a' =>
        rw [hhost] at hadj
        have hlt := auxHost_strict_level S a a' hhost
        have hlt_h := a'.1.isLt
        obtain ⟨p, hp⟩ := ih a' (by omega)
        exact ⟨p, hadj.reachable.trans hp⟩
  have toBase : ∀ x : HostVertex S, (canonicalHostGraph S).Reachable x (Sum.inl p₀) := by
    intro x
    rcases x with p | a
    · exact hOrigReach p p₀
    · obtain ⟨p, hp⟩ := hAuxToOrig h a (by omega)
      exact hp.trans (hOrigReach p p₀)
  have : Nonempty (HostVertex S) := ⟨Sum.inl p₀⟩
  exact SimpleGraph.Connected.mk fun x y => (toBase x).trans (toBase y).symm

/-- **Main Completion Theorem for Height-Ordered BFS Realizations**:
Every tree `T` admitting a height-ordered BFS level realization `R` over `S` embeds as a subtree
of a graceful tree (`HasGracefulSupertreeOfSize T S.compressedSpan`) of exact edge count
`S.compressedSpan = 2m + 1 - h - t_h - ∑_{i = 1}^{h - 1} jf(i)`. -/
theorem hasGracefulSupertreeOfSize_of_realization {V : Type*} {T : SimpleGraph V}
    (R : HeightOrderedTreeRealization T S) :
    HasGracefulSupertreeOfSize T S.compressedSpan := by
  classical
  let H := canonicalHostGraph S
  have hgrace : IsGracefulLabeling H S.compressedSpan (hostLabel S) :=
    canonicalHostGraph_isGracefulLabeling S
  have hconn : H.Connected := canonicalHostGraph_connected_of_realization S R
  have hrr := isRangeRelaxedGraceful_of_isGracefulLabeling hgrace
  have hcard_le : H.edgeFinset.card ≤ S.compressedSpan :=
    edgeCard_le_of_isRangeRelaxedGraceful hrr
  have hcard_ge : Nat.card (HostVertex S) ≤ Nat.card H.edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  have hcardV : Nat.card (HostVertex S) = S.compressedSpan + 1 := by
    rw [Nat.card_eq_fintype_card, card_hostVertex]
  have hcardE : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have htree : H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, by omega⟩
  refine ⟨HostVertex S, inferInstance, inferInstance, H, inferInstance,
    htree, card_hostVertex S,
    ⟨fun v => Sum.inl (R.coord v),
      fun u v huv => R.coord.injective (Sum.inl.inj huv),
      fun {u v} huv => by
        rcases R.hadj_imp huv with h1 | h2
        · exact Or.inl ⟨R.coord u, R.coord v, h1, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨R.coord v, R.coord u, h2, Or.inr ⟨rfl, rfl⟩⟩⟩,
    hostLabel S, hgrace⟩

end HostAttachmentsAndCanonicalSupertree

end TruthMines.Results.GracefulSupertreeLeafCompression
