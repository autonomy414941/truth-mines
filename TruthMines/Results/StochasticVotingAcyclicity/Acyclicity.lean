module

public import TruthMines.Results.StochasticVotingAcyclicity.Barriers

/-!
# Unconditional Acyclicity of Strictly Beneficial Transitions under Simple Majority

Combines the three barriers in `Barriers.lean` with a 12-line oriented-path acyclicity lemma to
prove Conjecture `conj:strict-majority-acyclic` of Pavel Chebotarev and Anastasia Ivanova
(`arXiv:2612.00058`) unconditionally for **every** population size `popSize : ℕ`:
the directed graph of strictly beneficial one-agent structural transitions in an `I|G1|G2` society
with two open groups under simple majority has no nonempty directed cycle.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.StochasticVotingAcyclicity

/-! ## Oriented-path acyclicity -/

/-- Any directed graph whose edges move along adjacent integers `coord` in at most one direction
per adjacent pair (`¬ (fwd idx ∧ bwd idx)`) is acyclic. -/
theorem orientedPath_acyclic {α : Type*} {rel : α → α → Prop} {coord : α → ℕ}
    {fwd bwd : ℕ → Prop}
    (hMove : ∀ src dst, rel src dst →
      (coord dst = coord src + 1 ∧ fwd (coord src)) ∨
      (coord src = coord dst + 1 ∧ bwd (coord dst)))
    (hDisj : ∀ idx, ¬ (fwd idx ∧ bwd idx))
    (st : α) : ¬ Relation.TransGen rel st st := by
  have hClosedLe :
      ∀ cut, ¬ fwd cut →
        ∀ src dst, Relation.ReflTransGen rel src dst → coord src ≤ cut → coord dst ≤ cut := by
    intro cut hNotFwd src dst hPath
    induction hPath with
    | refl => intro hLe; exact hLe
    | @tail node succNode _ hEdge ih =>
      intro hSrcLe
      have hNodeLe := ih hSrcLe
      rcases hMove node succNode hEdge with ⟨hUp, hF⟩ | ⟨hDown, _⟩
      · by_cases hEq : coord node = cut
        · rw [hEq] at hF
          exact absurd hF hNotFwd
        · omega
      · omega
  have hClosedGt :
      ∀ cut, ¬ bwd cut →
        ∀ src dst, Relation.ReflTransGen rel src dst → cut < coord src → cut < coord dst := by
    intro cut hNotBwd src dst hPath
    induction hPath with
    | refl => intro hGt; exact hGt
    | @tail node succNode _ hEdge ih =>
      intro hSrcGt
      have hNodeGt := ih hSrcGt
      rcases hMove node succNode hEdge with ⟨hUp, _⟩ | ⟨hDown, hB⟩
      · omega
      · by_cases hEq : coord succNode = cut
        · rw [hEq] at hB
          exact absurd hB hNotBwd
        · omega
  intro hCycle
  cases hCycle with
  | single hEdge =>
    rcases hMove st st hEdge with ⟨hUp, _⟩ | ⟨hDown, _⟩ <;> omega
  | @tail pivot _ hPath hEdge =>
    rcases hMove pivot st hEdge with ⟨hUp, hF⟩ | ⟨hDown, hB⟩
    · have hNotBwd : ¬ bwd (coord pivot) := fun hContra => hDisj (coord pivot) ⟨hF, hContra⟩
      have hReach := hClosedGt (coord pivot) hNotBwd st pivot hPath.to_reflTransGen (by omega)
      omega
    · have hNotFwd : ¬ fwd (coord st) := fun hContra => hDisj (coord st) ⟨hContra, hB⟩
      have hReach := hClosedLe (coord st) hNotFwd st pivot hPath.to_reflTransGen le_rfl
      omega

/-! ## Complete five-branch classification of `StrictTransition` -/

/-- Every strictly beneficial one-agent transition falls into one of five ordered-pair patterns on
`(smallSize, largeSize)` (the sixth pattern, transferring from the strictly larger group to the
smaller group, is eliminated by `no_polar_reversal_transfer`). -/
theorem strictTransition_classified {popSize : ℕ} {src dst : SocietyState popSize}
    (hEdge : StrictTransition popSize src dst) :
    (dst.smallSize = src.smallSize + 1 ∧ dst.largeSize = src.largeSize ∧
      inLowerZone popSize dst.smallSize ∧
      4 * ((src.smallSize + 1 : ℕ) : ℚ) * (indEcgRat popSize src.smallSize src.largeSize) ^ 2 <
        (groupNumerRat popSize (src.smallSize + 1) src.largeSize) ^ 2) ∨
    (dst.smallSize = src.smallSize ∧ dst.largeSize = src.largeSize + 1 ∧
      4 * ((src.largeSize + 1 : ℕ) : ℚ) * (indEcgRat popSize src.smallSize src.largeSize) ^ 2 <
        (groupNumerRat popSize (src.largeSize + 1) src.smallSize) ^ 2) ∨
    (dst.smallSize = src.smallSize ∧ src.largeSize = dst.largeSize + 1 ∧
      ¬ inLowerZone popSize src.smallSize ∧
      (groupNumerRat popSize (dst.largeSize + 1) src.smallSize) ^ 2 <
        4 * ((dst.largeSize + 1 : ℕ) : ℚ) * (indEcgRat popSize src.smallSize dst.largeSize) ^ 2) ∨
    (src.smallSize = dst.smallSize + 1 ∧ dst.largeSize = src.largeSize ∧
      (groupNumerRat popSize (dst.smallSize + 1) src.largeSize) ^ 2 <
        4 * ((dst.smallSize + 1 : ℕ) : ℚ) * (indEcgRat popSize dst.smallSize src.largeSize) ^ 2) ∨
    (src.smallSize = dst.smallSize + 1 ∧ dst.largeSize = src.largeSize + 1) := by
  cases hEdge with
  | joinLeft hInd hLeft hRight hGain =>
    have hRat := (indEcg_lt_leftGroupEcg_iff src dst (by omega)).mp hGain
    rw [hLeft, hRight] at hRat
    by_cases hOrder : src.leftSize < src.rightSize
    · have hS : src.smallSize = src.leftSize := min_eq_left (by omega)
      have hL : src.largeSize = src.rightSize := max_eq_right (by omega)
      have hSD : dst.smallSize = src.leftSize + 1 := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_left (by omega)
      have hLD : dst.largeSize = src.rightSize := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_right (by omega)
      have hZone : inLowerZone popSize dst.smallSize := by
        by_contra hUpper
        rw [hSD] at hUpper
        have hBar := upperZone_entry_barrier (popSize := popSize)
          (grp := src.leftSize + 1) (large := src.rightSize) (by omega) (by omega) (by omega) hUpper
        simp only [Nat.add_sub_cancel] at hBar
        linarith
      left
      refine ⟨by omega, by omega, hZone, ?_⟩
      simpa [hS, hL] using hRat
    · have hS : src.smallSize = src.rightSize := min_eq_right (by omega)
      have hL : src.largeSize = src.leftSize := max_eq_left (by omega)
      have hSD : dst.smallSize = src.rightSize := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_right (by omega)
      have hLD : dst.largeSize = src.leftSize + 1 := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_left (by omega)
      right; left
      refine ⟨by omega, by omega, ?_⟩
      rw [indEcgRat_comm popSize src.leftSize src.rightSize] at hRat
      simpa [hS, hL] using hRat
  | joinRight hInd hLeft hRight hGain =>
    have hRat := (indEcg_lt_rightGroupEcg_iff src dst (by omega)).mp hGain
    rw [hLeft, hRight] at hRat
    by_cases hOrder : src.rightSize < src.leftSize
    · have hS : src.smallSize = src.rightSize := min_eq_right (by omega)
      have hL : src.largeSize = src.leftSize := max_eq_left (by omega)
      have hSD : dst.smallSize = src.rightSize + 1 := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_right (by omega)
      have hLD : dst.largeSize = src.leftSize := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_left (by omega)
      rw [indEcgRat_comm popSize src.leftSize src.rightSize] at hRat
      have hZone : inLowerZone popSize dst.smallSize := by
        by_contra hUpper
        rw [hSD] at hUpper
        have hBar := upperZone_entry_barrier (popSize := popSize)
          (grp := src.rightSize + 1) (large := src.leftSize) (by omega) (by omega) (by omega) hUpper
        simp only [Nat.add_sub_cancel] at hBar
        linarith
      left
      refine ⟨by omega, by omega, hZone, ?_⟩
      simpa [hS, hL] using hRat
    · have hS : src.smallSize = src.leftSize := min_eq_left (by omega)
      have hL : src.largeSize = src.rightSize := max_eq_right (by omega)
      have hSD : dst.smallSize = src.leftSize := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_left (by omega)
      have hLD : dst.largeSize = src.rightSize + 1 := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_right (by omega)
      right; left
      refine ⟨by omega, by omega, ?_⟩
      simpa [hS, hL] using hRat
  | leaveLeft hPos hLeft hRight hGain =>
    have hRat := (leftGroupEcg_lt_indEcg_iff src dst hPos).mp hGain
    rw [hLeft, hRight] at hRat
    by_cases hOrder : src.rightSize < src.leftSize
    · have hS : src.smallSize = src.rightSize := min_eq_right (by omega)
      have hL : src.largeSize = src.leftSize := max_eq_left (by omega)
      have hSD : dst.smallSize = src.rightSize := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_right (by omega)
      have hLD : dst.largeSize = src.leftSize - 1 := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_left (by omega)
      rw [indEcgRat_comm popSize (src.leftSize - 1) src.rightSize] at hRat
      have hNotLow : ¬ inLowerZone popSize src.smallSize := by
        intro hLow
        rw [hS] at hLow
        have hBar := lowerZone_largeExit_barrier (popSize := popSize)
          (small := src.rightSize) (large := src.leftSize) hOrder
          (by have := src.sum_le; omega) hLow
        linarith
      right; right; left
      refine ⟨by omega, by omega, hNotLow, ?_⟩
      have hEqL : dst.largeSize + 1 = src.leftSize := by omega
      rw [hEqL, hS, hLD]
      exact hRat
    · have hS : src.smallSize = src.leftSize := min_eq_left (by omega)
      have hL : src.largeSize = src.rightSize := max_eq_right (by omega)
      have hSD : dst.smallSize = src.leftSize - 1 := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_left (by omega)
      have hLD : dst.largeSize = src.rightSize := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_right (by omega)
      right; right; right; left
      refine ⟨by omega, by omega, ?_⟩
      have hEqS : dst.smallSize + 1 = src.leftSize := by omega
      rw [hEqS, hL, hSD]
      exact hRat
  | leaveRight hPos hLeft hRight hGain =>
    have hRat := (rightGroupEcg_lt_indEcg_iff src dst hPos).mp hGain
    rw [hLeft, hRight] at hRat
    by_cases hOrder : src.leftSize < src.rightSize
    · have hS : src.smallSize = src.leftSize := min_eq_left (by omega)
      have hL : src.largeSize = src.rightSize := max_eq_right (by omega)
      have hSD : dst.smallSize = src.leftSize := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_left (by omega)
      have hLD : dst.largeSize = src.rightSize - 1 := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_right (by omega)
      have hNotLow : ¬ inLowerZone popSize src.smallSize := by
        intro hLow
        rw [hS] at hLow
        have hBar := lowerZone_largeExit_barrier (popSize := popSize)
          (small := src.leftSize) (large := src.rightSize) hOrder
          (by have := src.sum_le; omega) hLow
        linarith
      right; right; left
      refine ⟨by omega, by omega, hNotLow, ?_⟩
      have hEqL : dst.largeSize + 1 = src.rightSize := by omega
      rw [hEqL, hS, hLD]
      exact hRat
    · have hS : src.smallSize = src.rightSize := min_eq_right (by omega)
      have hL : src.largeSize = src.leftSize := max_eq_left (by omega)
      have hSD : dst.smallSize = src.rightSize - 1 := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_right (by omega)
      have hLD : dst.largeSize = src.leftSize := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_left (by omega)
      rw [indEcgRat_comm popSize src.leftSize (src.rightSize - 1)] at hRat
      right; right; right; left
      refine ⟨by omega, by omega, ?_⟩
      have hEqS : dst.smallSize + 1 = src.rightSize := by omega
      rw [hEqS, hL, hSD]
      exact hRat
  | transferLeftToRight hPos hLeft hRight hGain =>
    have hRat := (leftGroupEcg_lt_rightGroupEcg_iff src dst hPos (by omega)).mp hGain
    rw [hLeft, hRight] at hRat
    by_cases hOrder : src.rightSize < src.leftSize
    · exfalso
      have hBar := no_polar_reversal_transfer (popSize := popSize)
        (small := src.rightSize) (large := src.leftSize) hOrder
        (by have := src.sum_le; omega)
      linarith
    · have hS : src.smallSize = src.leftSize := min_eq_left (by omega)
      have hL : src.largeSize = src.rightSize := max_eq_right (by omega)
      have hSD : dst.smallSize = src.leftSize - 1 := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_left (by omega)
      have hLD : dst.largeSize = src.rightSize + 1 := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_right (by omega)
      right; right; right; right
      exact ⟨by omega, by omega⟩
  | transferRightToLeft hPos hLeft hRight hGain =>
    have hRat := (rightGroupEcg_lt_leftGroupEcg_iff src dst hPos (by omega)).mp hGain
    rw [hLeft, hRight] at hRat
    by_cases hOrder : src.leftSize < src.rightSize
    · exfalso
      have hBar := no_polar_reversal_transfer (popSize := popSize)
        (small := src.leftSize) (large := src.rightSize) hOrder
        (by have := src.sum_le; omega)
      linarith
    · have hS : src.smallSize = src.rightSize := min_eq_right (by omega)
      have hL : src.largeSize = src.leftSize := max_eq_left (by omega)
      have hSD : dst.smallSize = src.rightSize - 1 := by
        unfold SocietyState.smallSize; rw [hLeft, hRight]; exact min_eq_right (by omega)
      have hLD : dst.largeSize = src.leftSize + 1 := by
        unfold SocietyState.largeSize; rw [hLeft, hRight]; exact max_eq_left (by omega)
      right; right; right; right
      exact ⟨by omega, by omega⟩

/-! ## Zone invariance and monotonicity -/

theorem inLowerZone_preserved_of_strictTransition {popSize : ℕ}
    {src dst : SocietyState popSize}
    (hEdge : StrictTransition popSize src dst)
    (hLow : inLowerZone popSize src.smallSize) :
    inLowerZone popSize dst.smallSize := by
  have hHalf : 2 * src.smallSize ≤ popSize := by
    have hLe := src.smallSize_le_largeSize
    have hSum := src.smallSize_add_largeSize_le
    omega
  rcases strictTransition_classified hEdge with
    ⟨_, _, hZone, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _, _⟩ | ⟨hDec, _, _⟩ | ⟨hDec, _⟩
  · exact hZone
  · rwa [hEq]
  · rwa [hEq]
  · exact inLowerZone_downward (by omega) hHalf hLow
  · exact inLowerZone_downward (by omega) hHalf hLow

theorem inLowerZone_preserved_reflTrans {popSize : ℕ}
    {src dst : SocietyState popSize}
    (hPath : Relation.ReflTransGen (StrictTransition popSize) src dst)
    (hLow : inLowerZone popSize src.smallSize) :
    inLowerZone popSize dst.smallSize := by
  induction hPath with
  | refl => exact hLow
  | tail _ hEdge ih => exact inLowerZone_preserved_of_strictTransition hEdge ih

theorem largeSize_le_of_strictTransition_inLowerZone {popSize : ℕ}
    {src dst : SocietyState popSize}
    (hEdge : StrictTransition popSize src dst)
    (hLow : inLowerZone popSize src.smallSize) :
    src.largeSize ≤ dst.largeSize := by
  rcases strictTransition_classified hEdge with
    ⟨_, hEq, _, _⟩ | ⟨_, hInc, _⟩ | ⟨_, _, hNotLow, _⟩ | ⟨_, hEq, _⟩ | ⟨_, hInc⟩
  · omega
  · omega
  · exact absurd hLow hNotLow
  · omega
  · omega

theorem largeSize_le_reflTrans_inLowerZone {popSize : ℕ}
    {src dst : SocietyState popSize}
    (hPath : Relation.ReflTransGen (StrictTransition popSize) src dst)
    (hLow : inLowerZone popSize src.smallSize) :
    src.largeSize ≤ dst.largeSize := by
  induction hPath with
  | refl => exact le_rfl
  | @tail pivot target hPrefix hEdge ih =>
    have hPivotLow := inLowerZone_preserved_reflTrans hPrefix hLow
    exact le_trans ih (largeSize_le_of_strictTransition_inLowerZone hEdge hPivotLow)

theorem smallSize_ge_of_strictTransition_inUpperZone {popSize : ℕ}
    {src dst : SocietyState popSize}
    (hEdge : StrictTransition popSize src dst)
    (hHigh : ¬ inLowerZone popSize dst.smallSize) :
    dst.smallSize ≤ src.smallSize := by
  rcases strictTransition_classified hEdge with
    ⟨_, _, hLow, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _, _⟩ | ⟨hDec, _, _⟩ | ⟨hDec, _⟩
  · exact absurd hLow hHigh
  · omega
  · omega
  · omega
  · omega

theorem smallSize_ge_reflTrans_inUpperZone {popSize : ℕ}
    {src dst : SocietyState popSize}
    (hPath : Relation.ReflTransGen (StrictTransition popSize) src dst)
    (hHigh : ¬ inLowerZone popSize dst.smallSize) :
    dst.smallSize ≤ src.smallSize := by
  induction hPath with
  | refl => exact le_rfl
  | @tail pivot target hPrefix hEdge ih =>
    have hPivotHigh : ¬ inLowerZone popSize pivot.smallSize := fun hLow =>
      hHigh (inLowerZone_preserved_of_strictTransition hEdge hLow)
    exact le_trans (smallSize_ge_of_strictTransition_inUpperZone hEdge hHigh) (ih hPivotHigh)

/-! ## Unconditional acyclicity theorem -/

/-- **Main Acyclicity Theorem (`conj:strict-majority-acyclic`)**:
for every population size `popSize : ℕ`, the directed graph of strictly beneficial one-agent
structural transitions in an `I|G1|G2` society with two open groups under simple majority has no
nonempty directed cycle. -/
theorem strictTransition_acyclic (popSize : ℕ) (st : SocietyState popSize) :
    ¬ Relation.TransGen (StrictTransition popSize) st st := by
  intro hCycle
  by_cases hZone : inLowerZone popSize st.smallSize
  · let relLow : SocietyState popSize → SocietyState popSize → Prop := fun src dst =>
      StrictTransition popSize src dst ∧
      inLowerZone popSize src.smallSize ∧
      src.largeSize = st.largeSize ∧
      dst.largeSize = st.largeSize
    have hLift :
        ∀ src dst,
          Relation.ReflTransGen (StrictTransition popSize) st src →
          Relation.TransGen (StrictTransition popSize) src dst →
          Relation.ReflTransGen (StrictTransition popSize) dst st →
          Relation.TransGen relLow src dst := by
      intro src dst hFromSt hSub hToSt
      induction hSub with
      | @single dst hEdge =>
        have hSrcLow := inLowerZone_preserved_reflTrans hFromSt hZone
        have hDstLow := inLowerZone_preserved_of_strictTransition hEdge hSrcLow
        have hSrcGe := largeSize_le_reflTrans_inLowerZone hFromSt hZone
        have hDstGe := largeSize_le_of_strictTransition_inLowerZone hEdge hSrcLow
        have hDstLe := largeSize_le_reflTrans_inLowerZone hToSt hDstLow
        exact Relation.TransGen.single ⟨hEdge, hSrcLow, by omega, by omega⟩
      | @tail pivot target hPrefix hEdge ih =>
        have hPivotToSt : Relation.ReflTransGen (StrictTransition popSize) pivot st :=
          Relation.ReflTransGen.head hEdge hToSt
        have hPrefixLow := ih hPivotToSt
        have hStToPivot : Relation.ReflTransGen (StrictTransition popSize) st pivot :=
          hFromSt.trans hPrefix.to_reflTransGen
        have hPivotLow := inLowerZone_preserved_reflTrans hStToPivot hZone
        have hTargetLow := inLowerZone_preserved_of_strictTransition hEdge hPivotLow
        have hPivotGe := largeSize_le_reflTrans_inLowerZone hStToPivot hZone
        have hTargetGe := largeSize_le_of_strictTransition_inLowerZone hEdge hPivotLow
        have hTargetLe := largeSize_le_reflTrans_inLowerZone hToSt hTargetLow
        exact Relation.TransGen.tail hPrefixLow ⟨hEdge, hPivotLow, by omega, by omega⟩
    have hLowCycle : Relation.TransGen relLow st st :=
      hLift st st Relation.ReflTransGen.refl hCycle Relation.ReflTransGen.refl
    refine orientedPath_acyclic
      (coord := SocietyState.smallSize)
      (fwd := fun small =>
        4 * ((small + 1 : ℕ) : ℚ) * (indEcgRat popSize small st.largeSize) ^ 2 <
          (groupNumerRat popSize (small + 1) st.largeSize) ^ 2)
      (bwd := fun small =>
        (groupNumerRat popSize (small + 1) st.largeSize) ^ 2 <
          4 * ((small + 1 : ℕ) : ℚ) * (indEcgRat popSize small st.largeSize) ^ 2)
      ?_ (fun _ hBoth => by linarith) st hLowCycle
    intro src dst ⟨hEdge, _, hSrcL, hDstL⟩
    rcases strictTransition_classified hEdge with
      ⟨hSInc, _, _, hGain⟩ | ⟨_, hLInc, _⟩ | ⟨_, hLDec, _, _⟩ | ⟨hSDec, _, hGain⟩ | ⟨_, hLInc⟩
    · left
      refine ⟨hSInc, ?_⟩
      rwa [← hSrcL]
    · omega
    · omega
    · right
      refine ⟨hSDec, ?_⟩
      rwa [← hSrcL]
    · omega
  · let relHigh : SocietyState popSize → SocietyState popSize → Prop := fun src dst =>
      StrictTransition popSize src dst ∧
      ¬ inLowerZone popSize dst.smallSize ∧
      src.smallSize = st.smallSize ∧
      dst.smallSize = st.smallSize
    have hLift :
        ∀ src dst,
          Relation.ReflTransGen (StrictTransition popSize) st src →
          Relation.TransGen (StrictTransition popSize) src dst →
          Relation.ReflTransGen (StrictTransition popSize) dst st →
          Relation.TransGen relHigh src dst := by
      intro src dst hFromSt hSub hToSt
      induction hSub with
      | @single dst hEdge =>
        have hDstHigh : ¬ inLowerZone popSize dst.smallSize := fun hLow =>
          hZone (inLowerZone_preserved_reflTrans hToSt hLow)
        have hSrcHigh : ¬ inLowerZone popSize src.smallSize := fun hLow =>
          hDstHigh (inLowerZone_preserved_of_strictTransition hEdge hLow)
        have hSrcLe := smallSize_ge_reflTrans_inUpperZone hFromSt hSrcHigh
        have hDstLe := smallSize_ge_of_strictTransition_inUpperZone hEdge hDstHigh
        have hDstGe := smallSize_ge_reflTrans_inUpperZone hToSt hZone
        exact Relation.TransGen.single ⟨hEdge, hDstHigh, by omega, by omega⟩
      | @tail pivot target hPrefix hEdge ih =>
        have hPivotToSt : Relation.ReflTransGen (StrictTransition popSize) pivot st :=
          Relation.ReflTransGen.head hEdge hToSt
        have hPrefixHigh := ih hPivotToSt
        have hStToPivot : Relation.ReflTransGen (StrictTransition popSize) st pivot :=
          hFromSt.trans hPrefix.to_reflTransGen
        have hTargetHigh : ¬ inLowerZone popSize target.smallSize := fun hLow =>
          hZone (inLowerZone_preserved_reflTrans hToSt hLow)
        have hPivotHigh : ¬ inLowerZone popSize pivot.smallSize := fun hLow =>
          hTargetHigh (inLowerZone_preserved_of_strictTransition hEdge hLow)
        have hPivotLe := smallSize_ge_reflTrans_inUpperZone hStToPivot hPivotHigh
        have hTargetLe := smallSize_ge_of_strictTransition_inUpperZone hEdge hTargetHigh
        have hTargetGe := smallSize_ge_reflTrans_inUpperZone hToSt hZone
        exact Relation.TransGen.tail hPrefixHigh ⟨hEdge, hTargetHigh, by omega, by omega⟩
    have hHighCycle : Relation.TransGen relHigh st st :=
      hLift st st Relation.ReflTransGen.refl hCycle Relation.ReflTransGen.refl
    refine orientedPath_acyclic
      (coord := SocietyState.largeSize)
      (fwd := fun large =>
        4 * ((large + 1 : ℕ) : ℚ) * (indEcgRat popSize st.smallSize large) ^ 2 <
          (groupNumerRat popSize (large + 1) st.smallSize) ^ 2)
      (bwd := fun large =>
        (groupNumerRat popSize (large + 1) st.smallSize) ^ 2 <
          4 * ((large + 1 : ℕ) : ℚ) * (indEcgRat popSize st.smallSize large) ^ 2)
      ?_ (fun _ hBoth => by linarith) st hHighCycle
    intro src dst ⟨hEdge, _, hSrcS, hDstS⟩
    rcases strictTransition_classified hEdge with
      ⟨hSInc, _, _, _⟩ | ⟨_, hLInc, hGain⟩ | ⟨_, hLDec, _, hGain⟩ | ⟨hSDec, _, _⟩ | ⟨hSDec, _⟩
    · omega
    · left
      refine ⟨hLInc, ?_⟩
      rwa [← hSrcS]
    · right
      refine ⟨hLDec, ?_⟩
      rwa [← hSrcS]
    · omega
    · omega

/-- Equivalent formulation: no population size admits a directed cycle of strictly beneficial
structural transitions. -/
theorem not_hasDirectedCycle_aux (popSize : ℕ) : ¬ HasDirectedCycle popSize := by
  rintro ⟨st, hCycle⟩
  exact strictTransition_acyclic popSize st hCycle

end TruthMines.Results.StochasticVotingAcyclicity
