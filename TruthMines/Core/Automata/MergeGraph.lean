module

public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Automata.Basic

/-!
# Length-Bounded Merge Graphs and Degree Transport for Automata

Shared merge-graph foundations for synchronizing deterministic finite automata:
- Pigeonhole calm-step selection for bounded nondecreasing sequences (`exists_calm_step`).
- Length-`t` merge relation `Automaton.AreMergedWithin`, merge neighborhoods
  `Automaton.mergeNeighbors`, degrees `Automaton.mergeDeg`, extremal degrees
  `Automaton.minMergeDeg` and `Automaton.maxMergeDeg`.
- Merge-graph independent sets `Automaton.IsMergeIndependent`, image shifting along short words,
  and the resulting lower bound on short-word image cardinality.
- Hong's degree transport inequality `Automaton.maxMergeDeg_le_shortCorank_add_minMergeDeg`.
-/

@[expose] public section

namespace TruthMines.Core.Automata

/-! ### Bounded monotone calm-step pigeonhole lemma -/

private lemma monotone_of_step {seq : ℕ → ℕ} (hStep : ∀ k : ℕ, seq k ≤ seq (k + 1)) :
    ∀ {low high : ℕ}, low ≤ high → seq low ≤ seq high := by
  intro low high hLe
  induction high with
  | zero =>
      have hZ : low = 0 := Nat.eq_zero_of_le_zero hLe
      subst hZ
      exact le_rfl
  | succ prev ih =>
      rcases eq_or_lt_of_le hLe with rfl | hLt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hLt)).trans (hStep prev)

/-- Pigeonhole calm-step lemma: any nondecreasing sequence `seq : ℕ → ℕ` bounded above by `cap`
admits a step among `steps ≥ 1` consecutive strides of size `stride` starting at `start` where
`seq` increases by at most `cap / steps`. -/
lemma exists_calm_step {seq : ℕ → ℕ} {cap steps : ℕ}
    (hMono : ∀ k : ℕ, seq k ≤ seq (k + 1))
    (hBound : ∀ k : ℕ, seq k ≤ cap)
    (hStepsPos : 1 ≤ steps) (start stride : ℕ) :
    ∃ idx < steps,
      seq (start + (idx + 1) * stride) - seq (start + idx * stride) ≤ cap / steps := by
  by_contra hNoCalm
  have hEachLarge : ∀ idx < steps,
      cap / steps + 1 ≤ seq (start + (idx + 1) * stride) - seq (start + idx * stride) := by
    intro idx hIdx
    have hNotLe :
        ¬ (seq (start + (idx + 1) * stride) - seq (start + idx * stride) ≤ cap / steps) :=
      fun hLe => hNoCalm ⟨idx, hIdx, hLe⟩
    omega
  have hTelescope : ∀ count ≤ steps,
      count * (cap / steps + 1) + seq start ≤ seq (start + count * stride) := by
    intro count
    induction count with
    | zero =>
        intro _
        simp
    | succ prev ih =>
        intro hSuccLe
        have hPrev := ih (by omega)
        have hStepLe := monotone_of_step hMono
          (show start + prev * stride ≤ start + (prev + 1) * stride by
            have : prev * stride ≤ (prev + 1) * stride :=
              Nat.mul_le_mul_right stride (Nat.le_succ prev)
            omega)
        have hLarge := hEachLarge prev (by omega)
        rw [Nat.succ_mul]
        omega
  have hAtSteps := hTelescope steps le_rfl
  have hTopLe : seq (start + steps * stride) ≤ cap := hBound _
  have hGtCap : cap < steps * (cap / steps + 1) := by
    have hMod := Nat.mod_add_div cap steps
    have hModLt : cap % steps < steps := Nat.mod_lt cap (by omega)
    have hMul : steps * (cap / steps + 1) = steps * (cap / steps) + steps := by ring
    omega
  omega

/-! ### Length-bounded merge graphs -/

namespace Automaton

section Basic

variable {Q α : Type*}

/-- Distinct states `leftState ≠ rightState` merged by a word of length at most `time`. -/
def AreMergedWithin (A : Automaton Q α) (time : ℕ) (leftState rightState : Q) : Prop :=
  leftState ≠ rightState ∧
    ∃ w : List α, w.length ≤ time ∧ A.eval leftState w = A.eval rightState w

lemma areMergedWithin_symm (A : Automaton Q α) {time : ℕ} {leftState rightState : Q}
    (hMerged : A.AreMergedWithin time leftState rightState) :
    A.AreMergedWithin time rightState leftState :=
  ⟨hMerged.1.symm, let ⟨w, hwLen, hwEq⟩ := hMerged.2; ⟨w, hwLen, hwEq.symm⟩⟩

lemma not_areMergedWithin_self (A : Automaton Q α) (time : ℕ) (q : Q) :
    ¬ A.AreMergedWithin time q q :=
  fun h => h.1 rfl

lemma areMergedWithin_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) {leftState rightState : Q}
    (hMerged : A.AreMergedWithin lowTime leftState rightState) :
    A.AreMergedWithin highTime leftState rightState :=
  ⟨hMerged.1, let ⟨w, hwLen, hwEq⟩ := hMerged.2; ⟨w, hwLen.trans hLe, hwEq⟩⟩

end Basic

section FiniteState

variable {Q α : Type*} [Fintype Q]

/-- Neighborhood of `center` in the length-`time` merge graph `E_time`. -/
noncomputable def mergeNeighbors (A : Automaton Q α) (time : ℕ) (center : Q) : Finset Q :=
  open Classical in
  Finset.univ.filter (fun other => A.AreMergedWithin time center other)

@[simp]
lemma mem_mergeNeighbors (A : Automaton Q α) {time : ℕ} {center other : Q} :
    other ∈ A.mergeNeighbors time center ↔ A.AreMergedWithin time center other := by
  classical
  simp [Automaton.mergeNeighbors]

lemma mem_mergeNeighbors_symm (A : Automaton Q α) {time : ℕ} {leftState rightState : Q} :
    rightState ∈ A.mergeNeighbors time leftState ↔
      leftState ∈ A.mergeNeighbors time rightState := by
  simp only [Automaton.mem_mergeNeighbors]
  exact ⟨A.areMergedWithin_symm, A.areMergedWithin_symm⟩

lemma not_mem_mergeNeighbors_self (A : Automaton Q α) (time : ℕ) (q : Q) :
    q ∉ A.mergeNeighbors time q := by
  rw [Automaton.mem_mergeNeighbors]
  exact A.not_areMergedWithin_self time q

lemma mergeNeighbors_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) (center : Q) :
    A.mergeNeighbors lowTime center ⊆ A.mergeNeighbors highTime center := by
  intro other hMem
  rw [Automaton.mem_mergeNeighbors] at hMem ⊢
  exact A.areMergedWithin_mono hLe hMem

/-- Degree of `center` in the length-`time` merge graph. -/
noncomputable def mergeDeg (A : Automaton Q α) (time : ℕ) (center : Q) : ℕ :=
  (A.mergeNeighbors time center).card

/-- Minimum degree `m_time` of the length-`time` merge graph. -/
noncomputable def minMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) : ℕ :=
  (Finset.univ.image (A.mergeDeg time)).min' (Finset.univ_nonempty.image _)

/-- Maximum degree `Δ_time` of the length-`time` merge graph. -/
noncomputable def maxMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) : ℕ :=
  (Finset.univ.image (A.mergeDeg time)).max' (Finset.univ_nonempty.image _)

lemma minMergeDeg_le_mergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) (q : Q) :
    A.minMergeDeg time ≤ A.mergeDeg time q :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))

lemma mergeDeg_le_maxMergeDeg [Nonempty Q] (A : Automaton Q α) (time : ℕ) (q : Q) :
    A.mergeDeg time q ≤ A.maxMergeDeg time :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))

/-- A subset `S ⊆ Q` is independent in the length-`time` merge graph if no two states of `S`
are adjacent in `E_time`. -/
def IsMergeIndependent (A : Automaton Q α) (time : ℕ) (S : Finset Q) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, v ∉ A.mergeNeighbors time u

lemma isMergeIndependent_mono (A : Automaton Q α) {lowTime highTime : ℕ}
    (hLe : lowTime ≤ highTime) {S : Finset Q} (hIndep : A.IsMergeIndependent highTime S) :
    A.IsMergeIndependent lowTime S :=
  fun u hu v hv hLow => hIndep u hu v hv (A.mergeNeighbors_mono hLe u hLow)

/-- Pushing a `T`-independent set `S` forward by a word `w` with `w.length + t ≤ T` preserves
its cardinality and yields a `t`-independent set. -/
lemma isMergeIndependent_image_shift [DecidableEq Q] (A : Automaton Q α)
    {T t : ℕ} {S : Finset Q} (hIndep : A.IsMergeIndependent T S)
    {w : List α} (hw : w.length + t ≤ T) :
    (A.image S w).card = S.card ∧ A.IsMergeIndependent t (A.image S w) := by
  constructor
  · apply Finset.card_image_of_injOn
    intro x hx y hy hEq
    by_contra hNe
    exact hIndep x hx y hy (A.mem_mergeNeighbors.mpr ⟨hNe, w, by omega, hEq⟩)
  · intro x hx y hy hAdj
    obtain ⟨a, ha, rfl⟩ := A.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := A.mem_image.mp hy
    obtain ⟨hNe, u, hu, hEq⟩ := A.mem_mergeNeighbors.mp hAdj
    exact hIndep a ha b hb (A.mem_mergeNeighbors.mpr ⟨fun h => hNe (by rw [h]),
      w ++ u, by rw [List.length_append]; omega, by simpa using hEq⟩)

/-- Every word of length at most `T` has image cardinality at least the size of any
`T`-independent set. -/
lemma card_le_card_image_univ_of_isMergeIndependent [DecidableEq Q] (A : Automaton Q α)
    {T : ℕ} {S : Finset Q} (hIndep : A.IsMergeIndependent T S)
    {w : List α} (hw : w.length ≤ T) :
    S.card ≤ (A.image Finset.univ w).card :=
  (A.isMergeIndependent_image_shift (t := 0) hIndep (by omega)).1.ge.trans
    (Finset.card_le_card (A.image_subset_image (Finset.subset_univ _) w))

/-- **Hong's degree transport inequality**: in a strongly connected DFA on `n` states,
`Δ_time ≤ D(n - 1) + m_{time + (n - 1)}`. -/
theorem maxMergeDeg_le_shortCorank_add_minMergeDeg [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (hSC : A.IsStronglyConnected) (time : ℕ) :
    A.maxMergeDeg time ≤
      A.maxCorankAtLength (Fintype.card Q - 1) +
        A.minMergeDeg (time + (Fintype.card Q - 1)) := by
  set shortLen := Fintype.card Q - 1
  have hHighMem := Finset.max'_mem (Finset.univ.image (A.mergeDeg time))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hHighMem with ⟨highState, -, hHighEq⟩
  change A.mergeDeg time highState = A.maxMergeDeg time at hHighEq
  have hLowMem := Finset.min'_mem (Finset.univ.image (A.mergeDeg (time + shortLen)))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hLowMem with ⟨lowState, -, hLowEq⟩
  change A.mergeDeg (time + shortLen) lowState = A.minMergeDeg (time + shortLen) at hLowEq
  rcases A.exists_word_le_pred_card hSC lowState highState with ⟨bridge, hBridgeLen, hBridgeEval⟩
  have hPreSub :
      A.preimage (A.mergeNeighbors time highState) bridge ⊆
        A.mergeNeighbors (time + shortLen) lowState := by
    intro p hp
    have hEvalIn : A.eval p bridge ∈ A.mergeNeighbors time highState :=
      (A.mem_preimage).mp hp
    rw [A.mem_mergeNeighbors] at hEvalIn ⊢
    rcases hEvalIn with ⟨hEvalNe, uWord, hULen, hUEq⟩
    have hpNeLow : lowState ≠ p := fun hEq => hEvalNe (hEq ▸ hBridgeEval).symm
    refine ⟨hpNeLow, bridge ++ uWord, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · rw [A.eval_append, A.eval_append, hBridgeEval, hUEq]
  set nbrs := A.mergeNeighbors time highState
  set img := A.image Finset.univ bridge
  have hSplitNbrs : nbrs.card = (nbrs ∩ img).card + (nbrs \ img).card :=
    (Finset.card_inter_add_card_sdiff nbrs img).symm
  have hInterLe : (nbrs ∩ img).card ≤ A.minMergeDeg (time + shortLen) := by
    calc (nbrs ∩ img).card
        ≤ (A.preimage nbrs bridge).card := A.card_inter_image_univ_le_card_preimage nbrs bridge
      _ ≤ (A.mergeNeighbors (time + shortLen) lowState).card := Finset.card_le_card hPreSub
      _ = A.minMergeDeg (time + shortLen) := hLowEq
  have hSdiffLe : (nbrs \ img).card ≤ A.maxCorankAtLength shortLen := by
    have hSubCompl : nbrs \ img ⊆ Finset.univ \ img :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ nbrs) (Finset.Subset.refl img)
    have hComplEq : (Finset.univ \ img).card = Fintype.card Q - img.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    exact (Finset.card_le_card hSubCompl).trans
      ((le_of_eq hComplEq).trans (A.corank_le_maxCorankAtLength hBridgeLen))
  rw [← hHighEq]
  change nbrs.card ≤ _
  omega

end FiniteState

end Automaton

end TruthMines.Core.Automata
