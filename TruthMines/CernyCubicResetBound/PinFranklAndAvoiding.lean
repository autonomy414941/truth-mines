import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.CernyCubicResetBound.AutomataAndCorank
import TruthMines.Core.Automata.Compression

/-!
# Pin–Frankl Polynomial-Tensor Compression, Source-Defect Exact-Transversal Bounds, and Fiber-Multiplicity Avoiding

This module establishes foundational and sharpened corank-gap inequalities for synchronizing DFAs:
1. **Pin–Frankl corank-gap bound** (Frankl 1982; Pin 1983): `δ(r) ≤ (r + 2).choose 2` via symmetric
   univariate Vandermonde polynomial forms over `ℚ`, together with exact binomial telescoping
   `6 * ∑_{r ∈ [a, b)} (r + 2).choose 2 = b (b + 1) (b + 2) - a (a + 1) (a + 2)` and the
   classical cubic bound `6 * rt(A) ≤ n^3 - n`.
2. **Source-defect exact-transversal corank-gap theorem**: sharpening Borisov's global
   exact-transversal bound `δ(r) ≤ λ(r) + r + 1` (Borisov, November 2026, `hexagon:2611.00932v1`
   Result (3), `doi:10.5281/zenodo.24463928`) by the global one-step source defect
   `d₁(A) = card Q - card (oneStepImage A)`, we prove
   `δ(r) ≤ λ(r) + (r - d₁(A)) + 1` unconditionally for every `1 ≤ r ≤ n - 2`, together with an
   infinite family of source-extended binary synchronizing automata attaining exact equality
   `δ(d + 1) = 3 = λ(d + 1) + ((d + 1) - d) + 1` for every `d ≥ 1` (strictly improving Borisov's
   `3 + d` by `d`).
3. **Szykuła avoiding-word lemma and fiber-multiplicity cheap-gap theorem**: refining Shitov's
   cheap-gap upgrade `δ(r) ≤ λ(τ) + 2 r` (Shitov 2019, `arXiv:1901.06542`; Szykuła 2018) to the
   exact non-singleton fiber state count `k(v) = n - card (singletonFibers A v) ≤ 2 r` of any
   length-`λ(r)` corank-`r` word `v`, proving `δ(r) ≤ λ(τ) + k(v)` whenever
   `2 ≤ card (singletonFibers A v)` and `k(v) < δ(τ)` (removing the `2 r + 2 ≤ n` half-rank
   restriction whenever `v` has concentrated fibers).
-/

namespace TruthMines.CernyCubicResetBound

open TruthMines.Core.Automata

open scoped BigOperators

/-! ### Linear pushforward stabilization, Global Exact-Transversal, and Shitov avoiding -/

section LinearPushforward

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

export TruthMines.Core.Automata (indicatorVec)

namespace Automaton

export TruthMines.Core.Automata.Automaton (
  pushMap
  pushMap_nil
  pushMap_append
  pushMap_nonneg
  sum_pushMap_eq_sum_preimage
  sum_univ_pushMap
  pushMap_indicatorVec_of_card_eq
  pushMap_indicatorVec_of_reset
  variations
  variation_mem
  variations_mono
  orbit_growth
  mem_short_variations
  subspace_stabilization_obstruction
  sum_preimage_eq_of_short
)

end Automaton

/-- One-step reachable states `U₁(A)`: states occurring in the image of at least one single-letter
transition. -/
noncomputable def _root_.TruthMines.Core.Automata.Automaton.oneStepImage (A : Automaton Q α) : Finset Q :=
  open Classical in
  Finset.univ.filter (fun dst => ∃ src : Q, ∃ sym : α, A.step src sym = dst)

/-- Global one-step source defect `d₁(A) = card Q - card (oneStepImage A)`: number of states with
in-degree zero across all letters. -/
noncomputable def _root_.TruthMines.Core.Automata.Automaton.sourceDefect (A : Automaton Q α) : ℕ :=
  Fintype.card Q - A.oneStepImage.card

omit [DecidableEq Q] in
lemma _root_.TruthMines.Core.Automata.Automaton.mem_oneStepImage {A : Automaton Q α} {dst : Q} :
    dst ∈ A.oneStepImage ↔ ∃ src : Q, ∃ sym : α, A.step src sym = dst := by
  classical
  simp [Automaton.oneStepImage]

omit [DecidableEq Q] in
lemma _root_.TruthMines.Core.Automata.Automaton.eval_mem_oneStepImage_of_ne_nil (A : Automaton Q α) (q : Q)
    {w : List α} (hw : w ≠ []) :
    A.eval q w ∈ A.oneStepImage := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton prev sym _ =>
      rw [A.eval_append, A.eval_singleton, A.mem_oneStepImage]
      exact ⟨A.eval q prev, sym, rfl⟩

lemma _root_.TruthMines.Core.Automata.Automaton.image_subset_oneStepImage_of_ne_nil (A : Automaton Q α) (S : Finset Q)
    {w : List α} (hw : w ≠ []) :
    A.image S w ⊆ A.oneStepImage := by
  intro dst hDst
  rcases A.mem_image.mp hDst with ⟨src, _, rfl⟩
  exact A.eval_mem_oneStepImage_of_ne_nil src hw

/-- **Source-Defect Exact-Transversal Corank-Gap Theorem**: for every synchronizing DFA `A` on
`n` states and every `1 ≤ r` with `r + 1 < n`,
`δ(r) ≤ λ(r) + (r - sourceDefect A) + 1`, sharpening Borisov's `δ(r) ≤ λ(r) + r + 1`
(`hexagon:2611.00932v1` Result (3)) by the global one-step source defect `sourceDefect A`. -/
theorem _root_.TruthMines.Core.Automata.Automaton.corankGap_le_minCorankLength_add_sub_sourceDefect [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r : ℕ} (hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ A.minCorankLength r + (r - A.sourceDefect) + 1 := by
  have hAlphaNonempty : Nonempty α := by
    rcases hSync with ⟨resetW, hReset⟩
    cases resetW with
    | nil =>
        have hCard := (A.isResetWord_iff_card_image_univ_le_one []).mp hReset
        rw [A.image_nil, Finset.card_univ] at hCard
        omega
    | cons sym _ => exact ⟨sym⟩
  rcases hAlphaNonempty with ⟨sym₀⟩
  have hOneStepLe : A.oneStepImage.card ≤ Fintype.card Q := Finset.card_le_univ _
  have hDefectCard : A.oneStepImage.card + A.sourceDefect = Fintype.card Q := by
    unfold Automaton.sourceDefect; omega
  by_cases hRLtDef : r < A.sourceDefect
  · have hSingleSub : A.image Finset.univ [sym₀] ⊆ A.oneStepImage :=
      A.image_subset_oneStepImage_of_ne_nil Finset.univ (by simp)
    have hSingleCard : (A.image Finset.univ [sym₀]).card + (r + 1) ≤ Fintype.card Q := by
      have hLe := Finset.card_le_card hSingleSub
      omega
    have hNextLeOne : A.minCorankLength (r + 1) ≤ 1 := by
      simpa using A.minCorankLength_le_of_card_add_le hSingleCard
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hDefLeR : A.sourceDefect ≤ r := not_lt.mp hRLtDef
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hrLt) with
    ⟨baseWord, hBaseLen, hBaseCard⟩
  set imgSet := A.image Finset.univ baseWord
  by_cases hAlreadySmall : imgSet.card + (r + 1) ≤ Fintype.card Q
  · have hNextLe := A.minCorankLength_le_of_card_add_le hAlreadySmall
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hExactCard : imgSet.card = Fintype.card Q - r := by omega
  have hCardGeTwo : 2 ≤ imgSet.card := by omega
  have hBaseNeNil : baseWord ≠ [] := by
    intro hNil
    have hEqUniv : imgSet = Finset.univ := by dsimp [imgSet]; rw [hNil, A.image_nil]
    have hCardUniv : imgSet.card = Fintype.card Q := by rw [hEqUniv, Finset.card_univ]
    omega
  have hImgSubOne : imgSet ⊆ A.oneStepImage :=
    A.image_subset_oneStepImage_of_ne_nil Finset.univ hBaseNeNil
  by_contra hExceeds
  have hExceeds' : A.minCorankLength r + (r - A.sourceDefect) + 1 < A.corankGap r :=
    not_le.mp hExceeds
  have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
  set effDim := r - A.sourceDefect
  have hNoCompress : ∀ w : List α, w.length ≤ effDim + 1 →
      (A.image imgSet w).card = imgSet.card ∧
      (A.image (A.image imgSet w) baseWord).card = imgSet.card := by
    intro w hw
    have hFirstEq : (A.image imgSet w).card = imgSet.card := by
      have hLe := A.card_image_le imgSet w
      by_contra hNe
      have hComb : (A.image Finset.univ (baseWord ++ w)).card + (r + 1) ≤ Fintype.card Q := by
        rw [A.image_append]
        change (A.image imgSet w).card + (r + 1) ≤ Fintype.card Q
        omega
      have hNextLe := A.minCorankLength_le_of_card_add_le hComb
      rw [List.length_append, hBaseLen] at hNextLe
      omega
    refine ⟨hFirstEq, ?_⟩
    have hLe := (A.card_image_le (A.image imgSet w) baseWord).trans (le_of_eq hFirstEq)
    by_contra hNe
    have hComb :
        (A.image Finset.univ (baseWord ++ w ++ baseWord)).card + (r + 1) ≤ Fintype.card Q := by
      rw [A.image_append, A.image_append]
      change (A.image (A.image imgSet w) baseWord).card + (r + 1) ≤ Fintype.card Q
      omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hComb
    rw [List.length_append, List.length_append, hBaseLen] at hNextLe
    omega
  -- Since `1 + λ(r) < λ(r + 1)`, prepending `sym₀` preserves image cardinality `n - r`,
  -- so every `y ∈ imgSet` admits a `baseWord`-preimage inside `A.oneStepImage`.
  have hPrependEq : A.image A.oneStepImage baseWord = imgSet := by
    have hSub : A.image A.oneStepImage baseWord ⊆ imgSet :=
      A.image_subset_image (Finset.subset_univ _) baseWord
    have hSymSub : A.image Finset.univ [sym₀] ⊆ A.oneStepImage :=
      A.image_subset_oneStepImage_of_ne_nil Finset.univ (by simp)
    have hSymBaseSub : A.image Finset.univ ([sym₀] ++ baseWord) ⊆
        A.image A.oneStepImage baseWord := by
      rw [A.image_append]
      exact A.image_subset_image hSymSub baseWord
    have hSymBaseCard : (A.image Finset.univ ([sym₀] ++ baseWord)).card = imgSet.card := by
      have hLe := (Finset.card_le_card hSymBaseSub).trans (Finset.card_le_card hSub)
      by_contra hNe
      have hComb : (A.image Finset.univ ([sym₀] ++ baseWord)).card + (r + 1) ≤ Fintype.card Q := by
        omega
      have hNextLe := A.minCorankLength_le_of_card_add_le hComb
      rw [List.length_append, List.length_singleton, hBaseLen] at hNextLe
      omega
    refine Finset.eq_of_subset_of_card_le hSub ?_
    rw [← hSymBaseCard]
    exact Finset.card_le_card hSymBaseSub
  let srcSet := Finset.univ \ A.oneStepImage
  have hSrcCard : srcSet.card = A.sourceDefect := by
    dsimp [srcSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rfl
  -- Joint linear map recording fiber sums over `imgSet` and coordinates on `srcSet`.
  let fiberAndSrcMap :
      (Q → ℚ) →ₗ[ℚ] (({y : Q // y ∈ imgSet} → ℚ) × ({q : Q // q ∈ srcSet} → ℚ)) :=
    { toFun := fun z =>
        (fun y => ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = y.val), z p,
         fun q => z q.val)
      map_add' := fun zL zR => by
        apply Prod.ext
        · ext y; simp [Finset.sum_add_distrib]
        · ext q; simp
      map_smul' := fun c z => by
        apply Prod.ext
        · ext y; simp [smul_eq_mul, Finset.mul_sum]
        · ext q; simp }
  have hJointSurj : Function.Surjective fiberAndSrcMap := by
    rintro ⟨targetY, targetSrc⟩
    have hHasPre : ∀ y : {y : Q // y ∈ imgSet},
        ∃ src ∈ A.oneStepImage, A.eval src baseWord = y.val := by
      intro y
      have hyIn : y.val ∈ A.image A.oneStepImage baseWord := hPrependEq.symm ▸ y.property
      exact A.mem_image.mp hyIn
    choose preState hPreInOne hPreEval using hHasPre
    let srcVec : Q → ℚ := fun q =>
      if hMem : q ∈ srcSet then targetSrc ⟨q, hMem⟩ else 0
    let corrY : {y : Q // y ∈ imgSet} → ℚ := fun y =>
      targetY y - ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = y.val), srcVec p
    let preVec : Q → ℚ := fun q =>
      srcVec q + ∑ y : {y : Q // y ∈ imgSet}, if q = preState y then corrY y else 0
    refine ⟨preVec, ?_⟩
    apply Prod.ext
    · ext yGoal
      have hInner :
          (∑ x : {y : Q // y ∈ imgSet},
            ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val),
              if p = preState x then corrY x else 0) = corrY yGoal := by
        rw [Finset.sum_eq_single yGoal]
        · rw [Finset.sum_eq_single (preState yGoal)]
          · simp
          · intro other _ hNe; simp [hNe]
          · intro hNotIn
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (preState yGoal), hPreEval yGoal⟩)
              hNotIn
        · intro yOther _ hNeY
          apply Finset.sum_eq_zero
          intro p hpFilter
          have hpEval : A.eval p baseWord = yGoal.val := (Finset.mem_filter.mp hpFilter).2
          have hNePre : p ≠ preState yOther := by
            intro hEqP
            rw [hEqP, hPreEval yOther] at hpEval
            exact hNeY (Subtype.ext hpEval)
          simp [hNePre]
        · intro hNotUniv
          exact absurd (Finset.mem_univ yGoal) hNotUniv
      change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val),
        (srcVec p + ∑ y : {y : Q // y ∈ imgSet}, if p = preState y then corrY y else 0)) =
        targetY yGoal
      rw [Finset.sum_add_distrib, Finset.sum_comm, hInner]
      change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val), srcVec p) +
        (targetY yGoal -
          ∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yGoal.val), srcVec p) =
        targetY yGoal
      ring
    · ext qSrc
      have hNotInOne : qSrc.val ∉ A.oneStepImage := (Finset.mem_sdiff.mp qSrc.property).2
      have hSumZero :
          (∑ y : {y : Q // y ∈ imgSet}, if qSrc.val = preState y then corrY y else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        have hNe : qSrc.val ≠ preState y := fun hEq => hNotInOne (hEq ▸ hPreInOne y)
        simp [hNe]
      change srcVec qSrc.val +
        (∑ y : {y : Q // y ∈ imgSet}, if qSrc.val = preState y then corrY y else 0) =
        targetSrc qSrc
      rw [hSumZero, add_zero]
      simp [srcVec, qSrc.property]
  have hKerDim : Module.finrank ℚ (LinearMap.ker fiberAndSrcMap) = effDim := by
    have hRankNull := LinearMap.finrank_range_add_finrank_ker fiberAndSrcMap
    rw [LinearMap.range_eq_top.mpr hJointSurj, finrank_top] at hRankNull
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe, hExactCard, hSrcCard]
      at hRankNull
    omega
  have hTransversalFiber :
      ∀ T : Finset Q, T.card = imgSet.card → (A.image T baseWord).card = imgSet.card →
        ∀ y : {y : Q // y ∈ imgSet}, (fiberAndSrcMap (indicatorVec T)).1 y = 1 := by
    intro T hTCard hTImgCard y
    have hSub : A.image T baseWord ⊆ imgSet :=
      A.image_subset_image (Finset.subset_univ T) baseWord
    have hImgEq : A.image T baseWord = imgSet :=
      Finset.eq_of_subset_of_card_le hSub (by omega)
    have hInjOn : Set.InjOn (fun q => A.eval q baseWord) (T : Set Q) :=
      Finset.injOn_of_card_image_eq (hTImgCard.trans hTCard.symm)
    have hyIn : y.val ∈ A.image T baseWord := hImgEq.symm ▸ y.property
    rcases A.mem_image.mp hyIn with ⟨src, hSrcInT, hSrcEval⟩
    change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = y.val),
      indicatorVec T p) = 1
    rw [Finset.sum_eq_single src]
    · simp [indicatorVec, hSrcInT]
    · intro other hOtherFilter hOtherNe
      have hOtherEval : A.eval other baseWord = y.val := (Finset.mem_filter.mp hOtherFilter).2
      have hOtherNotInT : other ∉ T :=
        fun hInT => hOtherNe (hInjOn hInT hSrcInT (hOtherEval.trans hSrcEval.symm))
      simp [indicatorVec, hOtherNotInT]
    · intro hNotInFilter
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ src, hSrcEval⟩) hNotInFilter
  have hBaseSelfCard : (A.image imgSet baseWord).card = imgSet.card := by
    simpa using (hNoCompress [] (Nat.zero_le _)).2
  have hImgWSubOne : ∀ w : List α, A.image imgSet w ⊆ A.oneStepImage := by
    intro w
    by_cases hwNil : w = []
    · subst hwNil; simpa using hImgSubOne
    · exact A.image_subset_oneStepImage_of_ne_nil imgSet hwNil
  have hAllWords := A.subspace_stabilization_obstruction imgSet
    (LinearMap.ker fiberAndSrcMap) effDim (le_of_eq hKerDim)
    (fun w hw => (hNoCompress w hw).1)
    (fun w hw => by
      rw [LinearMap.mem_ker, map_sub]
      apply Prod.ext
      · ext y
        change (fiberAndSrcMap (indicatorVec (A.image imgSet w))).1 y -
          (fiberAndSrcMap (indicatorVec imgSet)).1 y = 0
        rw [hTransversalFiber (A.image imgSet w) (hNoCompress w hw).1 (hNoCompress w hw).2,
          hTransversalFiber imgSet rfl hBaseSelfCard, sub_self]
      · ext qSrc
        have hNotOne : qSrc.val ∉ A.oneStepImage := (Finset.mem_sdiff.mp qSrc.property).2
        have hNotW : qSrc.val ∉ A.image imgSet w := fun hIn => hNotOne (hImgWSubOne w hIn)
        have hNotBase : qSrc.val ∉ imgSet := fun hIn => hNotOne (hImgSubOne hIn)
        change indicatorVec (A.image imgSet w) qSrc.val - indicatorVec imgSet qSrc.val = 0
        simp [indicatorVec, hNotW, hNotBase])
  rcases hSync with ⟨resetW, resetTarget, hResetTarget⟩
  have hAtReset := LinearMap.mem_ker.mp (hAllWords resetW)
  rw [map_sub, A.pushMap_indicatorVec_of_reset imgSet resetW hResetTarget] at hAtReset
  have hFstReset := congrArg Prod.fst hAtReset
  have hExistsOther : ∃ y ∈ imgSet, y ≠ A.eval resetTarget baseWord := by
    have hCardErase : 1 ≤ (imgSet.erase (A.eval resetTarget baseWord)).card := by
      have hEraseGe := Finset.pred_card_le_card_erase (s := imgSet) (a := A.eval resetTarget baseWord)
      omega
    rcases Finset.card_pos.mp (by omega : 0 < (imgSet.erase (A.eval resetTarget baseWord)).card)
      with ⟨y, hy⟩
    exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1⟩
  rcases hExistsOther with ⟨yChoice, hyMem, hyNe⟩
  have hAtY :
      (fiberAndSrcMap (fun q => if q = resetTarget then (imgSet.card : ℚ) else 0)).1
        ⟨yChoice, hyMem⟩ -
      (fiberAndSrcMap (indicatorVec imgSet)).1 ⟨yChoice, hyMem⟩ = 0 :=
    congrFun hFstReset ⟨yChoice, hyMem⟩
  rw [hTransversalFiber imgSet rfl hBaseSelfCard ⟨yChoice, hyMem⟩] at hAtY
  have hZeroPush :
      (fiberAndSrcMap (fun q => if q = resetTarget then (imgSet.card : ℚ) else 0)).1
        ⟨yChoice, hyMem⟩ = 0 := by
    change (∑ p ∈ Finset.univ.filter (fun q => A.eval q baseWord = yChoice),
      if p = resetTarget then (imgSet.card : ℚ) else 0) = 0
    apply Finset.sum_eq_zero
    intro p hp
    have hpEval : A.eval p baseWord = yChoice := (Finset.mem_filter.mp hp).2
    have hpNe : p ≠ resetTarget := fun hEq => hyNe (hEq ▸ hpEval.symm)
    simp [hpNe]
  rw [hZeroPush] at hAtY
  norm_num at hAtY

/-- **Global Exact-Transversal Corank-Gap Bound** (Borisov, November 2026,
`hexagon:2611.00932v1` Result (3), `doi:10.5281/zenodo.24463928`): for every synchronizing DFA
on `n` states and every `1 ≤ r` with `r + 1 < n`, `δ(r) ≤ λ(r) + r + 1`. -/
theorem _root_.TruthMines.Core.Automata.Automaton.corankGap_le_minCorankLength_add_succ [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r : ℕ} (hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ A.minCorankLength r + r + 1 := by
  have hSharp := A.corankGap_le_minCorankLength_add_sub_sourceDefect hSync hrPos hrLt
  omega

/-- Union of all singleton fibers of `A.eval · w`: states `q ∈ Q` with no other `p ≠ q`
mapping to `A.eval q w`. -/
def _root_.TruthMines.Core.Automata.Automaton.singletonFibers (A : Automaton Q α) (w : List α) : Finset Q :=
  Finset.univ.filter (fun q => (Finset.univ.filter (fun p => A.eval p w = A.eval q w)).card = 1)

/-- At most `2 * corank(w)` states belong to fibers of size `≥ 2`. -/
lemma _root_.TruthMines.Core.Automata.Automaton.card_compl_singletonFibers_le_two_mul (A : Automaton Q α) (w : List α) :
    (Finset.univ \ A.singletonFibers w).card ≤
      2 * (Fintype.card Q - (A.image Finset.univ w).card) := by
  let img := A.image Finset.univ w
  let fiber : Q → Finset Q := fun y => Finset.univ.filter (fun p => A.eval p w = y)
  have hFiberPos : ∀ y ∈ img, 1 ≤ (fiber y).card := by
    intro y hy
    rcases A.mem_image.mp hy with ⟨src, -, rfl⟩
    exact Finset.card_pos.mpr ⟨src, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hDisj : (img : Set Q).PairwiseDisjoint fiber := by
    intro yL _ yR _ hNe
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hpL hpR
    exact hNe (hpL.symm.trans hpR)
  have hTotalCard : ∑ y ∈ img, (fiber y).card = Fintype.card Q := by
    rw [← Finset.card_biUnion hDisj]
    have hEqUniv : img.biUnion fiber = Finset.univ := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact ⟨A.eval q w, A.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩
    rw [hEqUniv, Finset.card_univ]
  let heavyImg := img.filter (fun y => 2 ≤ (fiber y).card)
  have hComplEq : Finset.univ \ A.singletonFibers w = heavyImg.biUnion fiber := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Automaton.singletonFibers,
      Finset.mem_filter, Finset.mem_biUnion, heavyImg]
    constructor
    · intro hNotOne
      have hInImg : A.eval q w ∈ img := A.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      have hPos := hFiberPos (A.eval q w) hInImg
      refine ⟨A.eval q w, ⟨hInImg, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩
      change ¬ (fiber (A.eval q w)).card = 1 at hNotOne
      omega
    · rintro ⟨y, ⟨_, hGeTwo⟩, hInFib⟩
      have hEqY : A.eval q w = y := (Finset.mem_filter.mp hInFib).2
      rw [hEqY]
      change ¬ (fiber y).card = 1
      omega
  have hDisjHeavy : (heavyImg : Set Q).PairwiseDisjoint fiber :=
    hDisj.subset (Finset.filter_subset _ img)
  rw [hComplEq, Finset.card_biUnion hDisjHeavy]
  have hPointwise :
      ∑ y ∈ heavyImg, (fiber y).card ≤ ∑ y ∈ img, 2 * ((fiber y).card - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not img (fun y => 2 ≤ (fiber y).card)
      (fun y => 2 * ((fiber y).card - 1))]
    have hLeftLe :
        ∑ y ∈ heavyImg, (fiber y).card ≤
          ∑ y ∈ heavyImg, 2 * ((fiber y).card - 1) := by
      refine Finset.sum_le_sum ?_
      intro y hy
      have hGeTwo : 2 ≤ (fiber y).card := (Finset.mem_filter.mp hy).2
      omega
    exact hLeftLe.trans (Nat.le_add_right _ _)
  have hSumSub :
      ∑ y ∈ img, ((fiber y).card - 1) = Fintype.card Q - img.card := by
    have hAddOne : ∑ y ∈ img, (((fiber y).card - 1) + 1) = ∑ y ∈ img, (fiber y).card := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      have hPos := hFiberPos y hy
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hTotalCard] at hAddOne
    omega
  rw [← Finset.mul_sum, hSumSub] at hPointwise
  exact hPointwise

/-- **Fiber-multiplicity cheap-gap theorem**: let `targetWord` be any word of length `λ(r)` and
corank at least `r` (`1 ≤ r`, `r + 1 < card Q`), and let
`k = card Q - card (singletonFibers A targetWord) ≤ 2 * r` be its non-singleton fiber state count.
Whenever `2 ≤ card (singletonFibers A targetWord)` (which removes Shitov's `2 * r + 2 ≤ card Q`
half-rank restriction whenever `targetWord` has concentrated fibers) and `k < δ(tau)`
(`tau + 1 < card Q`), we have `δ(r) ≤ λ(tau) + k`. -/
theorem _root_.TruthMines.Core.Automata.Automaton.corankGap_le_minCorankLength_add_nonSingletonDefect [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r tau : ℕ} (_hrPos : 1 ≤ r) (hrLt : r + 1 < Fintype.card Q)
    (hTauLt : tau + 1 < Fintype.card Q)
    (targetWord : List α)
    (hTargetLen : targetWord.length = A.minCorankLength r)
    (hTargetCard : (A.image Finset.univ targetWord).card + r ≤ Fintype.card Q)
    (hSingGeTwo : 2 ≤ (A.singletonFibers targetWord).card)
    (hLargeGap : Fintype.card Q - (A.singletonFibers targetWord).card < A.corankGap tau) :
    A.corankGap r ≤
      A.minCorankLength tau + (Fintype.card Q - (A.singletonFibers targetWord).card) := by
  by_cases hAlreadySmall : (A.image Finset.univ targetWord).card + (r + 1) ≤ Fintype.card Q
  · have hNextLe := A.minCorankLength_le_of_card_add_le hAlreadySmall
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hTargetExact : (A.image Finset.univ targetWord).card = Fintype.card Q - r := by omega
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hTauLt) with
    ⟨tauWord, hTauLen, hTauCard⟩
  set tauSet := A.image Finset.univ tauWord
  have hTauExact : tauSet.card = Fintype.card Q - tau := by
    by_contra hNe
    have hStrict : tauSet.card + (tau + 1) ≤ Fintype.card Q := by omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hStrict
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hTauLt
    omega
  set singSet := A.singletonFibers targetWord
  set nonSingCount := Fintype.card Q - singSet.card
  have hSingLeUniv : singSet.card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ singSet
  have hNonSingPos : 1 ≤ nonSingCount := by
    have hSingSubImg : singSet.card ≤ (A.image Finset.univ targetWord).card := by
      have hInj : Set.InjOn (fun q => A.eval q targetWord) (singSet : Set Q) := by
        intro q₁ hq₁ q₂ _ hEq
        have hFibOne :
            (Finset.univ.filter (fun p => A.eval p targetWord = A.eval q₁ targetWord)).card = 1 :=
          (Finset.mem_filter.mp hq₁).2
        rcases Finset.card_eq_one.mp hFibOne with ⟨uPt, hUEq⟩
        have h1 : q₁ ∈ Finset.univ.filter (fun p => A.eval p targetWord = A.eval q₁ targetWord) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have h2 : q₂ ∈ Finset.univ.filter (fun p => A.eval p targetWord = A.eval q₁ targetWord) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
        rw [hUEq] at h1 h2
        exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
      rw [← Finset.card_image_of_injOn hInj]
      exact Finset.card_le_card (A.image_subset_image (Finset.subset_univ _) targetWord)
    dsimp [nonSingCount]
    omega
  have hTauNoCompress :
      ∀ w : List α, w.length ≤ nonSingCount → (A.image tauSet w).card = tauSet.card := by
    intro w hw
    have hLe := A.card_image_le tauSet w
    by_contra hNe
    have hComb : (A.image Finset.univ (tauWord ++ w)).card + (tau + 1) ≤ Fintype.card Q := by
      rw [A.image_append]
      change (A.image tauSet w).card + (tau + 1) ≤ Fintype.card Q
      omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hComb
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hTauLt
    rw [List.length_append, hTauLen] at hNextLe
    omega
  have hSingNonempty : singSet.Nonempty := Finset.card_pos.mp (by omega)
  have hExistsAvoidWord :
      ∃ w : List α, w.length ≤ nonSingCount ∧ ¬ singSet ⊆ A.image tauSet w := by
    by_cases hSub : singSet ⊆ tauSet
    · by_cases hEq : singSet = tauSet
      · have hNotAllClosed : ¬ ∀ sym : α, A.image tauSet [sym] = tauSet := by
          intro hClosed
          rcases hSync with ⟨resetW, hReset⟩
          have hInvAll : ∀ w : List α, A.image tauSet w = tauSet := by
            intro w
            induction w with
            | nil => simp
            | cons sym rest ih =>
                have hStep : A.image tauSet (sym :: rest) =
                    A.image (A.image tauSet [sym]) rest := by
                  simpa using A.image_append tauSet [sym] rest
                rw [hStep, hClosed sym, ih]
          have hResetCard := (A.isResetWord_iff_card_image_univ_le_one resetW).mp hReset
          have hSubReset : A.image tauSet resetW ⊆ A.image Finset.univ resetW :=
            A.image_subset_image (Finset.subset_univ _) resetW
          have hTauLeOne : tauSet.card ≤ 1 := by
            rw [← hInvAll resetW]
            exact (Finset.card_le_card hSubReset).trans hResetCard
          omega
        have hExistsSym : ∃ sym : α, A.image tauSet [sym] ≠ tauSet := by
          by_contra hAllEq
          exact hNotAllClosed (fun sym => by
            by_contra hNe
            exact hAllEq ⟨sym, hNe⟩)
        rcases hExistsSym with ⟨sym, hNeSym⟩
        refine ⟨[sym], by simp; omega, ?_⟩
        intro hSubSym
        rw [hEq] at hSubSym
        have hCardSym := hTauNoCompress [sym] (by simp; omega)
        exact hNeSym (Finset.eq_of_subset_of_card_le hSubSym (le_of_eq hCardSym)).symm
      · have hStrictSub : singSet ⊂ tauSet := lt_of_le_of_ne hSub hEq
        rcases A.exists_avoiding_or_compressing_word hSync hSingNonempty hStrictSub with
          ⟨w, hwLen, hAvoidOrDrop⟩
        have hwLeK : w.length ≤ nonSingCount := hwLen
        rcases hAvoidOrDrop with hAvoid | hDrop
        · exact ⟨w, hwLeK, hAvoid⟩
        · exact absurd (hTauNoCompress w hwLeK) (Nat.ne_of_lt hDrop)
    · exact ⟨[], by simp, by simpa using hSub⟩
  rcases hExistsAvoidWord with ⟨avoidWord, hAvoidLen, hNotSub⟩
  have hExistsMissed : ∃ missed ∈ singSet, missed ∉ A.image tauSet avoidWord := by
    by_contra hAllIn
    apply hNotSub
    intro q hq
    by_contra hNotIn
    exact hAllIn ⟨q, hq, hNotIn⟩
  rcases hExistsMissed with ⟨missed, hMissedSing, hMissedNotIn⟩
  let combined := tauWord ++ avoidWord ++ targetWord
  have hMissedImageAbsent :
      A.eval missed targetWord ∉ A.image Finset.univ combined := by
    dsimp [combined]
    rw [A.image_append, A.image_append]
    change A.eval missed targetWord ∉ A.image (A.image tauSet avoidWord) targetWord
    intro hIn
    rcases A.mem_image.mp hIn with ⟨pre, hPreIn, hPreEval⟩
    have hFibOne :
        (Finset.univ.filter (fun p => A.eval p targetWord = A.eval missed targetWord)).card = 1 :=
      (Finset.mem_filter.mp hMissedSing).2
    rcases Finset.card_eq_one.mp hFibOne with ⟨uniquePt, hUniqueEq⟩
    have hMissedMem : missed ∈ Finset.univ.filter
        (fun p => A.eval p targetWord = A.eval missed targetWord) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hPreMem : pre ∈ Finset.univ.filter
        (fun p => A.eval p targetWord = A.eval missed targetWord) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPreEval⟩
    rw [hUniqueEq] at hMissedMem hPreMem
    have hPreEqMissed : pre = missed :=
      (Finset.mem_singleton.mp hPreMem).trans (Finset.mem_singleton.mp hMissedMem).symm
    exact hMissedNotIn (hPreEqMissed ▸ hPreIn)
  have hCombSubErase :
      A.image Finset.univ combined ⊆
        (A.image Finset.univ targetWord).erase (A.eval missed targetWord) := by
    intro dst hDst
    refine Finset.mem_erase.mpr ⟨fun hEq => hMissedImageAbsent (hEq ▸ hDst), ?_⟩
    dsimp [combined] at hDst
    exact A.image_univ_append_subset (tauWord ++ avoidWord) targetWord hDst
  have hMissedImgMem : A.eval missed targetWord ∈ A.image Finset.univ targetWord :=
    A.mem_image.mpr ⟨missed, Finset.mem_univ _, rfl⟩
  have hCombCardLe :
      (A.image Finset.univ combined).card + (r + 1) ≤ Fintype.card Q := by
    have hLeErase := Finset.card_le_card hCombSubErase
    rw [Finset.card_erase_of_mem hMissedImgMem, hTargetExact] at hLeErase
    omega
  have hNextLe := A.minCorankLength_le_of_card_add_le hCombCardLe
  have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
  dsimp [combined] at hNextLe
  rw [List.length_append, List.length_append, hTauLen, hTargetLen] at hNextLe
  omega

/-- **Shitov's corank-gap upgrade** (Shitov 2019, `arXiv:1901.06542`): if `1 ≤ r`,
`2 * r + 2 ≤ card Q`, `tau + 1 < card Q`, and `δ(tau) > 2 * r`, then
`δ(r) ≤ λ(tau) + 2 * r`. -/
theorem _root_.TruthMines.Core.Automata.Automaton.corankGap_le_minCorankLength_add_two_mul [Nonempty Q]
    (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {r tau : ℕ} (hrPos : 1 ≤ r) (hrHalf : 2 * r + 2 ≤ Fintype.card Q)
    (hTauLt : tau + 1 < Fintype.card Q) (hLargeGap : 2 * r < A.corankGap tau) :
    A.corankGap r ≤ A.minCorankLength tau + 2 * r := by
  have hrLt : r + 1 < Fintype.card Q := by omega
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hrLt) with
    ⟨targetWord, hTargetLen, hTargetCard⟩
  by_cases hAlreadySmall : (A.image Finset.univ targetWord).card + (r + 1) ≤ Fintype.card Q
  · have hNextLe := A.minCorankLength_le_of_card_add_le hAlreadySmall
    have hAddEq := A.minCorankLength_succ_eq_add_corankGap hSync hrLt
    omega
  have hTargetExact : (A.image Finset.univ targetWord).card = Fintype.card Q - r := by omega
  have hComplCard := A.card_compl_singletonFibers_le_two_mul targetWord
  have hSingDiff :
      (Finset.univ \ A.singletonFibers targetWord).card =
        Fintype.card Q - (A.singletonFibers targetWord).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hSingLeUniv : (A.singletonFibers targetWord).card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ (A.singletonFibers targetWord)
  have hNonSingLeTwoR : Fintype.card Q - (A.singletonFibers targetWord).card ≤ 2 * r := by
    rw [hSingDiff, hTargetExact] at hComplCard
    omega
  have hRefined := A.corankGap_le_minCorankLength_add_nonSingletonDefect hSync hrPos hrLt hTauLt
    targetWord hTargetLen hTargetCard (by omega) (lt_of_le_of_lt hNonSingLeTwoR hLargeGap)
  omega

end LinearPushforward

section SourceExtendedTightness

/-- Source-extended four-state Černý automaton on `Fin (d + 4)` over `Bool`:
states `0 .. d - 1` are in-degree-zero source states feeding into state `d`, while the four states
`{d, d + 1, d + 2, d + 3}` form the classical 4-state Černý automaton `𝒞₄` (`false` merges
`0 .. d → d + 1` and fixes `d + 1, d + 2, d + 3`; `true` cyclically shifts
`d ↦ d + 1 ↦ d + 2 ↦ d + 3 ↦ d`). -/
def sourceExtendedCernyFour (d : ℕ) : Automaton (Fin (d + 4)) Bool where
  step q sym :=
    if sym then
      ⟨d + ((q.val - d + 1) % 4), by omega⟩
    else
      if q.val ≤ d then ⟨d + 1, by omega⟩ else q

private def seCycleOrigin (d : ℕ) : Fin (d + 4) := ⟨d, by omega⟩
private def seCycleMerge (d : ℕ) : Fin (d + 4) := ⟨d + 1, by omega⟩
private def seCycleMid (d : ℕ) : Fin (d + 4) := ⟨d + 2, by omega⟩
private def seCycleLast (d : ℕ) : Fin (d + 4) := ⟨d + 3, by omega⟩

private lemma seStep_false_of_le (d : ℕ) {q : Fin (d + 4)} (hLe : q.val ≤ d) :
    (sourceExtendedCernyFour d).step q false = seCycleMerge d := by
  dsimp [sourceExtendedCernyFour, seCycleMerge]
  exact ite_eq_left_iff.mpr (fun hNot => absurd hLe hNot)

@[simp] private lemma seStep_origin_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleOrigin d) false = seCycleMerge d :=
  seStep_false_of_le d (le_refl d)

@[simp] private lemma seStep_merge_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMerge d) false = seCycleMerge d := by
  dsimp [sourceExtendedCernyFour, seCycleMerge]
  exact ite_eq_right_iff.mpr (fun hLe => absurd hLe (by omega))

@[simp] private lemma seStep_mid_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMid d) false = seCycleMid d := by
  dsimp [sourceExtendedCernyFour, seCycleMid]
  exact ite_eq_right_iff.mpr (fun hLe => absurd hLe (by omega))

@[simp] private lemma seStep_last_false (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleLast d) false = seCycleLast d := by
  dsimp [sourceExtendedCernyFour, seCycleLast]
  exact ite_eq_right_iff.mpr (fun hLe => absurd hLe (by omega))

@[simp] private lemma seStep_origin_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleOrigin d) true = seCycleMerge d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleOrigin, seCycleMerge]; omega

@[simp] private lemma seStep_merge_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMerge d) true = seCycleMid d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleMerge, seCycleMid]; omega

@[simp] private lemma seStep_mid_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleMid d) true = seCycleLast d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleMid, seCycleLast]; omega

@[simp] private lemma seStep_last_true (d : ℕ) :
    (sourceExtendedCernyFour d).step (seCycleLast d) true = seCycleOrigin d := by
  apply Fin.ext; dsimp [sourceExtendedCernyFour, seCycleLast, seCycleOrigin]; omega

lemma sourceExtendedCernyFour_isSynchronizing (d : ℕ) :
    (sourceExtendedCernyFour d).IsSynchronizing := by
  let w : List Bool := [false, true, true, true, false, true, true, true, false]
  refine ⟨w, seCycleMerge d, fun q => ?_⟩
  have hCases :
      q.val ≤ d ∨ q = seCycleMerge d ∨ q = seCycleMid d ∨ q = seCycleLast d := by
    have hVal : q.val ≤ d ∨ q.val = d + 1 ∨ q.val = d + 2 ∨ q.val = d + 3 := by omega
    rcases hVal with hCaseOrigin | hCaseMerge | hCaseMid | hCaseLast
    · exact Or.inl hCaseOrigin
    · exact Or.inr (Or.inl (Fin.ext hCaseMerge))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hCaseMid)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext hCaseLast)))
  rcases hCases with hLe | rfl | rfl | rfl
  · simp [w, Automaton.eval, seStep_false_of_le d hLe]
  · simp [w, Automaton.eval]
  · simp [w, Automaton.eval]
  · simp [w, Automaton.eval]

lemma sourceExtendedCernyFour_sourceDefect (d : ℕ) :
    (sourceExtendedCernyFour d).sourceDefect = d := by
  have hOneEq :
      (sourceExtendedCernyFour d).oneStepImage =
        Finset.univ.filter (fun q : Fin (d + 4) => d ≤ q.val) := by
    ext q
    rw [Automaton.mem_oneStepImage, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨src, sym, rfl⟩
      cases sym
      · dsimp [sourceExtendedCernyFour]
        split_ifs with hLe
        · change d ≤ d + 1; omega
        · exact le_of_lt (not_le.mp hLe)
      · change d ≤ d + ((src.val - d + 1) % 4)
        omega
    · intro hGe
      have hFour : q.val = d ∨ q.val = d + 1 ∨ q.val = d + 2 ∨ q.val = d + 3 := by omega
      rcases hFour with hCaseOrigin | hCaseMerge | hCaseMid | hCaseLast
      · exact ⟨seCycleLast d, true, (seStep_last_true d).trans (Fin.ext hCaseOrigin.symm)⟩
      · exact ⟨seCycleOrigin d, true, (seStep_origin_true d).trans (Fin.ext hCaseMerge.symm)⟩
      · exact ⟨seCycleMerge d, true, (seStep_merge_true d).trans (Fin.ext hCaseMid.symm)⟩
      · exact ⟨seCycleMid d, true, (seStep_mid_true d).trans (Fin.ext hCaseLast.symm)⟩
  unfold Automaton.sourceDefect
  rw [hOneEq, Fintype.card_fin]
  let emb : Fin 4 ↪ Fin (d + 4) :=
    ⟨fun i => ⟨d + i.val, by omega⟩, fun i j hEq => by
      have hVal := congrArg Fin.val hEq
      dsimp at hVal
      exact Fin.ext (by omega)⟩
  have hMapEq :
      Finset.univ.filter (fun q : Fin (d + 4) => d ≤ q.val) = Finset.univ.map emb := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hGe
      refine ⟨⟨q.val - d, by omega⟩, ?_⟩
      apply Fin.ext
      change d + (q.val - d) = q.val
      omega
    · rintro ⟨i, rfl⟩
      change d ≤ d + i.val
      omega
  rw [hMapEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Arbitrarily large strict separation and tightness of the source-defect bound**:
for every target defect `d ≥ 1`, the `(d + 4)`-state synchronizing binary automaton
`sourceExtendedCernyFour d` has `sourceDefect = d` and at corank `r = d + 1` satisfies
`δ(r) = 3 = λ(r) + (r - sourceDefect) + 1`, attaining our source-defect bound with exact equality
while strictly improving Borisov's `λ(r) + r + 1 = 3 + d` by `d`. -/
theorem exists_automaton_strict_sourceDefect_improvement (d : ℕ) (hdPos : 1 ≤ d) :
    let A := sourceExtendedCernyFour d
    let r := d + 1
    A.IsSynchronizing ∧
    1 ≤ r ∧
    r + 1 < Fintype.card (Fin (d + 4)) ∧
    A.sourceDefect = d ∧
    A.minCorankLength r = 1 ∧
    A.corankGap r = 3 ∧
    A.corankGap r = A.minCorankLength r + (r - A.sourceDefect) + 1 ∧
    A.minCorankLength r + (r - A.sourceDefect) + 1 + d = A.minCorankLength r + r + 1 ∧
    A.minCorankLength r + (r - A.sourceDefect) + 1 < A.minCorankLength r + r + 1 := by
  dsimp only
  have hSync := sourceExtendedCernyFour_isSynchronizing d
  have hDef := sourceExtendedCernyFour_sourceDefect d
  let sOrigin : Fin (d + 4) := seCycleOrigin d
  let sMerge : Fin (d + 4) := seCycleMerge d
  let sMid : Fin (d + 4) := seCycleMid d
  let sLast : Fin (d + 4) := seCycleLast d
  have hNeOriginMerge : sOrigin ≠ sMerge := fun h => by have := congrArg Fin.val h; dsimp [sOrigin, sMerge, seCycleOrigin, seCycleMerge] at this; omega
  have hNeOriginMid : sOrigin ≠ sMid := fun h => by have := congrArg Fin.val h; dsimp [sOrigin, sMid, seCycleOrigin, seCycleMid] at this; omega
  have hNeOriginLast : sOrigin ≠ sLast := fun h => by have := congrArg Fin.val h; dsimp [sOrigin, sLast, seCycleOrigin, seCycleLast] at this; omega
  have hNeMergeMid : sMerge ≠ sMid := fun h => by have := congrArg Fin.val h; dsimp [sMerge, sMid, seCycleMerge, seCycleMid] at this; omega
  have hNeMergeLast : sMerge ≠ sLast := fun h => by have := congrArg Fin.val h; dsimp [sMerge, sLast, seCycleMerge, seCycleLast] at this; omega
  have hNeMidLast : sMid ≠ sLast := fun h => by have := congrArg Fin.val h; dsimp [sMid, sLast, seCycleMid, seCycleLast] at this; omega
  have hTripleCard :
      ∀ a b c : Fin (d + 4), a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin (d + 4))).card = 3 := by
    intro a b c hab hac hbc
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  -- 1. `(sourceExtendedCernyFour d).minCorankLength (d + 1) = 1` via single letter `[false]`.
  have hImgFalse : (sourceExtendedCernyFour d).image Finset.univ [false] = {sMerge, sMid, sLast} := by
    ext q
    rw [(sourceExtendedCernyFour d).mem_image]
    simp only [Finset.mem_univ, true_and, Automaton.eval_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨src, rfl⟩
      by_cases hLe : src.val ≤ d
      · exact Or.inl (seStep_false_of_le d hLe)
      · have hCases : src = sMerge ∨ src = sMid ∨ src = sLast := by
          have hVal : src.val = d + 1 ∨ src.val = d + 2 ∨ src.val = d + 3 := by omega
          rcases hVal with hCaseMerge | hCaseMid | hCaseLast
          · exact Or.inl (Fin.ext hCaseMerge)
          · exact Or.inr (Or.inl (Fin.ext hCaseMid))
          · exact Or.inr (Or.inr (Fin.ext hCaseLast))
        rcases hCases with rfl | rfl | rfl
        · exact Or.inl (seStep_merge_false d)
        · exact Or.inr (Or.inl (seStep_mid_false d))
        · exact Or.inr (Or.inr (seStep_last_false d))
    · rintro (rfl | rfl | rfl)
      · exact ⟨sMerge, seStep_merge_false d⟩
      · exact ⟨sMid, seStep_mid_false d⟩
      · exact ⟨sLast, seStep_last_false d⟩
  have hMinOne : (sourceExtendedCernyFour d).minCorankLength (d + 1) = 1 := by
    have hLeOne : (sourceExtendedCernyFour d).minCorankLength (d + 1) ≤ 1 := by
      have hCardAdd :
          ((sourceExtendedCernyFour d).image Finset.univ [false]).card + (d + 1) ≤
            Fintype.card (Fin (d + 4)) := by
        rw [hImgFalse, hTripleCard sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast, Fintype.card_fin]; omega
      simpa using (sourceExtendedCernyFour d).minCorankLength_le_of_card_add_le hCardAdd
    have hPos : 1 ≤ (sourceExtendedCernyFour d).minCorankLength (d + 1) := by
      by_contra hZero
      have hEqZ : (sourceExtendedCernyFour d).minCorankLength (d + 1) = 0 := by omega
      rcases (sourceExtendedCernyFour d).exists_word_minCorankLength hSync
          (by simp : d + 1 < Fintype.card (Fin (d + 4))) with ⟨w, hwLen, hwCard⟩
      rw [hEqZ, List.length_eq_zero_iff] at hwLen
      rw [hwLen, (sourceExtendedCernyFour d).image_nil, Finset.card_univ, Fintype.card_fin]
        at hwCard
      omega
    omega
  -- 2. Upper bound `corankGap (d + 1) ≤ 3` directly from our source-defect theorem.
  have hGapLeThree : (sourceExtendedCernyFour d).corankGap (d + 1) ≤ 3 := by
    have hB := (sourceExtendedCernyFour d).corankGap_le_minCorankLength_add_sub_sourceDefect hSync
      (by omega : 1 ≤ d + 1) (by simp : (d + 1) + 1 < Fintype.card (Fin (d + 4)))
    rw [hMinOne, hDef] at hB
    omega
  -- 3. Lower bound `3 ≤ corankGap (d + 1)`: every word of length `≤ 3` has image size `≥ 3`.
  have hThreeFromWitnesses :
      ∀ (w : List Bool) (a b c : Fin (d + 4)),
        a ≠ b → a ≠ c → b ≠ c →
        a ∈ (sourceExtendedCernyFour d).image Finset.univ w →
        b ∈ (sourceExtendedCernyFour d).image Finset.univ w →
        c ∈ (sourceExtendedCernyFour d).image Finset.univ w →
        3 ≤ ((sourceExtendedCernyFour d).image Finset.univ w).card := by
    intro w a b c hab hac hbc ha hb hc
    have hSub : ({a, b, c} : Finset (Fin (d + 4))) ⊆ (sourceExtendedCernyFour d).image Finset.univ w := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    exact (hTripleCard a b c hab hac hbc) ▸ Finset.card_le_card hSub
  have hStepOneSub :
      ∀ symFirst : Bool, ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) ⊆
        (sourceExtendedCernyFour d).image Finset.univ [symFirst] := by
    intro symFirst q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    cases symFirst
    · rcases hq with rfl | rfl | rfl
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMerge, Finset.mem_univ _, seStep_merge_false d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMid, Finset.mem_univ _, seStep_mid_false d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sLast, Finset.mem_univ _, seStep_last_false d⟩
    · rcases hq with rfl | rfl | rfl
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sOrigin, Finset.mem_univ _, seStep_origin_true d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMerge, Finset.mem_univ _, seStep_merge_true d⟩
      · exact (sourceExtendedCernyFour d).mem_image.mpr ⟨sMid, Finset.mem_univ _, seStep_mid_true d⟩
  have hMemTail :
      ∀ (symFirst : Bool) (rest : List Bool) (x : Fin (d + 4)),
        x ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) →
        (sourceExtendedCernyFour d).eval x rest ∈
          (sourceExtendedCernyFour d).image Finset.univ (symFirst :: rest) := by
    intro symFirst rest x hx
    have hEqApp :
        (sourceExtendedCernyFour d).image Finset.univ (symFirst :: rest) =
          (sourceExtendedCernyFour d).image
            ((sourceExtendedCernyFour d).image Finset.univ [symFirst]) rest := by
      simpa using (sourceExtendedCernyFour d).image_append Finset.univ [symFirst] rest
    rw [hEqApp]
    exact (sourceExtendedCernyFour d).mem_image.mpr ⟨x, hStepOneSub symFirst hx, rfl⟩
  have hMergeMem : sMerge ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) := by simp
  have hMidMem : sMid ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) := by simp
  have hLastMem : sLast ∈ ({sMerge, sMid, sLast} : Finset (Fin (d + 4))) := by simp
  have hLenLeThree :
      ∀ w : List Bool, w.length ≤ 3 → 3 ≤ ((sourceExtendedCernyFour d).image Finset.univ w).card := by
    intro w hw
    rcases w with _ | ⟨symFirst, rest⟩
    · exact hThreeFromWitnesses [] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
        (by simp) (by simp) (by simp)
    · rcases rest with _ | ⟨symSecond, _ | ⟨symThird, _ | _⟩⟩
      · exact hThreeFromWitnesses [symFirst] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
          (hMemTail symFirst [] sMerge hMergeMem) (hMemTail symFirst [] sMid hMidMem) (hMemTail symFirst [] sLast hLastMem)
      · cases symSecond
        · exact hThreeFromWitnesses [symFirst, false] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
            (by simpa [Automaton.eval, sMerge] using hMemTail symFirst [false] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid] using hMemTail symFirst [false] sMid hMidMem)
            (by simpa [Automaton.eval, sLast] using hMemTail symFirst [false] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, true] sMid sLast sOrigin hNeMidLast hNeOriginMid.symm hNeOriginLast.symm
            (by simpa [Automaton.eval, sMerge, sMid] using hMemTail symFirst [true] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sLast] using hMemTail symFirst [true] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sOrigin] using hMemTail symFirst [true] sLast hLastMem)
      · cases symSecond <;> cases symThird
        · exact hThreeFromWitnesses [symFirst, false, false] sMerge sMid sLast hNeMergeMid hNeMergeLast hNeMidLast
            (by simpa [Automaton.eval, sMerge] using hMemTail symFirst [false, false] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid] using hMemTail symFirst [false, false] sMid hMidMem)
            (by simpa [Automaton.eval, sLast] using hMemTail symFirst [false, false] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, false, true] sMid sLast sOrigin hNeMidLast hNeOriginMid.symm hNeOriginLast.symm
            (by simpa [Automaton.eval, sMerge, sMid] using hMemTail symFirst [false, true] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sLast] using hMemTail symFirst [false, true] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sOrigin] using hMemTail symFirst [false, true] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, true, false] sMid sLast sMerge hNeMidLast hNeMergeMid.symm hNeMergeLast.symm
            (by simpa [Automaton.eval, sMerge, sMid] using hMemTail symFirst [true, false] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sLast] using hMemTail symFirst [true, false] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sOrigin, sMerge] using hMemTail symFirst [true, false] sLast hLastMem)
        · exact hThreeFromWitnesses [symFirst, true, true] sLast sOrigin sMerge hNeOriginLast.symm hNeMergeLast.symm hNeOriginMerge
            (by simpa [Automaton.eval, sMerge, sLast] using hMemTail symFirst [true, true] sMerge hMergeMem)
            (by simpa [Automaton.eval, sMid, sOrigin] using hMemTail symFirst [true, true] sMid hMidMem)
            (by simpa [Automaton.eval, sLast, sMerge] using hMemTail symFirst [true, true] sLast hLastMem)
      · simp only [List.length_cons] at hw
        omega
  have hMinNextGeFour : 4 ≤ (sourceExtendedCernyFour d).minCorankLength (d + 2) := by
    rcases (sourceExtendedCernyFour d).exists_word_minCorankLength hSync
        (by simp : d + 2 < Fintype.card (Fin (d + 4))) with ⟨w, hwLen, hwCard⟩
    rw [Fintype.card_fin] at hwCard
    by_contra hLtFour
    have hwLeThree : w.length ≤ 3 := by omega
    have hGeThree := hLenLeThree w hwLeThree
    omega
  have hGapGeThree : 3 ≤ (sourceExtendedCernyFour d).corankGap (d + 1) := by
    have hAddEq :
        (sourceExtendedCernyFour d).minCorankLength (d + 2) =
          (sourceExtendedCernyFour d).minCorankLength (d + 1) +
            (sourceExtendedCernyFour d).corankGap (d + 1) :=
      (sourceExtendedCernyFour d).minCorankLength_succ_eq_add_corankGap hSync
        (by simp : (d + 1) + 1 < Fintype.card (Fin (d + 4)))
    omega
  have hGapEq : (sourceExtendedCernyFour d).corankGap (d + 1) = 3 := by omega
  refine ⟨hSync, by omega, by simp, hDef, hMinOne, hGapEq, ?_, ?_, ?_⟩
  · omega
  · omega
  · have _ := hdPos; omega

end SourceExtendedTightness


namespace Automaton

export TruthMines.Core.Automata.Automaton (
  exists_compression_le_choose
  corankGap_le_choose_add_two
  six_mul_resetThreshold_le_cube_sub
  oneStepImage
  sourceDefect
  mem_oneStepImage
  eval_mem_oneStepImage_of_ne_nil
  image_subset_oneStepImage_of_ne_nil
  corankGap_le_minCorankLength_add_sub_sourceDefect
  corankGap_le_minCorankLength_add_succ
  singletonFibers
  card_compl_singletonFibers_le_two_mul
  exists_avoiding_or_compressing_word
  corankGap_le_minCorankLength_add_nonSingletonDefect
  corankGap_le_minCorankLength_add_two_mul
)

end Automaton

end TruthMines.CernyCubicResetBound
