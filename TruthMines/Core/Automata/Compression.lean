module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Automata.Krylov

/-!
# Pin–Frankl Compression, Classical Cubic Reset Bound, and Szykuła Avoiding Words

Shared compression and avoidance foundations for synchronizing deterministic finite automata:
- Frankl's two-uniform skew set-pairs inequality (`frankl_two_uniform_skew_bound`) via symmetric
  univariate Vandermonde polynomial forms over `ℚ`.
- Pin–Frankl subset compression (`Automaton.exists_compression_le_choose`), its quadratic
  compression corollary (`Automaton.exists_compression_le_sq`), the corank-gap bound
  `δ(r) ≤ (r + 2).choose 2` (`Automaton.corankGap_le_choose_add_two`), and the classical cubic
  reset-threshold bound `6 * rt(A) ≤ n^3 - n` (`Automaton.six_mul_resetThreshold_le_cube_sub`).
- Szykuła's avoiding-or-compressing word lemma (`Automaton.exists_avoiding_or_compressing_word`),
  derived from `Automaton.subspace_stabilization_obstruction`.
-/

@[expose] public section

namespace TruthMines.Core.Automata

open scoped BigOperators
open Polynomial

/-! ### Exact binomial telescoping for Pin–Frankl sums -/

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have hEven : Even (m * (m - 1)) := Nat.even_mul_pred_self m
  rcases hEven with ⟨halfVal, hHalf⟩
  omega

private lemma six_mul_choose_add_two (r : ℕ) :
    6 * (r + 2).choose 2 = (r + 1) * (r + 2) * (r + 3) - r * (r + 1) * (r + 2) := by
  have hTwo := two_mul_choose_two (r + 2)
  have hSub : r + 2 - 1 = r + 1 := by omega
  rw [hSub] at hTwo
  have hSix : 6 * (r + 2).choose 2 = 3 * (2 * (r + 2).choose 2) := by ring
  rw [hSix, hTwo]
  have hExpand :
      (r + 1) * (r + 2) * (r + 3) = r * (r + 1) * (r + 2) + 3 * ((r + 2) * (r + 1)) := by ring
  omega

lemma six_mul_sum_choose_add_two {low high : ℕ} (hLe : low ≤ high) :
    6 * ∑ r ∈ Finset.Ico low high, (r + 2).choose 2 =
      high * (high + 1) * (high + 2) - low * (low + 1) * (low + 2) := by
  induction high with
  | zero =>
      have hZero : low = 0 := Nat.eq_zero_of_le_zero hLe
      subst hZero
      simp
  | succ prev ih =>
      rcases eq_or_lt_of_le hLe with rfl | hLt
      · simp
      · have hLowLe : low ≤ prev := Nat.le_of_lt_succ hLt
        rw [Finset.sum_Ico_succ_top hLowLe, Nat.mul_add, ih hLowLe, six_mul_choose_add_two prev]
        have hMono : low * (low + 1) * (low + 2) ≤ prev * (prev + 1) * (prev + 2) := by
          gcongr
        have hMonoNext :
            prev * (prev + 1) * (prev + 2) ≤ (prev + 1) * (prev + 2) * (prev + 3) := by
          gcongr <;> omega
        have hTop : (prev + 1) * (prev + 1 + 1) * (prev + 1 + 2) =
            (prev + 1) * (prev + 2) * (prev + 3) := by ring
        rw [hTop]
        omega

/-! ### Frankl's skew set-pairs inequality over `ℚ` -/

/-- Upper-triangular index pairs `(first, second)` in `Fin (r + 1) × Fin (r + 1)`. -/
private abbrev UpperIndexPair (r : ℕ) :=
  {pair : Fin (r + 1) × Fin (r + 1) // pair.1.val ≤ pair.2.val}

private lemma card_upperIndexPair (r : ℕ) :
    Fintype.card (UpperIndexPair r) = (r + 2).choose 2 := by
  let twoSubsets :=
    {sub : Finset (Fin (r + 2)) // sub ∈ (Finset.univ : Finset (Fin (r + 2))).powersetCard 2}
  have hPowCard : Fintype.card twoSubsets = (r + 2).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hPowCard]
  refine Fintype.card_of_bijective (f := fun pair : UpperIndexPair r =>
    ⟨{pair.val.1.castSucc, pair.val.2.succ}, ?_⟩) ?_
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    apply Finset.card_pair
    intro hEq
    have hVal : pair.val.1.val = pair.val.2.val + 1 := congrArg Fin.val hEq
    have hLe := pair.property
    omega
  · constructor
    · intro firstPair secondPair hEq
      have hSetEq :
          ({firstPair.val.1.castSucc, firstPair.val.2.succ} : Finset (Fin (r + 2))) =
          {secondPair.val.1.castSucc, secondPair.val.2.succ} :=
        congrArg Subtype.val hEq
      have hFirstLt : firstPair.val.1.val < firstPair.val.2.val + 1 :=
        Nat.lt_succ_of_le firstPair.property
      have hSecondLt : secondPair.val.1.val < secondPair.val.2.val + 1 :=
        Nat.lt_succ_of_le secondPair.property
      have hMemLeft :
          firstPair.val.1.castSucc ∈
            ({secondPair.val.1.castSucc, secondPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [← hSetEq]
        simp
      have hMemRight :
          firstPair.val.2.succ ∈
            ({secondPair.val.1.castSucc, secondPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [← hSetEq]
        simp
      have hMemLeftRev :
          secondPair.val.1.castSucc ∈
            ({firstPair.val.1.castSucc, firstPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [hSetEq]
        simp
      have hMemRightRev :
          secondPair.val.2.succ ∈
            ({firstPair.val.1.castSucc, firstPair.val.2.succ} : Finset (Fin (r + 2))) := by
        rw [hSetEq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMemLeft hMemRight hMemLeftRev
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMemRightRev
      have hValLeft : firstPair.val.1.val = secondPair.val.1.val := by
        rcases hMemLeft with hA | hB
        · exact congrArg Fin.val (Fin.castSucc_inj.mp hA)
        · have hV : firstPair.val.1.val = secondPair.val.2.val + 1 := congrArg Fin.val hB
          rcases hMemLeftRev with hC | hD
          · exact (congrArg Fin.val (Fin.castSucc_inj.mp hC)).symm
          · have hW : secondPair.val.1.val = firstPair.val.2.val + 1 := congrArg Fin.val hD
            omega
      have hValRight : firstPair.val.2.val = secondPair.val.2.val := by
        rcases hMemRight with hA | hB
        · have hV : firstPair.val.2.val + 1 = secondPair.val.1.val := congrArg Fin.val hA
          omega
        · have hV : firstPair.val.2.val + 1 = secondPair.val.2.val + 1 := congrArg Fin.val hB
          omega
      apply Subtype.ext
      exact Prod.ext (Fin.ext hValLeft) (Fin.ext hValRight)
    · rintro ⟨sub, hSub⟩
      rw [Finset.mem_powersetCard] at hSub
      rcases Finset.card_eq_two.mp hSub.2 with ⟨elemA, elemB, hNe, rfl⟩
      have construct_from_lt :
          ∀ lowElem highElem : Fin (r + 2),
            lowElem.val < highElem.val →
            ∃ pair : UpperIndexPair r,
              ({pair.val.1.castSucc, pair.val.2.succ} : Finset (Fin (r + 2))) =
                {lowElem, highElem} := by
        intro lowElem highElem hLt
        have hLowLt : lowElem.val < r + 1 := by omega
        have hHighPos : 1 ≤ highElem.val := by omega
        have hHighPredLt : highElem.val - 1 < r + 1 := by omega
        let firstFin : Fin (r + 1) := ⟨lowElem.val, hLowLt⟩
        let secondFin : Fin (r + 1) := ⟨highElem.val - 1, hHighPredLt⟩
        refine ⟨⟨(firstFin, secondFin), by dsimp [firstFin, secondFin]; omega⟩, ?_⟩
        have hCast : firstFin.castSucc = lowElem := Fin.ext rfl
        have hSucc : secondFin.succ = highElem := Fin.ext (by dsimp [secondFin]; omega)
        rw [hCast, hSucc]
      rcases lt_trichotomy elemA.val elemB.val with hLt | hEqVal | hGt
      · rcases construct_from_lt elemA elemB hLt with ⟨pair, hPair⟩
        exact ⟨pair, Subtype.ext hPair⟩
      · exact absurd (Fin.ext hEqVal) hNe
      · rcases construct_from_lt elemB elemA hGt with ⟨pair, hPair⟩
        refine ⟨pair, Subtype.ext ?_⟩
        dsimp
        rw [hPair, Finset.pair_comm]

/-- Triangular biorthogonality bound: if vectors `vec : Fin count → (Idx → ℚ)` and linear forms
`form : Fin count → ((Idx → ℚ) →ₗ[ℚ] ℚ)` satisfy `form i (vec i) ≠ 0` and
`form i (vec j) = 0` whenever `j < i`, then `count ≤ Fintype.card Idx`. -/
private lemma card_le_of_triangular_forms {Idx : Type*} [Fintype Idx] {count : ℕ}
    (vec : Fin count → (Idx → ℚ))
    (form : Fin count → ((Idx → ℚ) →ₗ[ℚ] ℚ))
    (hDiag : ∀ idx : Fin count, form idx (vec idx) ≠ 0)
    (hLower : ∀ low high : Fin count, low < high → form high (vec low) = 0) :
    count ≤ Fintype.card Idx := by
  have hLinInd : LinearIndependent ℚ vec := by
    rw [linearIndependent_iff']
    intro supp coeff hSumZero elem hElemMem
    by_contra hElemNe
    classical
    let active := supp.filter (fun j => coeff j ≠ 0)
    have hActiveNonempty : active.Nonempty :=
      ⟨elem, Finset.mem_filter.mpr ⟨hElemMem, hElemNe⟩⟩
    let topIdx := active.max' hActiveNonempty
    have hTopActive : topIdx ∈ active := Finset.max'_mem active hActiveNonempty
    have hTopInSupp : topIdx ∈ supp := (Finset.mem_filter.mp hTopActive).1
    have hTopCoeffNe : coeff topIdx ≠ 0 := (Finset.mem_filter.mp hTopActive).2
    have hEvalZero : (form topIdx) (∑ j ∈ supp, coeff j • vec j) = 0 := by
      rw [hSumZero, map_zero]
    rw [map_sum] at hEvalZero
    have hCollapse :
        (∑ j ∈ supp, (form topIdx) (coeff j • vec j)) =
          coeff topIdx * (form topIdx) (vec topIdx) := by
      rw [Finset.sum_eq_single topIdx]
      · simp [map_smul, smul_eq_mul]
      · intro other hOtherInSupp hOtherNe
        simp only [map_smul, smul_eq_mul]
        rcases lt_trichotomy other topIdx with hLt | hEq | hGt
        · rw [hLower other topIdx hLt, mul_zero]
        · exact absurd hEq hOtherNe
        · have hNotActive : other ∉ active := by
            intro hInAct
            exact not_le_of_gt hGt (Finset.le_max' active other hInAct)
          have hCoeffZero : coeff other = 0 := by
            by_contra hNeZ
            exact hNotActive (Finset.mem_filter.mpr ⟨hOtherInSupp, hNeZ⟩)
          rw [hCoeffZero, zero_mul]
      · intro hNotIn
        exact absurd hTopInSupp hNotIn
    rw [hCollapse] at hEvalZero
    exact mul_ne_zero hTopCoeffNe (hDiag topIdx) hEvalZero
  have hCardLe := hLinInd.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_pi] using hCardLe

/-- Frankl's skew set-pairs inequality for `2`-element sets `A_i = {leftPt i, rightPt i}` and
`r`-element sets `B_j`: if `{leftPt i, rightPt i}` is disjoint from `B_i` and meets `B_j` for
every `j < i`, then the length of the sequence is at most `(r + 2).choose 2`. -/
lemma frankl_two_uniform_skew_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r count : ℕ}
    (leftPt rightPt : Fin count → Q)
    (compSet : Fin count → Finset Q)
    (hCardComp : ∀ idx : Fin count, (compSet idx).card = r)
    (hDisjointDiag : ∀ idx : Fin count, leftPt idx ∉ compSet idx ∧ rightPt idx ∉ compSet idx)
    (hMeetLower : ∀ low high : Fin count, low < high →
      leftPt high ∈ compSet low ∨ rightPt high ∈ compSet low) :
    count ≤ (r + 2).choose 2 := by
  let equivFin := Fintype.equivFin Q
  let coord : Q → ℚ := fun q => ((equivFin q).val : ℚ)
  have hCoordInj : Function.Injective coord := by
    intro p q hEq
    have hNat : (equivFin p).val = (equivFin q).val := Nat.cast_injective hEq
    exact equivFin.injective (Fin.ext hNat)
  let rootPoly : Fin count → Polynomial ℚ :=
    fun j => ∏ b ∈ compSet j, (Polynomial.X - Polynomial.C (coord b))
  have hPolyDeg : ∀ j : Fin count, (rootPoly j).natDegree = r := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic]
    · simp [hCardComp j]
    · intro b _
      exact Polynomial.monic_X_sub_C (coord b)
  have hPolyEvalEqSum : ∀ (j : Fin count) (t : ℚ),
      (rootPoly j).eval t = ∑ degIdx : Fin (r + 1), (rootPoly j).coeff degIdx.val * t ^ degIdx.val := by
    intro j t
    have hDegLt : (rootPoly j).natDegree < r + 1 := by
      rw [hPolyDeg j]
      omega
    rw [Polynomial.eval_eq_sum_range' hDegLt, ← Fin.sum_univ_eq_sum_range]
  have hPolyEvalZeroIff : ∀ (j : Fin count) (q : Q),
      (rootPoly j).eval (coord q) = 0 ↔ q ∈ compSet j := by
    intro j q
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      sub_eq_zero]
    constructor
    · rintro ⟨b, hbMem, hCoordEq⟩
      exact (hCoordInj hCoordEq) ▸ hbMem
    · intro hqMem
      exact ⟨q, hqMem, rfl⟩
  let vec : Fin count → (UpperIndexPair r → ℚ) :=
    fun j pair => (rootPoly j).coeff pair.val.1.val * (rootPoly j).coeff pair.val.2.val
  let weight : Fin count → UpperIndexPair r → ℚ :=
    fun i pair =>
      if pair.val.1 = pair.val.2 then
        (coord (leftPt i)) ^ pair.val.1.val * (coord (rightPt i)) ^ pair.val.2.val
      else
        (coord (leftPt i)) ^ pair.val.1.val * (coord (rightPt i)) ^ pair.val.2.val +
          (coord (leftPt i)) ^ pair.val.2.val * (coord (rightPt i)) ^ pair.val.1.val
  let form : Fin count → ((UpperIndexPair r → ℚ) →ₗ[ℚ] ℚ) :=
    fun i =>
      { toFun := fun z => ∑ pair : UpperIndexPair r, z pair * weight i pair
        map_add' := fun z w => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hFormEval : ∀ i j : Fin count,
      form i (vec j) =
        (rootPoly j).eval (coord (leftPt i)) * (rootPoly j).eval (coord (rightPt i)) := by
    intro i j
    rw [hPolyEvalEqSum j (coord (leftPt i)), hPolyEvalEqSum j (coord (rightPt i)),
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    change (∑ pair : UpperIndexPair r, vec j pair * weight i pair) = _
    let term : Fin (r + 1) × Fin (r + 1) → ℚ := fun p =>
      ((rootPoly j).coeff p.1.val * (coord (leftPt i)) ^ p.1.val) *
        ((rootPoly j).coeff p.2.val * (coord (rightPt i)) ^ p.2.val)
    change _ = ∑ p : Fin (r + 1) × Fin (r + 1), term p
    have hSplit :
        (∑ p : Fin (r + 1) × Fin (r + 1), term p) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val),
            term p) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => ¬ p.1.val ≤ p.2.val),
            term p) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val) term).symm
    have hSwapLower :
        (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => ¬ p.1.val ≤ p.2.val),
          term p) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val),
          if p.1 = p.2 then 0 else term p.swap) := by
      have hSubSplit :
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val),
            if p.1 = p.2 then (0 : ℚ) else term p.swap) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val < p.2.val),
            term p.swap) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hLe, hNe⟩
          exact lt_of_le_of_ne hLe (fun hVal => hNe (Fin.ext hVal))
        · intro hLt
          exact ⟨le_of_lt hLt, fun hEq => Nat.ne_of_lt hLt (congrArg Fin.val hEq)⟩
      rw [hSubSplit]
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
          at hp ⊢
        omega
      · intro firstPt _ secondPt _ hEq
        exact Prod.swap_injective hEq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        omega
      · intro p _
        simp
    rw [hSplit, hSwapLower, ← Finset.sum_add_distrib]
    rw [Finset.sum_subtype (Finset.univ.filter
      (fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val))
      (p := fun p : Fin (r + 1) × Fin (r + 1) => p.1.val ≤ p.2.val)
      (fun p => by simp)]
    refine Finset.sum_congr rfl ?_
    intro pair _
    by_cases hEq : pair.val.1 = pair.val.2
    · simp only [vec, weight, term, hEq, ↓reduceIte, add_zero]
      ring
    · simp only [vec, weight, term, hEq, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
      ring
  have hCountLe := card_le_of_triangular_forms vec form
    (fun idx => by
      rw [hFormEval]
      rcases hDisjointDiag idx with ⟨hNotL, hNotR⟩
      exact mul_ne_zero
        ((hPolyEvalZeroIff idx (leftPt idx)).not.mpr hNotL)
        ((hPolyEvalZeroIff idx (rightPt idx)).not.mpr hNotR))
    (fun low high hLt => by
      rw [hFormEval]
      rcases hMeetLower low high hLt with hInL | hInR
      · rw [(hPolyEvalZeroIff low (leftPt high)).mpr hInL, zero_mul]
      · rw [(hPolyEvalZeroIff low (rightPt high)).mpr hInR, mul_zero])
  simpa [card_upperIndexPair] using hCountLe

/-! ### Pin–Frankl compression, cubic bound, and Szykuła avoiding words -/

namespace Automaton

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

/-- **Pin–Frankl compression bound** for an arbitrary set of corank `r`.
The argument applies independently of how the set was obtained. -/
lemma exists_compression_le_choose [Nonempty Q] (hSync : A.IsSynchronizing)
    {r : ℕ} (hr : r + 1 < Fintype.card Q) (S : Finset Q)
    (hBaseExact : S.card = Fintype.card Q - r) :
    ∃ w : List α, w.length ≤ (r + 2).choose 2 ∧
      (A.image S w).card + (r + 1) ≤ Fintype.card Q := by
  let extSet : Set ℕ :=
    {len : ℕ | ∃ ext : List α,
      ext.length = len ∧
      (A.image S ext).card + (r + 1) ≤ Fintype.card Q}
  have hExtNonempty : extSet.Nonempty := by
    rcases hSync with ⟨resetW, hReset⟩
    have hResetCard : (A.image Finset.univ resetW).card ≤ 1 :=
      (A.isResetWord_iff_card_image_univ_le_one resetW).mp hReset
    have hSub : A.image S resetW ⊆ A.image Finset.univ resetW :=
      A.image_subset_image (Finset.subset_univ _) resetW
    have hLeOne : (A.image S resetW).card ≤ 1 :=
      (Finset.card_le_card hSub).trans hResetCard
    exact ⟨resetW.length, resetW, rfl, by omega⟩
  rcases Nat.sInf_mem hExtNonempty with ⟨extWord, hExtLen, hExtCard⟩
  refine ⟨extWord, ?_, hExtCard⟩
  set stepCount := extWord.length
  let stateSet : Fin stepCount → Finset Q :=
    fun idx => A.image S (extWord.take idx.val)
  have hStateSetCard : ∀ idx : Fin stepCount, (stateSet idx).card = Fintype.card Q - r := by
    intro idx
    have hLe : (stateSet idx).card ≤ Fintype.card Q - r :=
      (A.card_image_le _ _).trans (le_of_eq hBaseExact)
    by_contra hNe
    have hStrict : (stateSet idx).card + (r + 1) ≤ Fintype.card Q := by omega
    have hTakeLen : (extWord.take idx.val).length < extWord.length := by
      rw [List.length_take_of_le (Nat.le_of_lt idx.isLt)]
      exact idx.isLt
    have hMinLe : sInf extSet ≤ (extWord.take idx.val).length :=
      Nat.sInf_le ⟨extWord.take idx.val, rfl, hStrict⟩
    omega
  let compSet : Fin stepCount → Finset Q := fun idx => Finset.univ \ stateSet idx
  have hCompCard : ∀ idx : Fin stepCount, (compSet idx).card = r := by
    intro idx
    dsimp [compSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hStateSetCard idx]
    omega
  have hMergedPair : ∀ idx : Fin stepCount,
      ∃ leftState rightState : Q,
        leftState ∈ stateSet idx ∧ rightState ∈ stateSet idx ∧ leftState ≠ rightState ∧
        A.eval leftState (extWord.drop idx.val) = A.eval rightState (extWord.drop idx.val) := by
    intro idx
    have hAfterEq :
        A.image (stateSet idx) (extWord.drop idx.val) =
          A.image S extWord := by
      dsimp [stateSet]
      rw [← A.image_append, List.take_append_drop]
    have hAfterLt : (A.image (stateSet idx) (extWord.drop idx.val)).card < (stateSet idx).card := by
      rw [hAfterEq, hStateSetCard idx]
      omega
    by_contra hNoMerge
    have hInjOn : Set.InjOn (fun q => A.eval q (extWord.drop idx.val)) (stateSet idx : Set Q) := by
      intro p hp q hq hEq
      by_contra hNe
      exact hNoMerge ⟨p, q, hp, hq, hNe, hEq⟩
    have hEqCard := Finset.card_image_of_injOn hInjOn
    change (A.image (stateSet idx) (extWord.drop idx.val)).card = (stateSet idx).card at hEqCard
    omega
  choose leftPt rightPt hLeftMem hRightMem hPairNe hPairMerged using hMergedPair
  refine frankl_two_uniform_skew_bound leftPt rightPt compSet hCompCard ?_ ?_
  · intro idx
    dsimp [compSet]
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (hLeftMem idx),
      fun h => (Finset.mem_sdiff.mp h).2 (hRightMem idx)⟩
  · intro low high hLt
    by_contra hNeither
    have hLeftInLow : leftPt high ∈ stateSet low := by
      by_contra hNotIn
      exact hNeither (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotIn⟩))
    have hRightInLow : rightPt high ∈ stateSet low := by
      by_contra hNotIn
      exact hNeither (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotIn⟩))
    let spliced : List α := extWord.take low.val ++ extWord.drop high.val
    have hHighLe : high.val ≤ extWord.length := Nat.le_of_lt high.isLt
    have hLowLe : low.val ≤ extWord.length := Nat.le_of_lt (lt_of_lt_of_le hLt hHighLe)
    have hSplicedLen : spliced.length < extWord.length := by
      simp only [spliced, List.length_append, List.length_take_of_le hLowLe, List.length_drop]
      omega
    have hShrink :
        (A.image (stateSet low) (extWord.drop high.val)).card < (stateSet low).card := by
      have hSubErase :
          A.image (stateSet low) (extWord.drop high.val) ⊆
            A.image ((stateSet low).erase (rightPt high)) (extWord.drop high.val) := by
        intro dst hDst
        rcases A.mem_image.mp hDst with ⟨src, hSrcMem, rfl⟩
        by_cases hEqR : src = rightPt high
        · subst hEqR
          rw [← hPairMerged high]
          exact A.mem_image.mpr
            ⟨leftPt high, Finset.mem_erase.mpr ⟨hPairNe high, hLeftInLow⟩, rfl⟩
        · exact A.mem_image.mpr ⟨src, Finset.mem_erase.mpr ⟨hEqR, hSrcMem⟩, rfl⟩
      have hEraseLt : ((stateSet low).erase (rightPt high)).card < (stateSet low).card :=
        Finset.card_erase_lt_of_mem hRightInLow
      exact lt_of_le_of_lt
        ((Finset.card_le_card hSubErase).trans (A.card_image_le _ _)) hEraseLt
    have hSplicedCard :
        (A.image S spliced).card + (r + 1) ≤ Fintype.card Q := by
      dsimp [spliced]
      rw [A.image_append]
      change (A.image (stateSet low) (extWord.drop high.val)).card + (r + 1) ≤ Fintype.card Q
      have hLowCard := hStateSetCard low
      omega
    have hMinLe : sInf extSet ≤ spliced.length := Nat.sInf_le ⟨spliced, rfl, hSplicedCard⟩
    omega

/-- Any subset of at least two states in a synchronizing DFA can be strictly compressed in at most
`card Q ^ 2` letters. -/
lemma exists_compression_le_sq [Nonempty Q] (hSync : A.IsSynchronizing)
    {S : Finset Q} (hCard : 2 ≤ S.card) :
    ∃ w : List α, w.length ≤ Fintype.card Q ^ 2 ∧ (A.image S w).card < S.card := by
  let r := Fintype.card Q - S.card
  have hn := Finset.card_le_univ S
  have hr : r + 2 ≤ Fintype.card Q := by unfold r; omega
  obtain ⟨w, hw, he⟩ := A.exists_compression_le_choose hSync (r := r)
    (by omega) S (by unfold r; omega)
  have hc : (r + 2).choose 2 ≤ Fintype.card Q ^ 2 := by
    have := Nat.mul_le_mul hr (by omega : r + 2 - 1 ≤ Fintype.card Q)
    rw [sq]; have := two_mul_choose_two (r + 2); omega
  exact ⟨w, hw.trans hc, by unfold r at he; omega⟩

/-- **Pin–Frankl corank-gap theorem**: every consecutive corank gap satisfies
`δ(r) ≤ (r + 2).choose 2`. -/
theorem corankGap_le_choose_add_two [Nonempty Q] (hSync : A.IsSynchronizing)
    {r : ℕ} (hr : r + 1 < Fintype.card Q) :
    A.corankGap r ≤ (r + 2).choose 2 := by
  by_cases hZeroGap : A.corankGap r = 0
  · rw [hZeroGap]
    exact Nat.zero_le _
  have hGapPos : 0 < A.corankGap r := Nat.pos_of_ne_zero hZeroGap
  rcases A.exists_word_minCorankLength hSync (Nat.lt_of_succ_lt hr) with
    ⟨baseWord, hBaseLen, hBaseCard⟩
  have hBaseExact : (A.image Finset.univ baseWord).card = Fintype.card Q - r := by
    by_contra hNe
    have hStrict : (A.image Finset.univ baseWord).card + (r + 1) ≤ Fintype.card Q := by omega
    have hNextLe := A.minCorankLength_le_of_card_add_le hStrict
    have hEqAdd := A.minCorankLength_succ_eq_add_corankGap hSync hr
    omega
  obtain ⟨extWord, hLen, hExtCard⟩ :=
    A.exists_compression_le_choose hSync hr _ hBaseExact
  have hGapLeExt : A.corankGap r ≤ extWord.length := by
    have hComb : (A.image Finset.univ (baseWord ++ extWord)).card + (r + 1) ≤ Fintype.card Q := by
      simpa [A.image_append] using hExtCard
    have hNextLe := A.minCorankLength_le_of_card_add_le hComb
    have hEqAdd := A.minCorankLength_succ_eq_add_corankGap hSync hr
    rw [List.length_append, hBaseLen] at hNextLe
    omega
  exact hGapLeExt.trans hLen

/-- Classical Pin–Frankl cubic upper bound `6 * rt(A) ≤ n^3 - n` for every synchronizing DFA. -/
theorem six_mul_resetThreshold_le_cube_sub [Nonempty Q] (hSync : A.IsSynchronizing) :
    6 * A.resetThreshold ≤ (Fintype.card Q) ^ 3 - Fintype.card Q := by
  set n := Fintype.card Q
  have hPos : 1 ≤ n := Fintype.card_pos
  rw [← A.minCorankLength_pred_card_eq_resetThreshold]
  rw [A.minCorankLength_eq_add_sum_corankGap hSync (Nat.zero_le (n - 1)) (by omega)]
  rw [A.minCorankLength_zero, zero_add]
  have hSumLe :
      ∑ r ∈ Finset.Ico 0 (n - 1), A.corankGap r ≤
        ∑ r ∈ Finset.Ico 0 (n - 1), (r + 2).choose 2 := by
    refine Finset.sum_le_sum ?_
    intro r hr
    have hrLt : r < n - 1 := (Finset.mem_Ico.mp hr).2
    exact A.corankGap_le_choose_add_two hSync (by omega)
  have hSixLe :
      6 * ∑ r ∈ Finset.Ico 0 (n - 1), A.corankGap r ≤
        6 * ∑ r ∈ Finset.Ico 0 (n - 1), (r + 2).choose 2 :=
    Nat.mul_le_mul_left 6 hSumLe
  rw [six_mul_sum_choose_add_two (Nat.zero_le (n - 1))] at hSixLe
  have hCubeEq : (n - 1) * (n - 1 + 1) * (n - 1 + 2) - 0 = n ^ 3 - n := by
    rcases Nat.exists_eq_add_of_le' hPos with ⟨predN, hN⟩
    have hSubOne : n - 1 = predN := by omega
    rw [hSubOne, hN]
    have hExpand : (predN + 1) ^ 3 = (predN + 1) + predN * (predN + 1) * (predN + 2) := by ring
    omega
  simpa [hCubeEq] using hSixLe

/-- **Szykuła's avoiding-word lemma**: for any subsets `∅ ⊂ avoidSet ⊂ S ⊆ Q` in a synchronizing
DFA `A`, there exists a word `w` of length `w.length ≤ card Q - avoidSet.card` that either fails
to cover `avoidSet` (`¬ avoidSet ⊆ A.image S w`) or strictly compresses `S`
(`(A.image S w).card < S.card`). -/
lemma exists_avoiding_or_compressing_word (hSync : A.IsSynchronizing) {avoidSet S : Finset Q}
    (hAvoidNonempty : avoidSet.Nonempty) (hStrictSub : avoidSet ⊂ S) :
    ∃ w : List α,
      w.length ≤ Fintype.card Q - avoidSet.card ∧
      (¬ avoidSet ⊆ A.image S w ∨ (A.image S w).card < S.card) := by
  by_contra hNone
  have hAllCover : ∀ w : List α, w.length ≤ Fintype.card Q - avoidSet.card →
      avoidSet ⊆ A.image S w ∧ (A.image S w).card = S.card := by
    intro w hw
    have hNot : ¬ (¬ avoidSet ⊆ A.image S w ∨ (A.image S w).card < S.card) :=
      fun hOr => hNone ⟨w, hw, hOr⟩
    have hCov : avoidSet ⊆ A.image S w := by
      by_contra hNotCov
      exact hNot (Or.inl hNotCov)
    have hNoDrop : ¬ (A.image S w).card < S.card := fun hLt => hNot (Or.inr hLt)
    have hLe := A.card_image_le S w
    exact ⟨hCov, by omega⟩
  have hCardAvoidLtS : avoidSet.card < S.card := Finset.card_lt_card hStrictSub
  have hSLeQ : S.card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ S
  have hAvoidPos : 1 ≤ avoidSet.card := Finset.Nonempty.card_pos hAvoidNonempty
  have hSGeTwo : 2 ≤ S.card := by omega
  set dimBound := Fintype.card Q - avoidSet.card - 1
  have hDimSucc : dimBound + 1 = Fintype.card Q - avoidSet.card := by omega
  let projAndSum : (Q → ℚ) →ₗ[ℚ] (({a : Q // a ∈ avoidSet} → ℚ) × ℚ) :=
    { toFun := fun z => (fun a => z a.val, ∑ q : Q, z q)
      map_add' := fun zL zR => by
        apply Prod.ext
        · ext a; simp
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c z => by
        apply Prod.ext
        · ext a; simp
        · simp [smul_eq_mul, Finset.mul_sum] }
  have hSurj : Function.Surjective projAndSum := by
    rintro ⟨targetOnAvoid, targetSum⟩
    rcases Finset.exists_of_ssubset hStrictSub with ⟨outsidePt, _, hOutsideNotAvoid⟩
    let baseVec : Q → ℚ := fun q =>
      if hMem : q ∈ avoidSet then targetOnAvoid ⟨q, hMem⟩ else 0
    let correction : ℚ := targetSum - ∑ q : Q, baseVec q
    let fullVec : Q → ℚ := fun q =>
      baseVec q + if q = outsidePt then correction else 0
    refine ⟨fullVec, ?_⟩
    apply Prod.ext
    · ext a
      have hNeOut : a.val ≠ outsidePt := fun hEq => hOutsideNotAvoid (hEq ▸ a.property)
      change fullVec a.val = targetOnAvoid a
      simp [fullVec, baseVec, a.property, hNeOut]
    · change (∑ q : Q, fullVec q) = targetSum
      simp only [fullVec, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [correction]
      ring
  have hKerDim : Module.finrank ℚ (LinearMap.ker projAndSum) = dimBound := by
    have hRankNull := LinearMap.finrank_range_add_finrank_ker projAndSum
    rw [LinearMap.range_eq_top.mpr hSurj, finrank_top] at hRankNull
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_coe]
      at hRankNull
    omega
  have hAllWords := A.subspace_stabilization_obstruction S (LinearMap.ker projAndSum) dimBound
    (le_of_eq hKerDim)
    (fun w hw => (hAllCover w (hDimSucc ▸ hw)).2)
    (fun w hw => by
      rcases hAllCover w (hDimSucc ▸ hw) with ⟨hCov, hCardEq⟩
      rw [LinearMap.mem_ker]
      apply Prod.ext
      · ext a
        have haInS : a.val ∈ S := hStrictSub.1 a.property
        have haInImg : a.val ∈ A.image S w := hCov a.property
        change indicatorVec (A.image S w) a.val - indicatorVec S a.val = 0
        simp [indicatorVec, haInS, haInImg]
      · change (∑ q : Q, (indicatorVec (A.image S w) q - indicatorVec S q)) = 0
        have hSumInd : ∀ T : Finset Q, (∑ q : Q, indicatorVec T q) = (T.card : ℚ) := by
          intro T
          simp [indicatorVec, Finset.univ_inter]
        rw [Finset.sum_sub_distrib, hSumInd, hSumInd, hCardEq, sub_self])
  rcases hSync with ⟨resetW, resetTarget, hResetTarget⟩
  have hAtReset := LinearMap.mem_ker.mp (hAllWords resetW)
  rw [map_sub, A.pushMap_indicatorVec_of_reset S resetW hResetTarget] at hAtReset
  have hFstZero := congrArg Prod.fst hAtReset
  by_cases hTargetInAvoid : resetTarget ∈ avoidSet
  · have hAtTarget := congrFun hFstZero ⟨resetTarget, hTargetInAvoid⟩
    have hTargetInS : resetTarget ∈ S := hStrictSub.1 hTargetInAvoid
    change ((if resetTarget = resetTarget then (S.card : ℚ) else 0) -
      indicatorVec S resetTarget) = 0 at hAtTarget
    simp only [↓reduceIte, indicatorVec, hTargetInS] at hAtTarget
    have hTwoLeQ : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hSGeTwo
    linarith
  · rcases hAvoidNonempty with ⟨elem, hElemAvoid⟩
    have hAtElem := congrFun hFstZero ⟨elem, hElemAvoid⟩
    have hElemNe : elem ≠ resetTarget := fun hEq => hTargetInAvoid (hEq ▸ hElemAvoid)
    have hElemInS : elem ∈ S := hStrictSub.1 hElemAvoid
    change ((if elem = resetTarget then (S.card : ℚ) else 0) -
      indicatorVec S elem) = 0 at hAtElem
    simp only [hElemNe, ↓reduceIte, indicatorVec, hElemInS] at hAtElem
    norm_num at hAtElem

end Automaton

end TruthMines.Core.Automata

end
