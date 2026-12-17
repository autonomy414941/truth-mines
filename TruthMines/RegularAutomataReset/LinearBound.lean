import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.RegularAutomataReset.Defs

/-!
# Triangular Coordinate-Cover Rank and Dual-Complement Pullback Escape

For any regular synchronizing automaton `A` (`IsRegularWithBound A ℓ`) and proper non-empty state
subset `T ⊂ Q` of cardinality `k` (`1 ≤ k < n`), either some word `y ∈ W` already satisfies
`|y⁻¹(T)| > k` (length `≤ ℓ`), or every `y ∈ W` satisfies `|y⁻¹(T)| = k`. In the uniform-size
case:

1. Greedy uncovered-coordinate selection produces a triangular chain of indicator vectors in
   `V_T = span_ℚ {1_{y⁻¹(T)} : y ∈ W}` of length `≥ ⌈n / k⌉`, and since `1_Q ∈ V_T`, applying the
   same argument to complementary indicators `1_Q - 1_{y⁻¹(T)} ∈ V_T` yields
   `finrank V_T ≥ max(⌈n / k⌉, ⌈n / (n - k)⌉)`.
2. Pulling back the centered subspace `E_0 = span_ℚ {1_{y⁻¹(T)} - (k / n) 1_Q : y ∈ W}` inside the
   `(n - 1)`-dimensional zero-sum hyperplane `H_0` forces escape from `H_0` within
   `n - finrank V_T + 1` letters, yielding an extending word of length at most
   `n + 1 + ℓ - max(⌈n / k⌉, ⌈n / (n - k)⌉)`.
-/

namespace TruthMines.RegularAutomataReset

open scoped BigOperators
open TruthMines.Core.Automata

/-- Dual-complement preimage rank lower bound `max(⌈n / k⌉, ⌈n / (n - k)⌉)`. -/
def dualRankLower (n k : ℕ) : ℕ :=
  max ((n + k - 1) / k) ((n + (n - k) - 1) / (n - k))

lemma dualRankLower_le (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    dualRankLower n k ≤ n := by
  dsimp [dualRankLower]
  apply max_le
  · have hMul : n + k - 1 < (n + 1) * k := by
      have h1 : (n + 1) * k = n * k + k := by ring
      have h2 : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
      omega
    have hLt : (n + k - 1) / k < n + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hMul
    omega
  · set d := n - k
    have hd : 1 ≤ d := by omega
    have hMul : n + d - 1 < (n + 1) * d := by
      have h1 : (n + 1) * d = n * d + d := by ring
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
      omega
    have hLt : (n + d - 1) / d < n + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hMul
    omega

section TriangularCover

variable {Q : Type*} [DecidableEq Q]

/-- Rational `0/1` indicator vector of a finite state subset `S ⊆ Q`. -/
def indVec (S : Finset Q) : Q → ℚ :=
  fun q => if q ∈ S then 1 else 0

lemma indVec_compl [Fintype Q] (S : Finset Q) :
    indVec (Finset.univ \ S) = (fun _ : Q => (1 : ℚ)) - indVec S := by
  ext q
  by_cases hq : q ∈ S <;> simp [indVec, hq]

/-- Inductive triangularity predicate on `(pivotState, supportSet)` pairs: each pivot belongs to
its own support set, while no later pivot belongs to an earlier support set. -/
def TriangularChain : List (Q × Finset Q) → Prop
  | [] => True
  | head :: tail =>
      head.1 ∈ head.2 ∧ (∀ pair ∈ tail, pair.1 ∉ head.2) ∧ TriangularChain tail

private lemma triangularChain_coeff_eq_zero :
    ∀ (L : List (Q × Finset Q)),
      TriangularChain L →
      ∀ (g : Fin L.length → ℚ),
        (∀ pair ∈ L, (∑ i : Fin L.length, g i * indVec (L.get i).2 pair.1) = 0) →
        ∀ i : Fin L.length, g i = 0
  | [], _, _, _, i => Fin.elim0 i
  | head :: tail, hTri, g, hZero, i => by
      rcases hTri with ⟨hHeadMem, hTailDisj, hTailTri⟩
      have hTailZero :
          ∀ pair ∈ tail,
            (∑ j : Fin tail.length, g j.succ * indVec (tail.get j).2 pair.1) = 0 := by
        intro pair hPairMem
        have hAt := hZero pair (List.mem_cons_of_mem head hPairMem)
        change (∑ i : Fin (tail.length + 1),
          g i * indVec ((head :: tail).get i).2 pair.1) = 0 at hAt
        rw [Fin.sum_univ_succ] at hAt
        have hNotIn : pair.1 ∉ head.2 := hTailDisj pair hPairMem
        have hHeadZero : indVec head.2 pair.1 = 0 := by simp [indVec, hNotIn]
        simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ] at hAt
        rw [hHeadZero, mul_zero, zero_add] at hAt
        simpa only [List.get_eq_getElem] using hAt
      have hSuccZero : ∀ j : Fin tail.length, g j.succ = 0 :=
        triangularChain_coeff_eq_zero tail hTailTri (fun j => g j.succ) hTailZero
      have hZeroAtHead := hZero head List.mem_cons_self
      change (∑ i : Fin (tail.length + 1),
        g i * indVec ((head :: tail).get i).2 head.1) = 0 at hZeroAtHead
      rw [Fin.sum_univ_succ] at hZeroAtHead
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ] at hZeroAtHead
      have hTailSumZero :
          (∑ j : Fin tail.length, g j.succ * indVec tail[j.val].2 head.1) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hSuccZero j, zero_mul]
      have hHeadOne : indVec head.2 head.1 = 1 := by simp [indVec, hHeadMem]
      rw [hTailSumZero, add_zero, hHeadOne, mul_one] at hZeroAtHead
      refine Fin.cases ?_ ?_ i
      · exact hZeroAtHead
      · exact hSuccZero

lemma triangularChain_linearIndependent {L : List (Q × Finset Q)} (hTri : TriangularChain L) :
    LinearIndependent ℚ (fun i : Fin L.length => indVec (L.get i).2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hSum
  apply triangularChain_coeff_eq_zero L hTri g
  intro pair _
  have hAt := congrFun hSum pair.1
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hAt

lemma triangularChain_length_le_finrank [Fintype Q] {V : Submodule ℚ (Q → ℚ)}
    {L : List (Q × Finset Q)} (hTri : TriangularChain L)
    (hMem : ∀ pair ∈ L, indVec pair.2 ∈ V) :
    L.length ≤ Module.finrank ℚ V := by
  let lifted : Fin L.length → V :=
    fun i => ⟨indVec (L.get i).2, hMem (L.get i) (List.get_mem L i)⟩
  have hComp :
      (V.subtype ∘ lifted) = (fun i : Fin L.length => indVec (L.get i).2) := rfl
  have hLinInd : LinearIndependent ℚ lifted := by
    apply LinearIndependent.of_comp V.subtype
    rw [hComp]
    exact triangularChain_linearIndependent hTri
  simpa [Fintype.card_fin] using hLinInd.fintype_card_le_finrank

private lemma exists_triangularChain_for_finset {k : ℕ} {P : Finset Q → Prop}
    (hSize : ∀ S : Finset Q, P S → S.card ≤ k) :
    ∀ (m : ℕ) (U : Finset Q),
      U.card = m →
      (∀ q ∈ U, ∃ S : Finset Q, P S ∧ q ∈ S) →
      ∃ L : List (Q × Finset Q),
        TriangularChain L ∧
        (∀ pair ∈ L, pair.1 ∈ U ∧ P pair.2) ∧
        U.card ≤ k * L.length := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih U hCard hCov
  by_cases hEmpty : U = ∅
  · subst hEmpty
    exact ⟨[], trivial, by simp, by simp⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hEmpty with ⟨p, hpU⟩
    rcases hCov p hpU with ⟨S, hPS, hpS⟩
    let U' : Finset Q := U \ S
    have hSub : U' ⊆ U := Finset.sdiff_subset
    have hpNotIn : p ∉ U' := by simp [U', hpS]
    have hCardLt : U'.card < m := by
      rw [← hCard]
      exact Finset.card_lt_card ( Finset.ssubset_iff_subset_ne.mpr
        ⟨hSub, fun hEq => hpNotIn (hEq ▸ hpU)⟩ )
    have hCov' : ∀ q ∈ U', ∃ S' : Finset Q, P S' ∧ q ∈ S' :=
      fun q hq => hCov q (hSub hq)
    rcases ih U'.card hCardLt U' rfl hCov' with ⟨tail, hTailTri, hTailProps, hTailBound⟩
    refine ⟨(p, S) :: tail, ?_, ?_, ?_⟩
    · refine ⟨hpS, ?_, hTailTri⟩
      intro pair hPairMem
      have hInU' : pair.1 ∈ U' := (hTailProps pair hPairMem).1
      exact (Finset.mem_sdiff.mp hInU').2
    · intro pair hPairMem
      rcases List.mem_cons.mp hPairMem with rfl | hTailMem
      · exact ⟨hpU, hPS⟩
      · exact ⟨hSub (hTailProps pair hTailMem).1, (hTailProps pair hTailMem).2⟩
    · have hUnion : U ⊆ S ∪ U' := by
        intro q hq
        by_cases hqS : q ∈ S
        · exact Finset.mem_union_left U' hqS
        · exact Finset.mem_union_right S (Finset.mem_sdiff.mpr ⟨hq, hqS⟩)
      have hCardLeUnion : U.card ≤ S.card + U'.card :=
        (Finset.card_le_card hUnion).trans (Finset.card_union_le S U')
      have hSCard : S.card ≤ k := hSize S hPS
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- **Triangular coordinate-cover dimension lemma**: if a family of subsets `P` each of size at
most `k` (`1 ≤ k`) covers every state in `Q` and has all its indicators in `V`, then
`⌈|Q| / k⌉ ≤ finrank V`. -/
lemma ceilDiv_le_finrank_of_cover [Fintype Q] {k : ℕ} (hk : 1 ≤ k)
    {P : Finset Q → Prop} {V : Submodule ℚ (Q → ℚ)}
    (hSize : ∀ S : Finset Q, P S → S.card ≤ k)
    (hCov : ∀ q : Q, ∃ S : Finset Q, P S ∧ q ∈ S)
    (hInV : ∀ S : Finset Q, P S → indVec S ∈ V) :
    (Fintype.card Q + k - 1) / k ≤ Module.finrank ℚ V := by
  rcases exists_triangularChain_for_finset hSize (Fintype.card Q) Finset.univ
      Finset.card_univ (fun q _ => hCov q) with ⟨L, hTri, hProps, hCardLe⟩
  rw [Finset.card_univ] at hCardLe
  have hLenLe : L.length ≤ Module.finrank ℚ V :=
    triangularChain_length_le_finrank hTri (fun pair hMem => hInV pair.2 (hProps pair hMem).2)
  have hDivLt : (Fintype.card Q + k - 1) / k < L.length + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hExpand : (L.length + 1) * k = k * L.length + k := by ring
    omega
  omega

end TriangularCover

section PullbackEscape

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Linear pullback operator `(M_w f)(q) = f(A.eval q w)` on rational functions `Q → ℚ`. -/
def pullMap (A : Automaton Q α) (w : List α) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun f q := f (A.eval q w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp]
lemma pullMap_nil (A : Automaton Q α) (f : Q → ℚ) :
    pullMap A [] f = f := rfl

omit [Fintype Q] [DecidableEq Q] in
lemma pullMap_append (A : Automaton Q α) (x y : List α) (f : Q → ℚ) :
    pullMap A (x ++ y) f = pullMap A x (pullMap A y f) := by
  ext q
  simp [pullMap, Automaton.eval_append]

lemma pullMap_indVec (A : Automaton Q α) (w : List α) (S : Finset Q) :
    pullMap A w (indVec S) = indVec (A.preimage S w) := by
  ext q
  simp [pullMap, indVec, Automaton.mem_preimage]

omit [Fintype Q] [DecidableEq Q] in
@[simp]
lemma pullMap_const (A : Automaton Q α) (w : List α) (c : ℚ) :
    pullMap A w (fun _ : Q => c) = (fun _ : Q => c) := rfl

/-- Coordinate-sum functional `f ↦ ∑ q, f q` on `Q → ℚ`. -/
def sumFunctional : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ q : Q, f q
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [smul_eq_mul, Finset.mul_sum]

/-- The `(n - 1)`-dimensional zero-sum hyperplane `{f : Q → ℚ | ∑ q, f q = 0}`. -/
def zeroSumSub : Submodule ℚ (Q → ℚ) :=
  LinearMap.ker (sumFunctional (Q := Q))

omit [DecidableEq Q] in
lemma mem_zeroSumSub_iff {f : Q → ℚ} :
    f ∈ zeroSumSub (Q := Q) ↔ ∑ q : Q, f q = 0 := Iff.rfl

lemma finrank_zeroSumSub [Nonempty Q] :
    Module.finrank ℚ (zeroSumSub (Q := Q)) = Fintype.card Q - 1 := by
  have hRankNull := LinearMap.finrank_range_add_finrank_ker (sumFunctional (Q := Q))
  have hRangeTop : LinearMap.range (sumFunctional (Q := Q)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    rcases ‹Nonempty Q› with ⟨q₀⟩
    refine ⟨fun q => if q = q₀ then c else 0, ?_⟩
    change (∑ q : Q, if q = q₀ then c else 0) = c
    simp
  rw [hRangeTop, finrank_top, Module.finrank_self, Module.finrank_pi] at hRankNull
  change 1 + Module.finrank ℚ (zeroSumSub (Q := Q)) = Fintype.card Q at hRankNull
  omega

/-- Subspace of `Q → ℚ` spanned by `W`-preimage indicators `1_{y⁻¹(T)}` (`y ∈ W`). -/
def preimageSpan (A : Automaton Q α) (W : Finset (List α)) (T : Finset Q) :
    Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {v : Q → ℚ | ∃ y ∈ W, v = indVec (A.preimage T y)}

lemma dualRankLower_le_finrank_preimageSpan [Nonempty Q] {A : Automaton Q α}
    {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m)
    {T : Finset Q} (hkPos : 1 ≤ T.card) (hkLt : T.card < Fintype.card Q)
    (hUnif : ∀ y ∈ W, (A.preimage T y).card = T.card) :
    dualRankLower (Fintype.card Q) T.card ≤
      Module.finrank ℚ (preimageSpan A W T) := by
  set n := Fintype.card Q
  set k := T.card
  let V := preimageSpan A W T
  have hSumVec :
      (∑ y ∈ W, indVec (A.preimage T y)) = fun _ : Q => ((m * k : ℕ) : ℚ) := by
    ext q
    simp only [Finset.sum_apply, indVec]
    have hCard := hCol.card_filter_mem_preimage T q
    have hNat :
        (∑ y ∈ W, if q ∈ A.preimage T y then (1 : ℚ) else 0) =
          ((W.filter (fun y => q ∈ A.preimage T y)).card : ℚ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hNat, hCard]
  have hSumMem : (∑ y ∈ W, indVec (A.preimage T y)) ∈ V := by
    apply Submodule.sum_mem
    intro y hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hConstOneMem : (fun _ : Q => (1 : ℚ)) ∈ V := by
    have hMkPos : (0 : ℚ) < ((m * k : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos hCol.1 hkPos
    have hScaled := V.smul_mem (((m * k : ℕ) : ℚ)⁻¹) hSumMem
    rw [hSumVec] at hScaled
    have hEq : (((m * k : ℕ) : ℚ)⁻¹) • (fun _ : Q => ((m * k : ℕ) : ℚ)) =
        (fun _ : Q => (1 : ℚ)) := by
      ext q
      change (((m * k : ℕ) : ℚ)⁻¹) * ((m * k : ℕ) : ℚ) = 1
      exact inv_mul_cancel₀ (ne_of_gt hMkPos)
    rwa [hEq] at hScaled
  have hPrimary :
      (n + k - 1) / k ≤ Module.finrank ℚ V := by
    refine ceilDiv_le_finrank_of_cover hkPos
      (P := fun S => ∃ y ∈ W, S = A.preimage T y) ?_ ?_ ?_
    · rintro S ⟨y, hy, rfl⟩
      exact le_of_eq (hUnif y hy)
    · intro q
      have hPos : 0 < (W.filter (fun y => q ∈ A.preimage T y)).card := by
        rw [hCol.card_filter_mem_preimage T q]
        exact Nat.mul_pos hCol.1 hkPos
      rcases Finset.card_pos.mp hPos with ⟨y, hy⟩
      rcases Finset.mem_filter.mp hy with ⟨hyW, hqMem⟩
      exact ⟨A.preimage T y, ⟨y, hyW, rfl⟩, hqMem⟩
    · rintro S ⟨y, hy, rfl⟩
      exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hCompl :
      (n + (n - k) - 1) / (n - k) ≤ Module.finrank ℚ V := by
    have hComplPos : 1 ≤ n - k := by omega
    refine ceilDiv_le_finrank_of_cover hComplPos
      (P := fun S => ∃ y ∈ W, S = Finset.univ \ A.preimage T y) ?_ ?_ ?_
    · rintro S ⟨y, hy, rfl⟩
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hUnif y hy]
    · intro q
      have hPos : 0 < (W.filter (fun y => q ∉ A.preimage T y)).card := by
        rw [hCol.card_filter_notMem_preimage T q]
        exact Nat.mul_pos hCol.1 hComplPos
      rcases Finset.card_pos.mp hPos with ⟨y, hy⟩
      rcases Finset.mem_filter.mp hy with ⟨hyW, hqNotMem⟩
      exact ⟨Finset.univ \ A.preimage T y, ⟨y, hyW, rfl⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqNotMem⟩⟩
    · rintro S ⟨y, hy, rfl⟩
      rw [indVec_compl]
      exact V.sub_mem hConstOneMem (Submodule.subset_span ⟨y, hy, rfl⟩)
  exact max_le hPrimary hCompl

/-- **Dual-complement subset extension theorem**: in any synchronizing automaton `A` admitting a
regular word collection of maximum word length `ℓ`, every proper non-empty subset `T ⊂ Q` of
cardinality `k` (`1 ≤ k < |Q|`) admits a word `v` of length at most
`|Q| + 1 + ℓ - dualRankLower |Q| k` with `k < |A.preimage T v|`. -/
theorem exists_extending_word_of_isRegularWithBound [Nonempty Q] {A : Automaton Q α}
    {ℓ : ℕ} (hReg : IsRegularWithBound A ℓ) (hSync : A.IsSynchronizing)
    {T : Finset Q} (hkPos : 1 ≤ T.card) (hkLt : T.card < Fintype.card Q) :
    ∃ v : List α,
      v.length ≤ Fintype.card Q + 1 + ℓ - dualRankLower (Fintype.card Q) T.card ∧
      T.card < (A.preimage T v).card := by
  set n := Fintype.card Q
  set k := T.card
  rcases hReg with ⟨W, m, hWLen, hCol⟩
  have hRankLeN : dualRankLower n k ≤ n := dualRankLower_le n k hkPos hkLt
  by_cases hNonUnif : ∃ y₀ ∈ W, (A.preimage T y₀).card ≠ k
  · rcases hNonUnif with ⟨y₀, hy₀W, hNe⟩
    have hNeAppend : (A.preimage T ([] ++ y₀)).card ≠ k := by simpa using hNe
    rcases hCol.exists_card_lt_preimage_append_of_ne hy₀W hNeAppend with ⟨y, hyW, hGt⟩
    refine ⟨y, ?_, by simpa using hGt⟩
    have hyLe : y.length ≤ ℓ := hWLen y hyW
    omega
  · push Not at hNonUnif
    let V := preimageSpan A W T
    have hDimVGe : dualRankLower n k ≤ Module.finrank ℚ V :=
      dualRankLower_le_finrank_preimageSpan hCol hkPos hkLt hNonUnif
    have hDimVLeN : Module.finrank ℚ V ≤ n := by
      simpa [Module.finrank_pi] using (Submodule.finrank_le V)
    let cMean : ℚ := (k : ℚ) / (n : ℚ)
    let centered : List α → (Q → ℚ) :=
      fun y => indVec (A.preimage T y) - (fun _ : Q => cMean)
    let genSet : ℕ → Set (Q → ℚ) := fun t =>
      {f | ∃ x : List α, x.length ≤ t ∧ ∃ y ∈ W, f = pullMap A x (centered y)}
    let chain : ℕ → Submodule ℚ (Q → ℚ) := fun t => Submodule.span ℚ (genSet t)
    have hChainMono : ∀ t : ℕ, chain t ≤ chain (t + 1) := by
      intro t
      apply Submodule.span_mono
      rintro _ ⟨x, hxLen, y, hyW, rfl⟩
      exact ⟨x, Nat.le_succ_of_le hxLen, y, hyW, rfl⟩
    have hZeroLeChain : ∀ t : ℕ, chain 0 ≤ chain t := by
      intro t
      induction t with
      | zero => exact le_rfl
      | succ prev ih => exact ih.trans (hChainMono prev)
    have hFinrankVLe : Module.finrank ℚ V ≤ Module.finrank ℚ (chain 0) + 1 := by
      let oneSub : Submodule ℚ (Q → ℚ) := Submodule.span ℚ {(fun _ : Q => (1 : ℚ))}
      have hVSub : V ≤ chain 0 ⊔ oneSub := by
        dsimp only [V, preimageSpan]
        rw [Submodule.span_le]
        rintro _ ⟨y, hyW, rfl⟩
        have hGenMem : centered y ∈ chain 0 :=
          Submodule.subset_span ⟨[], le_rfl, y, hyW, rfl⟩
        have hOneMem : cMean • (fun _ : Q => (1 : ℚ)) ∈ oneSub :=
          oneSub.smul_mem cMean (Submodule.subset_span rfl)
        have hSumEq :
            centered y + cMean • (fun _ : Q => (1 : ℚ)) = indVec (A.preimage T y) := by
          ext q
          simp [centered, smul_eq_mul]
        rw [← hSumEq]
        exact Submodule.add_mem_sup hGenMem hOneMem
      let supSub : Submodule ℚ (Q → ℚ) := chain 0 ⊔ oneSub
      have hSupLe : Module.finrank ℚ V ≤ Module.finrank ℚ supSub :=
        Submodule.finrank_mono hVSub
      have hSupEq :
          Module.finrank ℚ supSub + Module.finrank ℚ ↥(chain 0 ⊓ oneSub) =
            Module.finrank ℚ (chain 0) + Module.finrank ℚ oneSub :=
        Submodule.finrank_sup_add_finrank_inf_eq (chain 0) oneSub
      let fOne : ℚ →ₗ[ℚ] (Q → ℚ) :=
        { toFun := fun c _ => c
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hOneLeRange : oneSub ≤ LinearMap.range fOne := by
        dsimp only [oneSub]
        rw [Submodule.span_le]
        rintro _ rfl
        exact ⟨1, rfl⟩
      have hOneRangeLe : Module.finrank ℚ (LinearMap.range fOne) ≤ 1 := by
        have hRN := LinearMap.finrank_range_add_finrank_ker fOne
        rw [Module.finrank_self] at hRN
        omega
      have hOneRank : Module.finrank ℚ oneSub ≤ 1 :=
        (Submodule.finrank_mono hOneLeRange).trans hOneRangeLe
      omega
    have hEscapeExists :
        ∃ (w : List α) (y₀ : List α), y₀ ∈ W ∧ pullMap A w (centered y₀) ∉ zeroSumSub := by
      have hWPos : 0 < W.card := by
        rw [hCol.card_eq_mul_card]
        exact Nat.mul_pos hCol.1 (by omega)
      rcases Finset.card_pos.mp hWPos with ⟨y₀, hy₀W⟩
      have hPrePos : 0 < (A.preimage T y₀).card := by
        rw [hNonUnif y₀ hy₀W]
        omega
      rcases Finset.card_pos.mp hPrePos with ⟨qIn, hqIn⟩
      rcases hSync with ⟨wSync, target, hTarget⟩
      rcases hCol.isStronglyConnected target qIn with ⟨wReach, hReach⟩
      refine ⟨wSync ++ wReach, y₀, hy₀W, ?_⟩
      rw [mem_zeroSumSub_iff]
      have hAllToQIn : ∀ q : Q, A.eval q (wSync ++ wReach) = qIn := by
        intro q
        rw [Automaton.eval_append, hTarget q, hReach]
      have hInInd : indVec (A.preimage T y₀) qIn = 1 := by simp [indVec, hqIn]
      have hPointwise :
          pullMap A (wSync ++ wReach) (centered y₀) = fun _ : Q => 1 - cMean := by
        ext q
        change indVec (A.preimage T y₀) (A.eval q (wSync ++ wReach)) - cMean = 1 - cMean
        rw [hAllToQIn q, hInInd]
      rw [hPointwise, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnPosQ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      dsimp [cMean]
      intro hZero
      have hEq : (n : ℚ) * (1 - (k : ℚ) / (n : ℚ)) = (n : ℚ) - (k : ℚ) := by
        field_simp [hnPosQ]
      rw [hEq] at hZero
      have hNatEq : n = k := by
        have hCastEq : (n : ℚ) = (k : ℚ) := sub_eq_zero.mp hZero
        exact_mod_cast hCastEq
      omega
    let budget : ℕ := n - Module.finrank ℚ V
    have hNotSub : ¬ (chain (budget + 1) ≤ zeroSumSub) := by
      intro hSubZero
      by_cases hHasStable : ∃ s ≤ budget, chain (s + 1) = chain s
      · rcases hHasStable with ⟨s, hsLe, hsEq⟩
        have hPullLetter :
            ∀ (sym : α) (f : Q → ℚ), f ∈ chain s → pullMap A [sym] f ∈ chain s := by
          intro sym f hf
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
          · rintro _ ⟨x, hxLen, y, hyW, rfl⟩
            rw [← pullMap_append]
            rw [← hsEq]
            refine Submodule.subset_span ⟨[sym] ++ x, ?_, y, hyW, rfl⟩
            simp only [List.length_append, List.length_singleton]
            omega
          · simp
          · intro f₁ f₂ _ _ hf₁ hf₂
            rw [map_add]
            exact (chain s).add_mem hf₁ hf₂
          · intro c f₁ _ hf₁
            rw [map_smul]
            exact (chain s).smul_mem c hf₁
        have hPullWord :
            ∀ (w : List α) (f : Q → ℚ), f ∈ chain s → pullMap A w f ∈ chain s := by
          intro w
          induction w with
          | nil => intro f hf; simpa using hf
          | cons sym rest ih =>
              intro f hf
              change pullMap A ([sym] ++ rest) f ∈ chain s
              rw [pullMap_append]
              exact hPullLetter sym _ (ih f hf)
        have hMonoToBudget : ∀ j : ℕ, s ≤ j → chain s ≤ chain j := by
          intro j hj
          induction j with
          | zero =>
              have hsZ : s = 0 := Nat.eq_zero_of_le_zero hj
              subst hsZ
              exact le_rfl
          | succ prev ih =>
              rcases eq_or_lt_of_le hj with rfl | hLt
              · exact le_rfl
              · exact (ih (Nat.le_of_lt_succ hLt)).trans (hChainMono prev)
        have hsLeZero : chain s ≤ zeroSumSub :=
          (hMonoToBudget (budget + 1) (by omega)).trans hSubZero
        rcases hEscapeExists with ⟨wEsc, y₀, hy₀W, hNotInZero⟩
        have hInitInS : centered y₀ ∈ chain s :=
          hZeroLeChain s (Submodule.subset_span ⟨[], le_rfl, y₀, hy₀W, rfl⟩)
        exact hNotInZero (hsLeZero (hPullWord wEsc _ hInitInS))
      · push Not at hHasStable
        have hGrowth :
            ∀ j ≤ budget + 1, Module.finrank ℚ (chain 0) + j ≤ Module.finrank ℚ (chain j) := by
          intro j
          induction j with
          | zero => intro _; omega
          | succ prev ih =>
              intro hSuccLe
              have hNe : chain (prev + 1) ≠ chain prev := hHasStable prev (by omega)
              have hStrict : chain prev < chain (prev + 1) :=
                lt_of_le_of_ne (hChainMono prev) hNe.symm
              have hRankLt :
                  Module.finrank ℚ (chain prev) < Module.finrank ℚ (chain (prev + 1)) :=
                Submodule.finrank_lt_finrank_of_lt hStrict
              have hPrev := ih (by omega)
              omega
        have hAtTop := hGrowth (budget + 1) le_rfl
        have hTopLeZero : Module.finrank ℚ (chain (budget + 1)) ≤ n - 1 := by
          rw [← finrank_zeroSumSub (Q := Q)]
          exact Submodule.finrank_mono hSubZero
        have hBudgetDef : budget = n - Module.finrank ℚ V := rfl
        have hn2 : 2 ≤ n := by omega
        omega
    have hGenNotSub : ¬ (genSet (budget + 1) ⊆ (zeroSumSub (Q := Q) : Set (Q → ℚ))) := by
      intro hGenSub
      exact hNotSub (Submodule.span_le.mpr hGenSub)
    rcases Set.not_subset.mp hGenNotSub with ⟨_, ⟨x, hxLen, y₀, hy₀W, rfl⟩, hNotMemZero⟩
    have hCardNe : (A.preimage T (x ++ y₀)).card ≠ k := by
      intro hCardEq
      apply hNotMemZero
      rw [SetLike.mem_coe, mem_zeroSumSub_iff]
      have hPullCentered :
          pullMap A x (centered y₀) =
            indVec (A.preimage T (x ++ y₀)) - (fun _ : Q => cMean) := by
        simp [centered, map_sub, pullMap_indVec, Automaton.preimage_append]
      rw [hPullCentered]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hIndSum :
          (∑ q : Q, indVec (A.preimage T (x ++ y₀)) q) =
            ((A.preimage T (x ++ y₀)).card : ℚ) := by
        simp only [indVec, Finset.sum_boole]
        congr 2
        ext q
        simp
      rw [hIndSum, hCardEq]
      have hnNeZ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      dsimp [cMean]
      field_simp [hnNeZ]
      ring
    rcases hCol.exists_card_lt_preimage_append_of_ne hy₀W hCardNe with ⟨yPlus, hyPlusW, hGt⟩
    refine ⟨x ++ yPlus, ?_, hGt⟩
    have hyPlusLe : yPlus.length ≤ ℓ := hWLen yPlus hyPlusW
    rw [List.length_append]
    dsimp [budget] at hxLen
    omega

end PullbackEscape

end TruthMines.RegularAutomataReset
