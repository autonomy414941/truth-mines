import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.CoincidingCyclesReset.CoincidingCycles

/-!
# Quadratic Reset Bound in the Circular Coinciding-Cycles Regime

When a coinciding-cycle subalphabet contains a full-support cycle `a` (`|movedSet A a| = |Q|`),
the automaton is circular. Combining codimension-two hyperplane variation detection (`|u| ≤ n - 1`)
with cyclic shift averaging over `a^0, …, a^{n - 1}` yields `(2 n - 2)`-extensibility of every
proper non-empty subset and hence `rt(A) ≤ 1 + (n - 2)(2 n - 2) = 2 n^2 - 6 n + 5` for all `n ≥ 2`.
-/

namespace TruthMines.CoincidingCyclesReset

open scoped BigOperators
open Finset Module TruthMines.CernyCubicResetBound

section CircularBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Pushforward linear operator on rational state distributions along a word `w`. -/
def pushVec (A : Automaton Q α) (w : List α) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun f y := ∑ x ∈ Finset.univ.filter (fun x => A.eval x w = y), f x
  map_add' f g := by
    ext y; simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext y; simp [Finset.mul_sum]

@[simp]
lemma pushVec_nil (A : Automaton Q α) (f : Q → ℚ) :
    pushVec A [] f = f := by
  ext y
  change ∑ x ∈ Finset.univ.filter (fun x => x = y), f x = f y
  rw [Finset.sum_filter, Finset.sum_ite_eq']
  simp

lemma pushVec_append (A : Automaton Q α) (u v : List α) (f : Q → ℚ) :
    pushVec A (u ++ v) f = pushVec A v (pushVec A u f) := by
  ext z
  dsimp [pushVec]
  simp only [Automaton.eval_append]
  have hFiber :
      ∑ y ∈ Finset.univ.filter (fun y => A.eval y v = z),
        ∑ x ∈ Finset.univ.filter (fun x => A.eval x u = y), f x =
      ∑ x ∈ Finset.univ.filter (fun x => A.eval (A.eval x u) v = z), f x := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp
    · intro y₁ _ y₂ _ hne s hs₁ hs₂ x hx
      have h1 : A.eval x u = y₁ := (Finset.mem_filter.mp (hs₁ hx)).2
      have h2 : A.eval x u = y₂ := (Finset.mem_filter.mp (hs₂ hx)).2
      exact False.elim (hne (h1.symm.trans h2))
  exact hFiber.symm

lemma sum_univ_pushVec (A : Automaton Q α) (w : List α) (f : Q → ℚ) :
    ∑ y : Q, pushVec A w f y = ∑ x : Q, f x := by
  dsimp [pushVec]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp
  · intro y₁ _ y₂ _ hne s hs₁ hs₂ x hx
    have h1 : A.eval x w = y₁ := (Finset.mem_filter.mp (hs₁ hx)).2
    have h2 : A.eval x w = y₂ := (Finset.mem_filter.mp (hs₂ hx)).2
    exact False.elim (hne (h1.symm.trans h2))

lemma sum_set_pushVec_ones (A : Automaton Q α) (F : Finset Q) (w : List α) :
    ∑ y ∈ F, pushVec A w (fun _ => (1 : ℚ)) y = ((A.preimage F w).card : ℚ) := by
  dsimp [pushVec]
  rw [← Finset.sum_biUnion]
  · have hEq :
        F.biUnion (fun y => Finset.univ.filter (fun x => A.eval x w = y)) = A.preimage F w := by
      ext x; simp [Automaton.preimage]
    rw [hEq]
    simp
  · intro y₁ _ y₂ _ hne s hs₁ hs₂ x hx
    have h1 : A.eval x w = y₁ := (Finset.mem_filter.mp (hs₁ hx)).2
    have h2 : A.eval x w = y₂ := (Finset.mem_filter.mp (hs₂ hx)).2
    exact False.elim (hne (h1.symm.trans h2))

/-- Span of uniform-distribution pushforward differences of length at most `k`. -/
private noncomputable def variations (A : Automaton Q α) (k : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ
    {z | ∃ w : List α, w.length ≤ k ∧ z = pushVec A w (fun _ => 1) - (fun _ => 1)}

private lemma variation_mem (A : Automaton Q α) {k : ℕ} (w : List α) (hw : w.length ≤ k) :
    pushVec A w (fun _ => 1) - (fun _ => 1) ∈ variations A k :=
  Submodule.subset_span ⟨w, hw, rfl⟩

private lemma variations_mono (A : Automaton Q α) : Monotone (variations A) := by
  intro i j hij
  apply Submodule.span_mono
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hij, rfl⟩

private lemma orbit_growth (A : Automaton Q α) (k : ℕ) (u : List α)
    (hu : pushVec A u (fun _ => 1) - (fun _ => 1) ∉ variations A k) :
    k ≤ finrank ℚ (variations A k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hm := variations_mono A (Nat.le_succ k)
      have hne : variations A k ≠ variations A (k + 1) := by
        intro he
        apply hu
        rw [← he]
        let ones : Q → ℚ := fun _ => 1
        have hstep (a : α) (z : Q → ℚ) (hz : z ∈ variations A k) :
            pushVec A [a] z ∈ variations A (k + 1) := by
          induction hz using Submodule.span_induction with
          | mem z hz =>
              rcases hz with ⟨w, hw, rfl⟩
              rw [map_sub, ← pushVec_append, ← sub_sub_sub_cancel_right _ _ ones]
              exact sub_mem
                (variation_mem A (w ++ [a]) (by simpa using hw))
                (variation_mem A [a] (by simp))
          | zero => simp
          | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
          | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
        clear ih hu
        induction u using List.reverseRecOn with
        | nil => simp
        | append_singleton w a hw =>
            rw [he, pushVec_append]
            have h := add_mem (hstep a _ hw) (variation_mem A [a] (by simp))
            rwa [map_sub, sub_add_sub_cancel] at h
      exact (ih (fun h => hu (hm h))).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hm hne))

private def totLinear : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun z := ∑ y : Q, z y
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

private def setLinear (F : Finset Q) : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun z := ∑ y ∈ F, z y
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

private lemma finrank_ker_tot_inf_set_le (F : Finset Q)
    (hPos : 1 ≤ F.card) (hLt : F.card < Fintype.card Q) :
    finrank ℚ (LinearMap.ker (totLinear (Q := Q)) ⊓ LinearMap.ker (setLinear F) :
      Submodule ℚ (Q → ℚ)) ≤ Fintype.card Q - 2 := by
  rcases Finset.card_pos.mp (by omega : 0 < F.card) with ⟨y₁, hy₁⟩
  have hComplNonempty : (Finset.univ \ F).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    have hCardGe := Finset.card_le_card hEmpty
    rw [Finset.card_univ] at hCardGe
    omega
  rcases hComplNonempty with ⟨y₂, hy₂Compl⟩
  have hy₂NotF : y₂ ∉ F := (Finset.mem_sdiff.mp hy₂Compl).2
  let K₁ : Submodule ℚ (Q → ℚ) := LinearMap.ker totLinear
  let K₂ : Submodule ℚ (Q → ℚ) := K₁ ⊓ LinearMap.ker (setLinear F)
  have hK₁LtTop : K₁ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro hTop
    have hMem : Pi.single y₁ (1 : ℚ) ∈ K₁ := hTop ▸ Submodule.mem_top
    have hZero : totLinear (Pi.single y₁ (1 : ℚ)) = 0 := hMem
    dsimp [totLinear] at hZero
    simp at hZero
  have hK₂LtK₁ : K₂ < K₁ := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hEq
    let v : Q → ℚ := Pi.single y₁ (1 : ℚ) - Pi.single y₂ (1 : ℚ)
    have hvK₁ : v ∈ K₁ := by
      change totLinear v = 0
      dsimp [totLinear, v]
      simp [Finset.sum_sub_distrib]
    have hvK₂ : v ∈ K₂ := hEq ▸ hvK₁
    have hvSet : setLinear F v = 0 := hvK₂.2
    dsimp [setLinear, v] at hvSet
    simp [Finset.sum_sub_distrib, hy₁, hy₂NotF] at hvSet
  have hDimTop : finrank ℚ (⊤ : Submodule ℚ (Q → ℚ)) = Fintype.card Q := by
    rw [finrank_top, Module.finrank_pi]
  have hLt1 : finrank ℚ K₁ < Fintype.card Q := by
    rw [← hDimTop]
    exact Submodule.finrank_lt_finrank_of_lt hK₁LtTop
  have hLt2 : finrank ℚ K₂ < finrank ℚ K₁ :=
    Submodule.finrank_lt_finrank_of_lt hK₂LtK₁
  change finrank ℚ K₂ ≤ Fintype.card Q - 2
  omega

/-- Every proper non-empty subset `F` of a synchronizing `n`-state automaton admits a word `u`
of length at most `n - 1` changing `|A.preimage F u|`. -/
lemma exists_short_preimage_card_ne (A : Automaton Q α) (hSync : A.IsSynchronizing)
    {F : Finset Q} (hPos : 1 ≤ F.card) (hLt : F.card < Fintype.card Q) :
    ∃ u : List α, u.length ≤ Fintype.card Q - 1 ∧ (A.preimage F u).card ≠ F.card := by
  by_contra hAll
  have hEqAll : ∀ u : List α, u.length ≤ Fintype.card Q - 1 → (A.preimage F u).card = F.card := by
    intro u hu
    by_contra hNe
    exact hAll ⟨u, hu, hNe⟩
  let K : Submodule ℚ (Q → ℚ) := LinearMap.ker totLinear ⊓ LinearMap.ker (setLinear F)
  have hVarSub : variations A (Fintype.card Q - 1) ≤ K := by
    rw [variations, Submodule.span_le]
    rintro z ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · change totLinear (pushVec A w (fun _ => 1) - (fun _ => 1)) = 0
      rw [map_sub, sub_eq_zero]
      exact sum_univ_pushVec A w (fun _ => 1)
    · change setLinear F (pushVec A w (fun _ => 1) - (fun _ => 1)) = 0
      dsimp [setLinear]
      rw [Finset.sum_sub_distrib, sum_set_pushVec_ones, hEqAll w hw]
      simp
  rcases hSync with ⟨wSync, target, hTarget⟩
  have hNotMemK : pushVec A wSync (fun _ => 1) - (fun _ => 1) ∉ K := by
    intro hInK
    have hSetZero : setLinear F (pushVec A wSync (fun _ => 1) - (fun _ => 1)) = 0 := hInK.2
    dsimp [setLinear] at hSetZero
    rw [Finset.sum_sub_distrib, sum_set_pushVec_ones] at hSetZero
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sub_eq_zero] at hSetZero
    have hCardEq : (A.preimage F wSync).card = F.card := by exact_mod_cast hSetZero
    by_cases hT : target ∈ F
    · have hPreUniv : A.preimage F wSync = Finset.univ := by
        ext x; simp [Automaton.preimage, hTarget x, hT]
      rw [hPreUniv, Finset.card_univ] at hCardEq
      omega
    · have hPreEmpty : A.preimage F wSync = ∅ := by
        ext x; simp [Automaton.preimage, hTarget x, hT]
      rw [hPreEmpty, Finset.card_empty] at hCardEq
      omega
  have hNotMemVar :
      pushVec A wSync (fun _ => 1) - (fun _ => 1) ∉ variations A (Fintype.card Q - 1) :=
    fun hIn => hNotMemK (hVarSub hIn)
  have hGrowth := orbit_growth A (Fintype.card Q - 1) wSync hNotMemVar
  have hVarDim : finrank ℚ (variations A (Fintype.card Q - 1)) ≤ Fintype.card Q - 2 :=
    (Submodule.finrank_mono hVarSub).trans (finrank_ker_tot_inf_set_le F hPos hLt)
  omega

/-- Cyclic shift conservation: for a full-state single cycle `a`, averaging `|A.preimage F (u ++ a^i)|`
over `0 ≤ i < n` equals `n * |F|`. -/
lemma sum_card_preimage_rotations {A : Automaton Q α} {a : α}
    (hCa : IsSingleCycle A a) (hFull : (movedSet A a).card = Fintype.card Q)
    (F : Finset Q) (u : List α) :
    ∑ i ∈ Finset.range (Fintype.card Q),
      (A.preimage F (u ++ List.replicate i a)).card = Fintype.card Q * F.card := by
  have hMovedUniv : movedSet A a = Finset.univ :=
    Finset.eq_univ_of_card (movedSet A a) hFull
  have point_hits : ∀ y : Q,
      ((Finset.range (Fintype.card Q)).filter (fun i => iterStep A a i y ∈ F)).card = F.card := by
    intro y
    have hy : y ∈ movedSet A a := by rw [hMovedUniv]; exact Finset.mem_univ y
    let hits := (Finset.range (Fintype.card Q)).filter (fun i => iterStep A a i y ∈ F)
    have hInj : Set.InjOn (fun i => iterStep A a i y) ↑hits := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : i₁ < (movedSet A a).card := by
        rw [hFull]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 : i₂ < (movedSet A a).card := by
        rw [hFull]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      exact hCa.injOn_iterStep hy h1 h2 hEq
    have hImgEq : hits.image (fun i => iterStep A a i y) = F := by
      ext z
      simp only [hits, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨_, hzF⟩, rfl⟩; exact hzF
      · intro hzF
        have hzMoved : z ∈ movedSet A a := by rw [hMovedUniv]; exact Finset.mem_univ z
        rcases hCa.exists_lt_iterStep_eq hy hzMoved with ⟨i, hiLt, hEq⟩
        rw [hFull] at hiLt
        exact ⟨i, ⟨hiLt, hEq ▸ hzF⟩, hEq⟩
    change hits.card = F.card
    rw [← hImgEq, Finset.card_image_of_injOn hInj]
  have expand_card : ∀ i : ℕ,
      (A.preimage F (u ++ List.replicate i a)).card =
        ∑ x : Q, if iterStep A a i (A.eval x u) ∈ F then 1 else 0 := by
    intro i
    simp [Automaton.preimage, eval_replicate]
  simp_rw [expand_card]
  rw [Finset.sum_comm]
  have inner_eq : ∀ x : Q,
      (∑ i ∈ Finset.range (Fintype.card Q),
        if iterStep A a i (A.eval x u) ∈ F then 1 else 0) = F.card := by
    intro x
    rw [← Finset.card_filter]
    exact point_hits (A.eval x u)
  simp_rw [inner_eq]
  simp

/-- `(2 n - 2)`-extensibility of every proper non-empty subset in a circular synchronizing DFA. -/
lemma circular_extend {A : Automaton Q α} {a : α}
    (hSync : A.IsSynchronizing) (hCa : IsSingleCycle A a)
    (hFull : (movedSet A a).card = Fintype.card Q)
    {F : Finset Q} (hPos : 1 ≤ F.card) (hLt : F.card < Fintype.card Q) :
    ∃ z : List α, z.length ≤ 2 * Fintype.card Q - 2 ∧ F.card < (A.preimage F z).card := by
  rcases exists_short_preimage_card_ne A hSync hPos hLt with ⟨u, huLen, hNe⟩
  rcases lt_or_gt_of_ne hNe with hSmaller | hLarger
  · have hSum := sum_card_preimage_rotations hCa hFull F u
    by_contra hNoGrow
    have hLeAll : ∀ i ∈ Finset.range (Fintype.card Q),
        (A.preimage F (u ++ List.replicate i a)).card ≤ F.card := by
      intro i hi
      have hiLt : i < Fintype.card Q := Finset.mem_range.mp hi
      by_contra hGt
      apply hNoGrow
      refine ⟨u ++ List.replicate i a, ?_, not_le.mp hGt⟩
      simp only [List.length_append, List.length_replicate]; omega
    have hZeroMem : 0 ∈ Finset.range (Fintype.card Q) := Finset.mem_range.mpr (by omega)
    have hSplit := Finset.add_sum_erase (Finset.range (Fintype.card Q))
      (fun i => (A.preimage F (u ++ List.replicate i a)).card) hZeroMem
    have hRestLe :
        ∑ i ∈ (Finset.range (Fintype.card Q)).erase 0,
          (A.preimage F (u ++ List.replicate i a)).card ≤
        ∑ _i ∈ (Finset.range (Fintype.card Q)).erase 0, F.card :=
      Finset.sum_le_sum (fun i hi => hLeAll i (Finset.mem_of_mem_erase hi))
    simp only [Finset.sum_const, Finset.card_erase_of_mem hZeroMem, Finset.card_range,
      smul_eq_mul] at hRestLe
    have hAtZero : (A.preimage F (u ++ List.replicate 0 a)).card < F.card := by
      simpa using hSmaller
    have hTotLt :
        ∑ i ∈ Finset.range (Fintype.card Q),
          (A.preimage F (u ++ List.replicate i a)).card < Fintype.card Q * F.card := by
      rw [← hSplit]
      have hMul : (Fintype.card Q - 1) * F.card + F.card = Fintype.card Q * F.card := by
        have hN : 1 ≤ Fintype.card Q := by omega
        calc
          (Fintype.card Q - 1) * F.card + F.card
              = ((Fintype.card Q - 1) + 1) * F.card := by rw [Nat.add_mul, Nat.one_mul]
          _ = Fintype.card Q * F.card := by rw [Nat.sub_add_cancel hN]
      omega
    exact hTotLt.ne hSum
  · exact ⟨u, by omega, hLarger⟩

/-- Every synchronizing DFA on `n ≥ 2` states possesses a letter `c` with a fiber of size `≥ 2`
(equivalently, a pair of distinct states merging under `c`). -/
lemma exists_letter_merging_pair (A : Automaton Q α) (hSync : A.IsSynchronizing)
    (hTwo : 2 ≤ Fintype.card Q) :
    ∃ c : α, ∃ p q : Q, p ≠ q ∧ A.step p c = A.step q c := by
  by_contra hNoMerge
  have hAllInj : ∀ c : α, Function.Injective (fun q => A.step q c) := by
    intro c p q hEq
    by_contra hpq
    exact hNoMerge ⟨c, p, q, hpq, hEq⟩
  have word_inj : ∀ w : List α, Function.Injective (fun q => A.eval q w) := by
    intro w
    induction w with
    | nil => exact Function.injective_id
    | cons c rest ih =>
        intro p q hEq
        exact hAllInj c (ih hEq)
  rcases hSync with ⟨w, target, hTarget⟩
  have hSub : (Finset.univ : Finset Q) ⊆ {target} := by
    intro q _
    have hImg := hTarget q
    have hT := hTarget target
    have hEq : q = target := word_inj w (hImg.trans hT.symm)
    exact Finset.mem_singleton.mpr hEq
  have hCard := Finset.card_le_card hSub
  simp only [Finset.card_univ, Finset.card_singleton] at hCard
  omega

/-- **Circular Coinciding-Cycles Reset Threshold Bound (`2 n^2 + 5 - 6 n`)**:
If `A` is synchronizing and admits a full-support single cycle `a` (`|movedSet A a| = n`), then
`A.resetThreshold ≤ 2 n^2 + 5 - 6 n` (note `6 n ≤ 2 n^2 + 4` for all `n : ℕ`, avoiding `ℕ`
subtraction truncation at `n = 2`). -/
theorem circular_resetThreshold_le (A : Automaton Q α) {a : α}
    (hSync : A.IsSynchronizing) (hCa : IsSingleCycle A a)
    (hFull : (movedSet A a).card = Fintype.card Q) :
    A.resetThreshold ≤ 2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q := by
  have hTwo : 2 ≤ Fintype.card Q := by
    have := hCa.two_le; omega
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  rcases exists_letter_merging_pair A hSync hTwo with ⟨c, p, q, hpq, hMerge⟩
  let y₀ := A.step p c
  have preimage_prepend : ∀ (w z : List α),
      A.preimage (A.preimage ({y₀} : Finset Q) w) z = A.preimage ({y₀} : Finset Q) (z ++ w) := by
    intro w z
    ext x
    simp [Automaton.preimage]
  have grow_loop : ∀ (rem : ℕ) (w : List α),
      1 ≤ (A.preimage ({y₀} : Finset Q) w).card →
      Fintype.card Q - (A.preimage ({y₀} : Finset Q) w).card ≤ rem →
      ∃ wFull : List α,
        wFull.length ≤ w.length + rem * (2 * Fintype.card Q - 2) ∧
        A.preimage ({y₀} : Finset Q) wFull = Finset.univ := by
    intro rem
    induction rem with
    | zero =>
        intro w _ hRem
        have hLe : (A.preimage ({y₀} : Finset Q) w).card ≤ Fintype.card Q :=
          Finset.card_le_univ _
        have hEqCard : (A.preimage ({y₀} : Finset Q) w).card = Fintype.card Q := by omega
        exact ⟨w, by simp, Finset.eq_univ_of_card _ hEqCard⟩
    | succ rem ih =>
        intro w hPos hRem
        by_cases hDone : (A.preimage ({y₀} : Finset Q) w).card = Fintype.card Q
        · exact ⟨w, by omega, Finset.eq_univ_of_card _ hDone⟩
        · have hLt : (A.preimage ({y₀} : Finset Q) w).card < Fintype.card Q :=
            lt_of_le_of_ne (Finset.card_le_univ _) hDone
          rcases circular_extend hSync hCa hFull hPos hLt with ⟨z, hzLen, hzGrow⟩
          rw [preimage_prepend] at hzGrow
          have hPos' : 1 ≤ (A.preimage ({y₀} : Finset Q) (z ++ w)).card := by omega
          have hRem' : Fintype.card Q - (A.preimage ({y₀} : Finset Q) (z ++ w)).card ≤ rem := by
            omega
          rcases ih (z ++ w) hPos' hRem' with ⟨wFull, hwFullLen, hwFullUniv⟩
          refine ⟨wFull, ?_, hwFullUniv⟩
          rw [List.length_append] at hwFullLen
          have hStepMul :
              (rem + 1) * (2 * Fintype.card Q - 2) =
                rem * (2 * Fintype.card Q - 2) + (2 * Fintype.card Q - 2) := by
            rw [Nat.succ_mul]
          omega
  have hPairSub : ({p, q} : Finset Q) ⊆ A.preimage ({y₀} : Finset Q) [c] := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · simp [Automaton.preimage, y₀]
    · rcases Finset.mem_singleton.mp hxQ with rfl
      simp [Automaton.preimage, y₀, hMerge.symm]
  have hCardTwo : 2 ≤ (A.preimage ({y₀} : Finset Q) [c]).card := by
    have hPairCard : ({p, q} : Finset Q).card = 2 := Finset.card_pair hpq
    rw [← hPairCard]
    exact Finset.card_le_card hPairSub
  rcases grow_loop (Fintype.card Q - 2) [c] (by omega) (by omega)
    with ⟨wReset, hwLen, hwUniv⟩
  have hIsReset : A.IsResetWord wReset := by
    refine ⟨y₀, fun x => ?_⟩
    have hxMem : x ∈ A.preimage ({y₀} : Finset Q) wReset := by
      rw [hwUniv]; exact Finset.mem_univ x
    simpa [Automaton.preimage] using hxMem
  have hRtLe := A.resetThreshold_le_of_isResetWord hIsReset
  have hArith :
      1 + (Fintype.card Q - 2) * (2 * Fintype.card Q - 2) =
        2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q := by
    have hEqM : Fintype.card Q = (Fintype.card Q - 2) + 2 := by omega
    set m := Fintype.card Q - 2
    rw [hEqM]
    have hSub2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    rw [hSub2]
    have hGe : 6 * (m + 2) ≤ 2 * (m + 2) ^ 2 + 5 := by nlinarith
    have hPoly : (1 + m * (2 * m + 2)) + 6 * (m + 2) = 2 * (m + 2) ^ 2 + 5 := by ring
    omega
  simp only [List.length_singleton] at hwLen
  exact hRtLe.trans (hwLen.trans (le_of_eq hArith))

end CircularBound

end TruthMines.CoincidingCyclesReset
