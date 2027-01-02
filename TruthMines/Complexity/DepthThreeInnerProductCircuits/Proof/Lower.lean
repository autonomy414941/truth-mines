module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Complexity.DepthThreeInnerProductCircuits.Statement

/-!
# Adaptive Pair-Pruned Satisfiability Coding Lower Bounds for Inner Product

Proves `innerProduct_sigma3_three_lower` (`k = 3`) and `innerProduct_sigma3_all_k_lower`
(`k ≥ 2`) via a semantic pair-pruned satisfiability coding tree over random variable
arrival permutations `π ∈ Perm (Fin (2n))`.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Complexity.DepthThreeInnerProductCircuits

section PermOrder

/-- Canonical bijection between the `2n` variables `Fin n × Bool` and `Fin (2 * n)`. -/
private def varEquiv (n : ℕ) : CoordVar n ≃ Fin (2 * n) where
  toFun v := ⟨2 * v.1.1 + if v.2 then 1 else 0, by
    have hv := v.1.2
    cases v.2 <;> dsimp <;> omega⟩
  invFun m := (⟨m.1 / 2, by have hm := m.2; omega⟩, decide (m.1 % 2 = 1))
  left_inv v := by
    rcases v with ⟨⟨i, hi⟩, b⟩
    cases b
    · refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · dsimp; rw [decide_eq_false_iff_not]; omega
    · refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · dsimp; rw [decide_eq_true_eq]; omega
  right_inv m := by
    rcases m with ⟨m, hm⟩
    ext
    dsimp
    by_cases h : m % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

/-- Arrival position `0, …, 2n - 1` of variable `v` under permutation `π`. -/
private def pos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n) : Fin (2 * n) :=
  π (varEquiv n v)

private lemma pos_injective {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    Function.Injective (pos π) :=
  π.injective.comp (varEquiv n).injective

/-- Variables arriving strictly before `v` under `π`. -/
private def seenBefore {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n) :
    Finset (CoordVar n) :=
  Finset.univ.filter (fun u => (pos π u).1 < (pos π v).1)

/-- `v` arrives last (maximum position) among the finite variable set `A` under `π`. -/
private def IsLastIn {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (A : Finset (CoordVar n))
    (v : CoordVar n) : Prop :=
  ∀ u ∈ A, (pos π u).1 ≤ (pos π v).1

private instance instDecidableIsLastIn {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (A : Finset (CoordVar n)) (v : CoordVar n) : Decidable (IsLastIn π A v) := by
  unfold IsLastIn
  infer_instance

/-- Exactly half of all permutations place `u` before `w` when `u ≠ w`. -/
private lemma card_first_of_pair {n : ℕ} {u w : CoordVar n} (huw : u ≠ w) :
    2 * ((Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter
      (fun π => (pos π u).1 < (pos π w).1)).card =
      Fintype.card (Equiv.Perm (Fin (2 * n))) := by
  set G := (Finset.univ : Finset (Equiv.Perm (Fin (2 * n))))
  set S₁ := G.filter (fun π => (pos π u).1 < (pos π w).1)
  set S₂ := G.filter (fun π => ¬ ((pos π u).1 < (pos π w).1))
  have hpart : S₁.card + S₂.card = G.card :=
    Finset.card_filter_add_card_filter_not _
  let sw : Equiv.Perm (Fin (2 * n)) := Equiv.swap (varEquiv n u) (varEquiv n w)
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun π _ => π * sw) ?_ ?_ ?_
    · intro π hπ
      simp only [S₁, S₂, G, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hpu : pos (π * sw) u = pos π w := by
        dsimp [pos, sw]; rw [Equiv.swap_apply_left]
      have hpw : pos (π * sw) w = pos π u := by
        dsimp [pos, sw]; rw [Equiv.swap_apply_right]
      rw [hpu, hpw]
      omega
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro π hπ
      simp only [S₁, S₂, G, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hne : pos π u ≠ pos π w := fun h => huw (pos_injective π h)
      have hval_ne : (pos π u).1 ≠ (pos π w).1 := fun h => hne (Fin.ext h)
      have hgt : (pos π w).1 < (pos π u).1 := by omega
      refine ⟨π * sw, ?_, by ext x; simp [sw]⟩
      have hpu : pos (π * sw) u = pos π w := by
        dsimp [pos, sw]; rw [Equiv.swap_apply_left]
      have hpw : pos (π * sw) w = pos π u := by
        dsimp [pos, sw]; rw [Equiv.swap_apply_right]
      rw [hpu, hpw]
      exact hgt
  have hG : G.card = Fintype.card (Equiv.Perm (Fin (2 * n))) := Finset.card_univ
  omega

/-- Symmetry counting: for any `A : Finset (CoordVar n)` and `v ∈ A`, exactly `|G| / |A|`
permutations place `v` last in `A`. -/
private lemma card_isLastIn {n : ℕ} (A : Finset (CoordVar n)) {v : CoordVar n} (hv : v ∈ A) :
    A.card * ((Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter
      (fun π => IsLastIn π A v)).card =
      Fintype.card (Equiv.Perm (Fin (2 * n))) := by
  set G := (Finset.univ : Finset (Equiv.Perm (Fin (2 * n))))
  have hAn : A.Nonempty := ⟨v, hv⟩
  -- 1. Every `w ∈ A` has the same `IsLastIn` count as `v` via right-multiplication by `swap v w`:
  have hsame : ∀ w ∈ A,
      (G.filter (fun π => IsLastIn π A w)).card =
        (G.filter (fun π => IsLastIn π A v)).card := by
    intro w hw
    let sw : Equiv.Perm (Fin (2 * n)) := Equiv.swap (varEquiv n v) (varEquiv n w)
    have hsw_inv : ∀ u ∈ A, ((varEquiv n).symm (sw (varEquiv n u))) ∈ A := by
      intro u hu
      dsimp [sw]
      by_cases huv : u = v
      · subst huv; simp [hw]
      · by_cases huw : u = w
        · subst huw; simp [hv]
        · have h1 : varEquiv n u ≠ varEquiv n v := fun h => huv ((varEquiv n).injective h)
          have h2 : varEquiv n u ≠ varEquiv n w := fun h => huw ((varEquiv n).injective h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simpa using hu
    refine Finset.card_bij (fun π _ => π * sw) ?_ ?_ ?_
    · intro π hπ
      have hπ_last : IsLastIn π A w := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      have hpw : pos (π * sw) v = pos π w := by
        dsimp [pos, sw]; rw [Equiv.swap_apply_left]
      rw [hpw]
      let u' := (varEquiv n).symm (sw (varEquiv n u))
      have hu' : u' ∈ A := hsw_inv u hu
      have hpu : pos (π * sw) u = pos π u' := by
        dsimp [pos, u']; rw [Equiv.apply_symm_apply]
      rw [hpu]
      exact hπ_last u' hu'
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro π hπ
      have hπ_last : IsLastIn π A v := (Finset.mem_filter.mp hπ).2
      refine ⟨π * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩, by ext x; simp [sw]⟩
      have hpv : pos (π * sw) w = pos π v := by
        dsimp [pos, sw]; rw [Equiv.swap_apply_right]
      rw [hpv]
      let u' := (varEquiv n).symm (sw (varEquiv n u))
      have hu' : u' ∈ A := hsw_inv u hu
      have hpu : pos (π * sw) u = pos π u' := by
        dsimp [pos, u']; rw [Equiv.apply_symm_apply]
      rw [hpu]
      exact hπ_last u' hu'
  -- 2. For every `π ∈ G`, there is a unique `w ∈ A` with `IsLastIn π A w`:
  have hunique : ∀ π : Equiv.Perm (Fin (2 * n)),
      ∑ w ∈ A, (if IsLastIn π A w then 1 else 0) = 1 := by
    intro π
    let img := A.image (fun u => (pos π u).1)
    have himg_ne : img.Nonempty := hAn.image _
    let m := img.max' himg_ne
    have hm_mem : m ∈ img := Finset.max'_mem img himg_ne
    rcases Finset.mem_image.mp hm_mem with ⟨w₀, hw₀A, hw₀eq⟩
    have hw₀_last : IsLastIn π A w₀ := by
      intro u hu
      rw [hw₀eq]
      exact Finset.le_max' img (pos π u).1 (Finset.mem_image_of_mem _ hu)
    have honly : ∀ w ∈ A, IsLastIn π A w ↔ w = w₀ := by
      intro w hw
      constructor
      · intro hlast
        have h1 : (pos π w).1 ≤ (pos π w₀).1 := hw₀_last w hw
        have h2 : (pos π w₀).1 ≤ (pos π w).1 := hlast w₀ hw₀A
        have heq_pos : pos π w = pos π w₀ := Fin.ext (by omega)
        exact pos_injective π heq_pos
      · rintro rfl; exact hw₀_last
    calc
      ∑ w ∈ A, (if IsLastIn π A w then 1 else 0)
          = ∑ w ∈ A, (if w = w₀ then 1 else 0) := by
              refine Finset.sum_congr rfl fun w hw => by simp [honly w hw]
      _ = 1 := by simp [hw₀A]
  calc
    A.card * (G.filter (fun π => IsLastIn π A v)).card
        = ∑ _w ∈ A, (G.filter (fun π => IsLastIn π A v)).card := by simp
    _ = ∑ w ∈ A, (G.filter (fun π => IsLastIn π A w)).card :=
          Finset.sum_congr rfl fun w hw => (hsame w hw).symm
    _ = ∑ w ∈ A, ∑ π ∈ G, (if IsLastIn π A w then 1 else 0) :=
          Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
    _ = ∑ π ∈ G, ∑ w ∈ A, (if IsLastIn π A w then 1 else 0) := Finset.sum_comm
    _ = ∑ _π ∈ G, 1 := Finset.sum_congr rfl fun π _ => hunique π
    _ = Fintype.card (Equiv.Perm (Fin (2 * n))) := by simp [G]

end PermOrder

section LeafMass

/-- Coordinate partner `(i, false) ↔ (i, true)`. -/
private def partner {n : ℕ} (v : CoordVar n) : CoordVar n := (v.1, !v.2)

private lemma partner_ne {n : ℕ} (v : CoordVar n) : partner v ≠ v := by
  rcases v with ⟨i, b⟩
  cases b <;> simp [partner]

/-- Assignments having no `(false, false)` coordinate pair. -/
private def NoZeroZero (n : ℕ) : Finset (Assign n) :=
  Finset.univ.filter (fun z => ∀ i : Fin n, z (i, false) = true ∨ z (i, true) = true)

/-- Satisfying assignments of `F` without `(false, false)` coordinate pairs. -/
private def SolNoZZ {n : ℕ} (F : CNF n) : Finset (Assign n) :=
  (NoZeroZero n).filter (fun z => CNF.eval F z = true)

/-- Whether `S` contains an assignment agreeing with `z` on `seen` that flips `v`. -/
private def HasAltExt {n : ℕ} (S : Finset (Assign n)) (seen : Finset (CoordVar n))
    (v : CoordVar n) (z : Assign n) : Prop :=
  ∃ z' ∈ S, (∀ u ∈ seen, z' u = z u) ∧ z' v = !z v

private instance instDecidableHasAltExt {n : ℕ} (S : Finset (Assign n))
    (seen : Finset (CoordVar n)) (v : CoordVar n) (z : Assign n) :
    Decidable (HasAltExt S seen v z) := by
  unfold HasAltExt
  infer_instance

/-- Unforced adaptive pair-pruned branching probability at variable `v`. -/
private def branchProb {n : ℕ} (q1 q2 : ℝ) (seen : Finset (CoordVar n))
    (v : CoordVar n) (z : Assign n) : ℝ :=
  if partner v ∉ seen then
    if z v then q1 else 1 - q1
  else if z (partner v) then
    if z v then q2 else 1 - q2
  else
    if z v then 1 else 0

/-- Per-variable factor in the semantic satisfiability coding tree. -/
private def stepWeight {n : ℕ} (S : Finset (Assign n)) (q1 q2 : ℝ)
    (seen : Finset (CoordVar n)) (v : CoordVar n) (z : Assign n) : ℝ :=
  if HasAltExt S seen v z then branchProb q1 q2 seen v z else 1

/-- Total leaf weight of `z` under variable ordering `π`. -/
private def leafWeight {n : ℕ} (S : Finset (Assign n)) (q1 q2 : ℝ)
    (π : Equiv.Perm (Fin (2 * n))) (z : Assign n) : ℝ :=
  ∏ v : CoordVar n, stepWeight S q1 q2 (seenBefore π v) v z

private lemma branchProb_nonneg_le_one {n : ℕ} {q1 q2 : ℝ}
    (hq1 : 0 ≤ q1 ∧ q1 ≤ 1) (hq2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (seen : Finset (CoordVar n)) (v : CoordVar n) (z : Assign n) :
    0 ≤ branchProb q1 q2 seen v z ∧ branchProb q1 q2 seen v z ≤ 1 := by
  unfold branchProb
  split_ifs <;> constructor <;> linarith

private lemma stepWeight_nonneg_le_one {n : ℕ} (S : Finset (Assign n)) {q1 q2 : ℝ}
    (hq1 : 0 ≤ q1 ∧ q1 ≤ 1) (hq2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (seen : Finset (CoordVar n)) (v : CoordVar n) (z : Assign n) :
    0 ≤ stepWeight S q1 q2 seen v z ∧ stepWeight S q1 q2 seen v z ≤ 1 := by
  unfold stepWeight
  split_ifs
  · exact branchProb_nonneg_le_one hq1 hq2 seen v z
  · exact ⟨by norm_num, by norm_num⟩

private lemma branchProb_pos_of_noZZ {n : ℕ} {q1 q2 : ℝ}
    (hq1 : 0 < q1 ∧ q1 < 1) (hq2 : 0 < q2 ∧ q2 < 1)
    (seen : Finset (CoordVar n)) (v : CoordVar n) {z : Assign n} (hz : z ∈ NoZeroZero n) :
    0 < branchProb q1 q2 seen v z := by
  have hno := (Finset.mem_filter.mp hz).2 v.1
  unfold branchProb
  by_cases hp : partner v ∉ seen
  · simp only [hp]
    cases z v <;> simp <;> linarith
  · simp only [hp, ↓reduceIte]
    cases hzp : z (partner v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hzv : z v
      · exfalso
        rcases v with ⟨i, b⟩
        dsimp [partner] at hzp
        cases b <;> simp_all
      · norm_num
    · simp only [↓reduceIte]
      cases z v <;> simp <;> linarith

private lemma stepWeight_pos_of_noZZ {n : ℕ} (S : Finset (Assign n)) {q1 q2 : ℝ}
    (hq1 : 0 < q1 ∧ q1 < 1) (hq2 : 0 < q2 ∧ q2 < 1)
    (seen : Finset (CoordVar n)) (v : CoordVar n) {z : Assign n} (hz : z ∈ NoZeroZero n) :
    0 < stepWeight S q1 q2 seen v z := by
  unfold stepWeight
  split_ifs
  · exact branchProb_pos_of_noZZ hq1 hq2 seen v hz
  · norm_num

/-- Kraft / decision-tree mass inequality: for every variable ordering `π`, the total leaf
weight over `S` is at most `1`. -/
private lemma sum_leafWeight_le_one {n : ℕ} (S : Finset (Assign n)) {q1 q2 : ℝ}
    (hq1 : 0 ≤ q1 ∧ q1 ≤ 1) (hq2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∑ z ∈ S, leafWeight S q1 q2 π z ≤ 1 := by
  let seenAt (m : ℕ) : Finset (CoordVar n) :=
    Finset.univ.filter (fun u => (pos π u).1 < m)
  let tailVars (m : ℕ) : Finset (CoordVar n) :=
    Finset.univ.filter (fun u => m ≤ (pos π u).1)
  let suffWt (m : ℕ) (z : Assign n) : ℝ :=
    ∏ v ∈ tailVars m, stepWeight S q1 q2 (seenBefore π v) v z
  -- Prove by induction on `d := 2 * n - m`:
  have hsuff : ∀ d : ℕ, ∀ m : ℕ, m + d = 2 * n →
      ∀ R ⊆ S, (∀ z₁ ∈ R, ∀ z₂ ∈ R, ∀ u ∈ seenAt m, z₁ u = z₂ u) →
        ∑ z ∈ R, suffWt m z ≤ 1 := by
    intro d
    induction d with
    | zero =>
      intro m hm R _ hagree
      have hm_eq : m = 2 * n := by omega
      subst hm_eq
      have htail_empty : tailVars (2 * n) = ∅ := by
        ext u
        simp only [tailVars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have := (pos π u).2
        omega
      have hsuff1 : ∀ z, suffWt (2 * n) z = 1 := fun z => by simp [suffWt, htail_empty]
      have hR_le : R.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro z₁ hz₁ z₂ hz₂
        funext u
        apply hagree z₁ hz₁ z₂ hz₂ u
        simp only [seenAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (pos π u).2
      calc
        ∑ z ∈ R, suffWt (2 * n) z = ∑ _z ∈ R, (1 : ℝ) :=
              Finset.sum_congr rfl fun z _ => hsuff1 z
        _ = (R.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hR_le
    | succ d ih =>
      intro m hm R hRS hagree
      have hmlt : m < 2 * n := by omega
      -- Unique variable `v` with `(pos π v) = ⟨m, hmlt⟩`:
      let v : CoordVar n := (varEquiv n).symm (π.symm ⟨m, hmlt⟩)
      have hpos_v : pos π v = ⟨m, hmlt⟩ := by
        dsimp [pos, v]; simp
      have hpos_v_val : (pos π v).1 = m := by rw [hpos_v]
      have hseen_eq : seenBefore π v = seenAt m := by
        ext u; simp [seenBefore, seenAt, hpos_v_val]
      have hseen_succ : seenAt (m + 1) = insert v (seenAt m) := by
        ext u
        simp only [seenAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases heq : (pos π u).1 = m
          · left
            apply pos_injective π
            ext; rw [heq, hpos_v_val]
          · right; omega
        · rintro (rfl | hlt) <;> omega
      have htail_split : tailVars m = insert v (tailVars (m + 1)) := by
        ext u
        simp only [tailVars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hge
          by_cases heq : (pos π u).1 = m
          · left
            apply pos_injective π
            ext; rw [heq, hpos_v_val]
          · right; omega
        · rintro (rfl | hge) <;> omega
      have hv_not_tail : v ∉ tailVars (m + 1) := by
        simp [tailVars, hpos_v_val]
      have hsuff_rec : ∀ z, suffWt m z =
          stepWeight S q1 q2 (seenBefore π v) v z * suffWt (m + 1) z := by
        intro z
        dsimp [suffWt]
        rw [htail_split, Finset.prod_insert hv_not_tail]
      have hsuff_nonneg : ∀ z, 0 ≤ suffWt (m + 1) z := by
        intro z
        apply Finset.prod_nonneg
        intro u _
        exact (stepWeight_nonneg_le_one S hq1 hq2 _ u z).1
      -- Split `R` into `Rt` (`z v = true`) and `Rf` (`z v = false`):
      let Rt := R.filter (fun z => z v = true)
      let Rf := R.filter (fun z => z v = false)
      have hR_union : R = Rt ∪ Rf := by
        ext z
        simp only [Rt, Rf, Finset.mem_union, Finset.mem_filter]
        cases z v <;> simp
      have hR_disj : Disjoint Rt Rf := by
        rw [Finset.disjoint_left]
        intro z hzt hzf
        simp only [Rt, Rf, Finset.mem_filter] at hzt hzf
        rw [hzt.2] at hzf
        cases hzf.2
      have hRt_ih : ∑ z ∈ Rt, suffWt (m + 1) z ≤ 1 := by
        apply ih (m + 1) (by omega) Rt (Finset.Subset.trans (Finset.filter_subset _ _) hRS)
        intro z₁ hz₁ z₂ hz₂ u hu
        rw [hseen_succ, Finset.mem_insert] at hu
        rcases hu with rfl | hu_old
        · rw [(Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2]
        · exact hagree z₁ (Finset.mem_filter.mp hz₁).1 z₂ (Finset.mem_filter.mp hz₂).1 u hu_old
      have hRf_ih : ∑ z ∈ Rf, suffWt (m + 1) z ≤ 1 := by
        apply ih (m + 1) (by omega) Rf (Finset.Subset.trans (Finset.filter_subset _ _) hRS)
        intro z₁ hz₁ z₂ hz₂ u hu
        rw [hseen_succ, Finset.mem_insert] at hu
        rcases hu with rfl | hu_old
        · rw [(Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2]
        · exact hagree z₁ (Finset.mem_filter.mp hz₁).1 z₂ (Finset.mem_filter.mp hz₂).1 u hu_old
      by_cases hRt : Rt.Nonempty
      · by_cases hRf : Rf.Nonempty
        · -- Both `Rt` and `Rf` are nonempty: `HasAltExt` holds on all of `Rt` and `Rf`!
          rcases hRt with ⟨zt, hzt⟩
          rcases hRf with ⟨zf, hzf⟩
          have hztR : zt ∈ R := (Finset.mem_filter.mp hzt).1
          have hzfR : zf ∈ R := (Finset.mem_filter.mp hzf).1
          have hzt_val : zt v = true := (Finset.mem_filter.mp hzt).2
          have hzf_val : zf v = false := (Finset.mem_filter.mp hzf).2
          let pt : ℝ :=
            if partner v ∉ seenBefore π v then q1
            else if zt (partner v) then q2 else 1
          let pf : ℝ :=
            if partner v ∉ seenBefore π v then 1 - q1
            else if zt (partner v) then 1 - q2 else 0
          have hpt_nonneg : 0 ≤ pt := by dsimp [pt]; split_ifs <;> linarith
          have hpf_nonneg : 0 ≤ pf := by dsimp [pf]; split_ifs <;> linarith
          have hptf_sum : pt + pf = 1 := by dsimp [pt, pf]; split_ifs <;> ring
          have hstep_t : ∀ z ∈ Rt, stepWeight S q1 q2 (seenBefore π v) v z = pt := by
            intro z hz
            have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
            have hzv : z v = true := (Finset.mem_filter.mp hz).2
            have halt : HasAltExt S (seenBefore π v) v z := by
              refine ⟨zf, hRS hzfR, fun u hu => ?_, by simp [hzv, hzf_val]⟩
              rw [hseen_eq] at hu
              exact hagree zf hzfR z hzR u hu
            unfold stepWeight
            simp only [halt, ↓reduceIte]
            unfold branchProb
            dsimp [pt]
            by_cases hp : partner v ∉ seenBefore π v
            · simp [hp, hzv]
            · rw [not_not] at hp
              have hpeq : z (partner v) = zt (partner v) := by
                apply hagree z hzR zt hztR (partner v)
                rwa [← hseen_eq]
              simp [hp, hpeq, hzv]
          have hstep_f : ∀ z ∈ Rf, stepWeight S q1 q2 (seenBefore π v) v z = pf := by
            intro z hz
            have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
            have hzv : z v = false := (Finset.mem_filter.mp hz).2
            have halt : HasAltExt S (seenBefore π v) v z := by
              refine ⟨zt, hRS hztR, fun u hu => ?_, by simp [hzv, hzt_val]⟩
              rw [hseen_eq] at hu
              exact hagree zt hztR z hzR u hu
            unfold stepWeight
            simp only [halt, ↓reduceIte]
            unfold branchProb
            dsimp [pf]
            by_cases hp : partner v ∉ seenBefore π v
            · simp [hp, hzv]
            · rw [not_not] at hp
              have hpeq : z (partner v) = zt (partner v) := by
                apply hagree z hzR zt hztR (partner v)
                rwa [← hseen_eq]
              simp [hp, hpeq, hzv]
          calc
            ∑ z ∈ R, suffWt m z
                = (∑ z ∈ Rt, suffWt m z) + (∑ z ∈ Rf, suffWt m z) := by
                    conv_lhs => rw [hR_union]
                    exact Finset.sum_union hR_disj
            _ = (∑ z ∈ Rt, pt * suffWt (m + 1) z) + (∑ z ∈ Rf, pf * suffWt (m + 1) z) := by
                    congr 1
                    · refine Finset.sum_congr rfl fun z hz => ?_
                      rw [hsuff_rec, hstep_t z hz]
                    · refine Finset.sum_congr rfl fun z hz => ?_
                      rw [hsuff_rec, hstep_f z hz]
            _ = pt * (∑ z ∈ Rt, suffWt (m + 1) z) + pf * (∑ z ∈ Rf, suffWt (m + 1) z) := by
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ pt * 1 + pf * 1 := by
                    exact add_le_add
                      (mul_le_mul_of_nonneg_left hRt_ih hpt_nonneg)
                      (mul_le_mul_of_nonneg_left hRf_ih hpf_nonneg)
            _ = 1 := by linarith
        · -- `Rf` is empty:
          have hRf_empty : Rf = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRf
          calc
            ∑ z ∈ R, suffWt m z = ∑ z ∈ Rt, suffWt m z := by
                  conv_lhs => rw [hR_union]
                  rw [hRf_empty, Finset.union_empty]
            _ ≤ ∑ z ∈ Rt, 1 * suffWt (m + 1) z := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  rw [hsuff_rec]
                  exact mul_le_mul_of_nonneg_right
                    (stepWeight_nonneg_le_one S hq1 hq2 _ v z).2 (hsuff_nonneg z)
            _ = ∑ z ∈ Rt, suffWt (m + 1) z := by simp
            _ ≤ 1 := hRt_ih
      · -- `Rt` is empty:
        have hRt_empty : Rt = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRt
        calc
          ∑ z ∈ R, suffWt m z = ∑ z ∈ Rf, suffWt m z := by
                conv_lhs => rw [hR_union]
                rw [hRt_empty, Finset.empty_union]
          _ ≤ ∑ z ∈ Rf, 1 * suffWt (m + 1) z := by
                refine Finset.sum_le_sum fun z _ => ?_
                rw [hsuff_rec]
                exact mul_le_mul_of_nonneg_right
                  (stepWeight_nonneg_le_one S hq1 hq2 _ v z).2 (hsuff_nonneg z)
          _ = ∑ z ∈ Rf, suffWt (m + 1) z := by simp
          _ ≤ 1 := hRf_ih
  have h0 := hsuff (2 * n) 0 (by omega) S (Finset.Subset.refl S) (by
    intro _ _ _ _ u hu
    simp [seenAt] at hu)
  have htail0 : tailVars 0 = Finset.univ := by
    ext u; simp [tailVars]
  have hsuff0 : ∀ z, suffWt 0 z = leafWeight S q1 q2 π z := by
    intro z; simp [suffWt, leafWeight, htail0]
  calc
    ∑ z ∈ S, leafWeight S q1 q2 π z = ∑ z ∈ S, suffWt 0 z :=
          Finset.sum_congr rfl fun z _ => (hsuff0 z).symm
    _ ≤ 1 := h0

end LeafMass


section CoordBound

private def onesSet {n : ℕ} (z : Assign n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => (z (i, false) && z (i, true)) = true)

private lemma clause_eval_true_iff {n : ℕ} (c : Clause n) (z : Assign n) :
    Clause.eval c z = true ↔ ∃ lit ∈ c, z lit.1 = lit.2 := by
  unfold Clause.eval Literal.eval
  rw [bne_iff_ne, Finset.card_ne_zero]
  constructor
  · rintro ⟨lit, hlit⟩
    rcases Finset.mem_filter.mp hlit with ⟨hmem, heq⟩
    exact ⟨lit, hmem, beq_iff_eq.mp heq⟩
  · rintro ⟨lit, hmem, heq⟩
    exact ⟨lit, Finset.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr heq⟩⟩

private lemma cnf_eval_true_iff {n : ℕ} (F : CNF n) (z : Assign n) :
    CNF.eval F z = true ↔ ∀ c ∈ F, Clause.eval c z = true := by
  unfold CNF.eval
  rw [beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c hc
    have hne := h hc
    cases hval : Clause.eval c z
    · exact False.elim (hne hval)
    · rfl
  · intro h c hc hfalse
    rw [h c hc] at hfalse
    cases hfalse

/-- Critical clause extraction from `IP_n` consistency: whenever `z (partner v) = true`
and `z ∈ SolNoZZ F`, flipping `v` flips `IP_n` from `true` to `false`, witnessing a clause
variable set `A` (`v ∈ A`, `1 ≤ A.card ≤ k`) whose last-arrival forces `v` in `SolNoZZ F`. -/
private lemma exists_crit_varset {n k : ℕ} {F : CNF n} (hk : CNF.IsKCNF k F)
    (hcons : ∀ z' : Assign n, CNF.eval F z' = true → innerProduct n z' = true)
    {z : Assign n} (hz : z ∈ SolNoZZ F) {v : CoordVar n} (hpv : z (partner v) = true) :
    ∃ A : Finset (CoordVar n),
      v ∈ A ∧ A.card ≤ k ∧
      ∀ π : Equiv.Perm (Fin (2 * n)),
        IsLastIn π A v → ¬ HasAltExt (SolNoZZ F) (seenBefore π v) v z := by
  have hzF : CNF.eval F z = true := (Finset.mem_filter.mp hz).2
  have hzip : innerProduct n z = true := hcons z hzF
  let z' : Assign n := Function.update z v (!z v)
  -- Flipping `v` changes `(onesSet z).card` by `±1`, flipping `innerProduct n`:
  have hip_false : innerProduct n z' = false := by
    have hodd : (onesSet z).card % 2 = 1 := by simpa [innerProduct, onesSet] using hzip
    have hcard_diff :
        (onesSet z).card = (onesSet z').card + 1 ∨
        (onesSet z').card = (onesSet z).card + 1 := by
      rcases v with ⟨i, b⟩
      dsimp [partner] at hpv
      cases hzv : z (i, b)
      · right
        have hi_not : i ∉ onesSet z := by
          simp only [onesSet, Finset.mem_filter, Finset.mem_univ, true_and]
          cases b <;> simp only [Bool.not_false, Bool.not_true] at hpv <;> simp [hzv, hpv]
        have heq_ins : onesSet z' = insert i (onesSet z) := by
          ext j
          simp only [onesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji
            simp only [true_or, iff_true, z']
            cases b <;> simp only [Bool.not_false, Bool.not_true] at hpv <;> simp [Function.update, hzv, hpv]
          · simp only [hji, false_or, z']
            have h1 : (j, false) ≠ (i, b) := fun h => hji (congrArg Prod.fst h)
            have h2 : (j, true) ≠ (i, b) := fun h => hji (congrArg Prod.fst h)
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
        rw [heq_ins, Finset.card_insert_of_notMem hi_not]
      · left
        have hi_not : i ∉ onesSet z' := by
          simp only [onesSet, Finset.mem_filter, Finset.mem_univ, true_and, z']
          cases b <;> simp only [Bool.not_false, Bool.not_true] at hpv <;> simp [Function.update, hzv, hpv]
        have heq_ins : onesSet z = insert i (onesSet z') := by
          ext j
          simp only [onesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji
            simp only [true_or, iff_true]
            cases b <;> simp only [Bool.not_false, Bool.not_true] at hpv <;> simp [hzv, hpv]
          · simp only [hji, false_or, z']
            have h1 : (j, false) ≠ (i, b) := fun h => hji (congrArg Prod.fst h)
            have h2 : (j, true) ≠ (i, b) := fun h => hji (congrArg Prod.fst h)
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
        rw [heq_ins, Finset.card_insert_of_notMem hi_not]
    have heven : (onesSet z').card % 2 = 0 := by omega
    unfold innerProduct
    change decide ((onesSet z').card % 2 = 1) = false
    simp [heven]
  have hz'F : CNF.eval F z' = false := by
    cases hval : CNF.eval F z'
    · rfl
    · have := hcons z' hval
      rw [hip_false] at this
      cases this
  -- Extract falsified clause `c ∈ F`:
  have hex_c : ∃ c ∈ F, Clause.eval c z' = false := by
    by_contra! hall
    have : CNF.eval F z' = true := (cnf_eval_true_iff F z').mpr fun c hc => by
      cases hv_c : Clause.eval c z'
      · exact False.elim (hall c hc hv_c)
      · rfl
    rw [hz'F] at this
    cases this
  obtain ⟨c, hcF, hc_false⟩ := hex_c
  have hc_true : Clause.eval c z = true := (cnf_eval_true_iff F z).mp hzF c hcF
  let A : Finset (CoordVar n) := c.image Prod.fst
  have hvA : v ∈ A := by
    rcases (clause_eval_true_iff c z).mp hc_true with ⟨lit, hlit_c, hlit_z⟩
    by_cases hlv : lit.1 = v
    · rw [← hlv]
      exact Finset.mem_image_of_mem Prod.fst hlit_c
    · exfalso
      have hlit_z' : z' lit.1 = lit.2 := by
        dsimp [z']
        rw [Function.update_of_ne hlv]
        exact hlit_z
      have : Clause.eval c z' = true := (clause_eval_true_iff c z').mpr ⟨lit, hlit_c, hlit_z'⟩
      rw [hc_false] at this
      cases this
  have hA_card : A.card ≤ k := le_trans Finset.card_image_le (hk c hcF)
  refine ⟨A, hvA, hA_card, fun π hlast halt => ?_⟩
  rcases halt with ⟨z'', hz''S, hseen_ag, hz''v⟩
  have hz''F : CNF.eval F z'' = true := (Finset.mem_filter.mp hz''S).2
  have hc_z'' : Clause.eval c z'' = true := (cnf_eval_true_iff F z'').mp hz''F c hcF
  rcases (clause_eval_true_iff c z'').mp hc_z'' with ⟨lit, hlit_c, hlit_z''⟩
  have hlit_eq : z' lit.1 = z'' lit.1 := by
    by_cases hlv : lit.1 = v
    · rw [hlv]
      simp [z', hz''v]
    · have hmemA : lit.1 ∈ A := Finset.mem_image_of_mem Prod.fst hlit_c
      have hle : (pos π lit.1).1 ≤ (pos π v).1 := hlast lit.1 hmemA
      have hne_pos : (pos π lit.1).1 ≠ (pos π v).1 := fun h =>
        hlv (pos_injective π (Fin.ext h))
      have hlt : (pos π lit.1).1 < (pos π v).1 := by omega
      have hmem_seen : lit.1 ∈ seenBefore π v := by
        rw [seenBefore, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      dsimp [z']
      rw [Function.update_of_ne hlv, hseen_ag lit.1 hmem_seen]
  have : Clause.eval c z' = true :=
    (clause_eval_true_iff c z').mpr ⟨lit, hlit_c, hlit_eq.trans hlit_z''⟩
  rw [hc_false] at this
  cases this

/-- Finite uniform Jensen inequality for `Real.exp`, proved directly from `1 + x ≤ exp x`. -/
private lemma exp_avg_le_avg_exp {β : Type*} (G : Finset β) (hG : G.Nonempty) (f : β → ℝ) :
    Real.exp ((∑ g ∈ G, f g) / (G.card : ℝ)) ≤
      (∑ g ∈ G, Real.exp (f g)) / (G.card : ℝ) := by
  have hpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
  have hne : (G.card : ℝ) ≠ 0 := ne_of_gt hpos
  set μ := (∑ g ∈ G, f g) / (G.card : ℝ)
  have hpt : ∀ g ∈ G, Real.exp μ * (1 + (f g - μ)) ≤ Real.exp (f g) := by
    intro g _
    have h1 := Real.add_one_le_exp (f g - μ)
    have hexp_pos : 0 < Real.exp μ := Real.exp_pos μ
    calc
      Real.exp μ * (1 + (f g - μ))
          = (f g - μ + 1) * Real.exp μ := by ring
      _ ≤ Real.exp (f g - μ) * Real.exp μ := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      _ = Real.exp (f g - μ + μ) := (Real.exp_add _ _).symm
      _ = Real.exp (f g) := by ring_nf
  have hsum := Finset.sum_le_sum hpt
  have hLHS : ∑ g ∈ G, Real.exp μ * (1 + (f g - μ)) = (G.card : ℝ) * Real.exp μ := by
    have hμ : (G.card : ℝ) * μ = ∑ g ∈ G, f g := mul_div_cancel₀ _ hne
    calc
      ∑ g ∈ G, Real.exp μ * (1 + (f g - μ))
          = Real.exp μ * ∑ g ∈ G, ((1 - μ) + f g) := by
              rw [← Finset.mul_sum]
              refine congrArg (Real.exp μ * ·) (Finset.sum_congr rfl fun g _ => by ring)
      _ = Real.exp μ * ((G.card : ℝ) * (1 - μ) + ∑ g ∈ G, f g) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = Real.exp μ * ((G.card : ℝ) - (G.card : ℝ) * μ + ∑ g ∈ G, f g) := by ring
      _ = Real.exp μ * (G.card : ℝ) := by rw [hμ]; ring
      _ = (G.card : ℝ) * Real.exp μ := by ring
  rw [hLHS] at hsum
  exact (le_div_iff₀' hpos).mpr hsum

/-- Expected log-weight formula for a mixed `(1, 0)` or `(0, 1)` coordinate pair. -/
private noncomputable def L10 (k : ℕ) (q1 q2 : ℝ) : ℝ :=
  (1 / 2) * (Real.log q1 + Real.log (1 - q2) + Real.log (1 - q1)) +
    (1 / (k : ℝ)) * (-Real.log (1 - q2))

/-- Expected log-weight formula for a `(1, 1)` coordinate pair (`0 < q2 ≤ q1 < 1`). -/
private noncomputable def L11 (k : ℕ) (q1 q2 : ℝ) : ℝ :=
  Real.log q1 + Real.log q2 +
    2 * (((k : ℝ) * (-Real.log q2) + (-Real.log q1)) / ((k : ℝ) * ((k : ℝ) + 1)))

private lemma bonus_monotone_in_width {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₁₂ : C₁ ≤ C₂) :
    ((k : ℝ) * C₂ + C₁) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      ((r : ℝ) * C₂ + C₁) / ((r : ℝ) * ((r : ℝ) + 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by
    have : 1 ≤ k := le_trans hr1 hrk
    positivity
  rw [div_le_div_iff₀ hk_pos hr_pos]
  have hr_le_k : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
  have hdiff :
      ((r : ℝ) * C₂ + C₁) * ((k : ℝ) * ((k : ℝ) + 1)) -
        ((k : ℝ) * C₂ + C₁) * ((r : ℝ) * ((r : ℝ) + 1)) =
        ((k : ℝ) - (r : ℝ)) * ((r : ℝ) * (k : ℝ) * C₂ + ((k : ℝ) + (r : ℝ) + 1) * C₁) := by
    ring
  have hnonneg :
      0 ≤ ((k : ℝ) - (r : ℝ)) * ((r : ℝ) * (k : ℝ) * C₂ + ((k : ℝ) + (r : ℝ) + 1) * C₁) := by
    apply mul_nonneg (by linarith)
    have hC₂ : 0 ≤ C₂ := le_trans hC₁ hC₁₂
    positivity
  linarith

/-- Per-coordinate expected log-weight lower bound under uniform random variable orderings. -/
private lemma coord_avg_log_ge {n k : ℕ} (hk1 : 1 ≤ k) {F : CNF n} (hkF : CNF.IsKCNF k F)
    (hcons : ∀ z' : Assign n, CNF.eval F z' = true → innerProduct n z' = true)
    {q1 q2 : ℝ} (hq2_pos : 0 < q2) (hq21 : q2 ≤ q1) (hq1_lt : q1 < 1)
    {z : Assign n} (hz : z ∈ SolNoZZ F) (i : Fin n) :
    let G := (Finset.univ : Finset (Equiv.Perm (Fin (2 * n))))
    (if (z (i, false) && z (i, true)) = true then L11 k q1 q2 else L10 k q1 q2) ≤
      (∑ π ∈ G,
        (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
         Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) /
        (G.card : ℝ) := by
  intro G
  have hq1_pos : 0 < q1 := lt_of_lt_of_le hq2_pos hq21
  have hq2_lt : q2 < 1 := lt_of_le_of_lt hq21 hq1_lt
  have hq1_01 : 0 ≤ q1 ∧ q1 ≤ 1 := ⟨le_of_lt hq1_pos, le_of_lt hq1_lt⟩
  have hq2_01 : 0 ≤ q2 ∧ q2 ≤ 1 := ⟨le_of_lt hq2_pos, le_of_lt hq2_lt⟩
  have hq1_open : 0 < q1 ∧ q1 < 1 := ⟨hq1_pos, hq1_lt⟩
  have hq2_open : 0 < q2 ∧ q2 < 1 := ⟨hq2_pos, hq2_lt⟩
  have hz_noZZ : z ∈ NoZeroZero n := (Finset.mem_filter.mp hz).1
  have hG_card : G.card = Fintype.card (Equiv.Perm (Fin (2 * n))) := Finset.card_univ
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
    rw [hG_card]
    exact Nat.cast_pos.mpr Fintype.card_pos
  -- Pointwise decomposition `log (stepWeight v) = log (branchProb v) + (if ¬HasAltExt then -log (branchProb v) else 0)`:
  let S := SolNoZZ F
  let bp (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n) : ℝ :=
    branchProb q1 q2 (seenBefore π v) v z
  let swt (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n) : ℝ :=
    stepWeight S q1 q2 (seenBefore π v) v z
  let gain (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n) : ℝ :=
    if HasAltExt S (seenBefore π v) v z then 0 else -Real.log (bp π v)
  have hlog_eq : ∀ (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n),
      Real.log (swt π v) = Real.log (bp π v) + gain π v := by
    intro π v
    dsimp [swt, gain, bp, stepWeight]
    split_ifs <;> simp
  have hgain_nonneg : ∀ (π : Equiv.Perm (Fin (2 * n))) (v : CoordVar n),
      0 ≤ gain π v := by
    intro π v
    dsimp [gain]
    split_ifs
    · exact le_rfl
    · have hpos := branchProb_pos_of_noZZ hq1_open hq2_open (seenBefore π v) v hz_noZZ
      have hle1 := (branchProb_nonneg_le_one hq1_01 hq2_01 (seenBefore π v) v z).2
      have : Real.log (bp π v) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
      linarith
  let u : CoordVar n := (i, false)
  let w : CoordVar n := (i, true)
  have huw_ne : u ≠ w := by simp [u, w]
  have hpu : partner u = w := by simp [partner, u, w]
  have hpw : partner w = u := by simp [partner, u, w]
  -- Helper: ordering between `u` and `w` is complementary (`w ∈ seenBefore π u ↔ ¬(pos π u < pos π w)`):
  have horder_iff : ∀ π : Equiv.Perm (Fin (2 * n)),
      (w ∈ seenBefore π u ↔ (pos π w).1 < (pos π u).1) ∧
      (u ∈ seenBefore π w ↔ (pos π u).1 < (pos π w).1) ∧
      ((pos π w).1 < (pos π u).1 ↔ ¬ ((pos π u).1 < (pos π w).1)) := by
    intro π
    refine ⟨by simp [seenBefore], by simp [seenBefore], ?_⟩
    have hne : (pos π u).1 ≠ (pos π w).1 := fun h => huw_ne (pos_injective π (Fin.ext h))
    omega
  -- Split into `(1, 1)` vs mixed `(1, 0) / (0, 1)`:
  by_cases h11 : (z u && z w) = true
  · -- Case `(1, 1)`: `z u = true` and `z w = true`
    simp only [show (z (i, false) && z (i, true)) = true from h11, ↓reduceIte]
    have hzu : z u = true := by cases h1 : z u <;> cases h2 : z w <;> simp_all
    have hzw : z w = true := by cases h1 : z u <;> cases h2 : z w <;> simp_all
    -- Baseline `log (bp π u) + log (bp π w) = log q1 + log q2` for EVERY `π ∈ G`!
    have hbase_11 : ∀ π : Equiv.Perm (Fin (2 * n)),
        Real.log (bp π u) + Real.log (bp π w) = Real.log q1 + Real.log q2 := by
      intro π
      rcases horder_iff π with ⟨hw_in, hu_in, hcomp⟩
      dsimp [bp, branchProb]
      rw [hpu, hpw, hzu, hzw]
      by_cases hlt : (pos π u).1 < (pos π w).1
      · have h1 : w ∉ seenBefore π u := by rw [hw_in, hcomp]; exact not_not.mpr hlt
        have h2 : u ∈ seenBefore π w := hu_in.mpr hlt
        simp [h1, h2]
      · have h1 : w ∈ seenBefore π u := hw_in.mpr (hcomp.mpr hlt)
        have h2 : u ∉ seenBefore π w := fun h => hlt (hu_in.mp h)
        simp [h1, h2]; ring
    -- Single-variable bonus lower bound for any `v ∈ {u, w}` with `z v = true` and `z (partner v) = true`:
    have hsingle_11 : ∀ v : CoordVar n, z v = true → z (partner v) = true →
        (((k : ℝ) * (-Real.log q2) + (-Real.log q1)) / ((k : ℝ) * ((k : ℝ) + 1))) * (G.card : ℝ) ≤
          ∑ π ∈ G, gain π v := by
      intro v hzv hzpv
      obtain ⟨A, hvA, hAk, hforce⟩ := exists_crit_varset hkF hcons hz hzpv
      set r := A.card
      have hr1 : 1 ≤ r := Finset.card_pos.mpr ⟨v, hvA⟩
      have hC₁ : 0 ≤ -Real.log q1 := by
        have := Real.log_nonpos (le_of_lt hq1_pos) (le_of_lt hq1_lt); linarith
      have hC₁₂ : -Real.log q1 ≤ -Real.log q2 := by
        have := Real.log_le_log hq2_pos hq21; linarith
      have hmono := bonus_monotone_in_width hr1 hAk hC₁ hC₁₂
      by_cases hpA : partner v ∈ A
      · -- Partner is in `A`: whenever `IsLastIn π A v`, `partner v ∈ seenBefore π v`, saving `-log q2`!
        let E := G.filter (fun π => IsLastIn π A v)
        have hE_card : (r : ℝ) * (E.card : ℝ) = (G.card : ℝ) := by
          have := card_isLastIn A hvA
          rw [← hG_card] at this
          exact_mod_cast this
        have hpt_E : ∀ π ∈ E, -Real.log q2 ≤ gain π v := by
          intro π hπ
          have hlast : IsLastIn π A v := (Finset.mem_filter.mp hπ).2
          have hno_alt : ¬ HasAltExt S (seenBefore π v) v z := hforce π hlast
          have hp_seen : partner v ∈ seenBefore π v := by
            have hle := hlast (partner v) hpA
            have hne : (pos π (partner v)).1 ≠ (pos π v).1 := fun h =>
              partner_ne v (pos_injective π (Fin.ext h))
            simp only [seenBefore, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          dsimp [gain, bp, branchProb]
          simp only [hno_alt, ↓reduceIte]
          simp [hp_seen, hzpv, hzv]
        have hsum_E : (E.card : ℝ) * (-Real.log q2) ≤ ∑ π ∈ G, gain π v := by
          calc
            (E.card : ℝ) * (-Real.log q2)
                = ∑ _π ∈ E, (-Real.log q2) := by simp [nsmul_eq_mul]
            _ ≤ ∑ π ∈ E, gain π v := Finset.sum_le_sum hpt_E
            _ ≤ ∑ π ∈ G, gain π v :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun π _ _ => hgain_nonneg π v)
        have hr_le :
            (((r : ℝ) * (-Real.log q2) + (-Real.log q1)) / ((r : ℝ) * ((r : ℝ) + 1))) *
                (G.card : ℝ) ≤
              (E.card : ℝ) * (-Real.log q2) := by
          rw [← hE_card]
          have hr_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
          have hE_nonneg : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
          have hdiff :
              (E.card : ℝ) * (-Real.log q2) * ((r : ℝ) * ((r : ℝ) + 1)) -
                ((r : ℝ) * (-Real.log q2) + (-Real.log q1)) * ((r : ℝ) * (E.card : ℝ)) =
                (r : ℝ) * (E.card : ℝ) * ((-Real.log q2) - (-Real.log q1)) := by ring
          have : 0 ≤ (r : ℝ) * (E.card : ℝ) * ((-Real.log q2) - (-Real.log q1)) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hmono (le_of_lt hG_pos)) (le_trans hr_le hsum_E)
      · -- Partner is NOT in `A`: split `E = {IsLastIn π A v}` into `E₁ = {IsLastIn π (insert (partner v) A) v}` and `E₂ = E \ E₁`:
        let B := insert (partner v) A
        have hB_card : B.card = r + 1 := Finset.card_insert_of_notMem hpA
        have hvB : v ∈ B := Finset.mem_insert_of_mem hvA
        let E := G.filter (fun π => IsLastIn π A v)
        let E₁ := G.filter (fun π => IsLastIn π B v)
        let E₂ := E \ E₁
        have hE₁_sub : E₁ ⊆ E := by
          intro π hπ
          simp only [E₁, E, Finset.mem_filter] at hπ ⊢
          exact ⟨hπ.1, fun x hx => hπ.2 x (Finset.mem_insert_of_mem hx)⟩
        have hE_card : (r : ℝ) * (E.card : ℝ) = (G.card : ℝ) := by
          have := card_isLastIn A hvA
          rw [← hG_card] at this
          exact_mod_cast this
        have hE₁_card : ((r : ℝ) + 1) * (E₁.card : ℝ) = (G.card : ℝ) := by
          have := card_isLastIn B hvB
          rw [hB_card, ← hG_card] at this
          exact_mod_cast this
        have hE₂_add : (E₂.card : ℝ) + (E₁.card : ℝ) = (E.card : ℝ) := by
          have := Finset.card_sdiff_add_card_eq_card hE₁_sub
          exact_mod_cast this
        have hpt_E₁ : ∀ π ∈ E₁, -Real.log q2 ≤ gain π v := by
          intro π hπ
          have hlastB : IsLastIn π B v := (Finset.mem_filter.mp hπ).2
          have hlastA : IsLastIn π A v := (Finset.mem_filter.mp (hE₁_sub hπ)).2
          have hno_alt : ¬ HasAltExt S (seenBefore π v) v z := hforce π hlastA
          have hp_seen : partner v ∈ seenBefore π v := by
            have hle := hlastB (partner v) (Finset.mem_insert_self _ _)
            have hne : (pos π (partner v)).1 ≠ (pos π v).1 := fun h =>
              partner_ne v (pos_injective π (Fin.ext h))
            simp only [seenBefore, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          dsimp [gain, bp, branchProb]
          simp only [hno_alt, ↓reduceIte]
          simp [hp_seen, hzpv, hzv]
        have hpt_E₂ : ∀ π ∈ E₂, -Real.log q1 ≤ gain π v := by
          intro π hπ
          rcases Finset.mem_sdiff.mp hπ with ⟨hπE, hπnotE₁⟩
          have hlastA : IsLastIn π A v := (Finset.mem_filter.mp hπE).2
          have hno_alt : ¬ HasAltExt S (seenBefore π v) v z := hforce π hlastA
          have hp_not_seen : partner v ∉ seenBefore π v := by
            intro hp_in
            apply hπnotE₁
            simp only [E₁, Finset.mem_filter]
            refine ⟨(Finset.mem_filter.mp hπE).1, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · have := (Finset.mem_filter.mp hp_in).2
              omega
            · exact hlastA x hxA
          dsimp [gain, bp, branchProb]
          simp only [hno_alt, ↓reduceIte]
          simp [hp_not_seen, hzv]
        have hdisj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
        have hunion_sub : E₁ ∪ E₂ ⊆ G := by
          have : E₁ ∪ E₂ = E := Finset.union_sdiff_of_subset hE₁_sub
          rw [this]
          exact Finset.filter_subset _ _
        have hsum_split :
            (E₁.card : ℝ) * (-Real.log q2) + (E₂.card : ℝ) * (-Real.log q1) ≤
              ∑ π ∈ G, gain π v := by
          calc
            (E₁.card : ℝ) * (-Real.log q2) + (E₂.card : ℝ) * (-Real.log q1)
                = (∑ _π ∈ E₁, (-Real.log q2)) + (∑ _π ∈ E₂, (-Real.log q1)) := by
                    simp [nsmul_eq_mul]
            _ ≤ (∑ π ∈ E₁, gain π v) + (∑ π ∈ E₂, gain π v) :=
                    add_le_add (Finset.sum_le_sum hpt_E₁) (Finset.sum_le_sum hpt_E₂)
            _ = ∑ π ∈ E₁ ∪ E₂, gain π v := (Finset.sum_union hdisj).symm
            _ ≤ ∑ π ∈ G, gain π v :=
                    Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
                      (fun π _ _ => hgain_nonneg π v)
        have hexact :
            (((r : ℝ) * (-Real.log q2) + (-Real.log q1)) / ((r : ℝ) * ((r : ℝ) + 1))) *
                (G.card : ℝ) =
              (E₁.card : ℝ) * (-Real.log q2) + (E₂.card : ℝ) * (-Real.log q1) := by
          have hr_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by positivity
          rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hr_pos)]
          -- Multiply `hE₂_add` by `r * (r + 1)` using `hE_card` and `hE₁_card`:
          have hE₁_mul : (r : ℝ) * ((r : ℝ) + 1) * (E₁.card : ℝ) = (r : ℝ) * (G.card : ℝ) := by
            calc
              (r : ℝ) * ((r : ℝ) + 1) * (E₁.card : ℝ)
                  = (r : ℝ) * (((r : ℝ) + 1) * (E₁.card : ℝ)) := by ring
              _ = (r : ℝ) * (G.card : ℝ) := by rw [hE₁_card]
          have hE₂_mul : (r : ℝ) * ((r : ℝ) + 1) * (E₂.card : ℝ) = (G.card : ℝ) := by
            have hE_mul : (r : ℝ) * ((r : ℝ) + 1) * (E.card : ℝ) =
                ((r : ℝ) + 1) * (G.card : ℝ) := by
              calc
                (r : ℝ) * ((r : ℝ) + 1) * (E.card : ℝ)
                    = ((r : ℝ) + 1) * ((r : ℝ) * (E.card : ℝ)) := by ring
                _ = ((r : ℝ) + 1) * (G.card : ℝ) := by rw [hE_card]
            nlinarith
          calc
            ((r : ℝ) * (-Real.log q2) + (-Real.log q1)) * (G.card : ℝ)
                = ((r : ℝ) * (G.card : ℝ)) * (-Real.log q2) +
                    (G.card : ℝ) * (-Real.log q1) := by ring
            _ = ((r : ℝ) * ((r : ℝ) + 1) * (E₁.card : ℝ)) * (-Real.log q2) +
                  ((r : ℝ) * ((r : ℝ) + 1) * (E₂.card : ℝ)) * (-Real.log q1) := by
                  rw [← hE₁_mul, ← hE₂_mul]
            _ = ((E₁.card : ℝ) * (-Real.log q2) + (E₂.card : ℝ) * (-Real.log q1)) *
                  ((r : ℝ) * ((r : ℝ) + 1)) := by ring
        rw [← hexact] at hsum_split
        exact le_trans (mul_le_mul_of_nonneg_right hmono (le_of_lt hG_pos)) hsum_split
    have hgu := hsingle_11 u hzu (by rwa [hpu])
    have hgw := hsingle_11 w hzw (by rwa [hpw])
    rw [le_div_iff₀ hG_pos]
    calc
      L11 k q1 q2 * (G.card : ℝ)
          = (G.card : ℝ) * (Real.log q1 + Real.log q2) +
              (((k : ℝ) * (-Real.log q2) + (-Real.log q1)) / ((k : ℝ) * ((k : ℝ) + 1))) *
                (G.card : ℝ) +
              (((k : ℝ) * (-Real.log q2) + (-Real.log q1)) / ((k : ℝ) * ((k : ℝ) + 1))) *
                (G.card : ℝ) := by
              unfold L11; ring
      _ ≤ (∑ π ∈ G, (Real.log (bp π u) + Real.log (bp π w))) +
            (∑ π ∈ G, gain π u) + (∑ π ∈ G, gain π w) := by
            have hsum_base :
                ∑ π ∈ G, (Real.log (bp π u) + Real.log (bp π w)) =
                  (G.card : ℝ) * (Real.log q1 + Real.log q2) := by
              calc
                ∑ π ∈ G, (Real.log (bp π u) + Real.log (bp π w))
                    = ∑ _π ∈ G, (Real.log q1 + Real.log q2) :=
                      Finset.sum_congr rfl fun π _ => hbase_11 π
                _ = (G.card : ℝ) * (Real.log q1 + Real.log q2) := by rw [Finset.sum_const, nsmul_eq_mul]
            linarith
      _ = ∑ π ∈ G, (Real.log (swt π u) + Real.log (swt π w)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [hlog_eq π u, hlog_eq π w]; ring
  · -- Mixed case `(1, 0)` or `(0, 1)`: exactly one of `u, w` is `true` and the other is `false`!
    have h11_false : (z (i, false) && z (i, true)) = false := Bool.eq_false_iff.mpr h11
    simp only [h11_false, Bool.false_eq_true, ↓reduceIte]
    have hno := (Finset.mem_filter.mp hz_noZZ).2 i
    -- Identify the `true` variable `v_one` and `false` variable `v_zero`:
    have hex_pair :
        ∃ (v₁ v₀ : CoordVar n),
          v₁ ≠ v₀ ∧ partner v₁ = v₀ ∧ partner v₀ = v₁ ∧
          z v₁ = true ∧ z v₀ = false ∧
          (∀ π, Real.log (swt π u) + Real.log (swt π w) =
            Real.log (swt π v₁) + Real.log (swt π v₀)) := by
      cases hzu : z u <;> cases hzw : z w
      · exfalso; dsimp [u, w] at hzu hzw; simp [hzu, hzw] at hno
      · exact ⟨w, u, huw_ne.symm, hpw, hpu, hzw, hzu, fun π => add_comm _ _⟩
      · exact ⟨u, w, huw_ne, hpu, hpw, hzu, hzw, fun _ => rfl⟩
      · exfalso; simp [hzu, hzw] at h11
    obtain ⟨v₁, v₀, hv_ne, hp₁, hp₀, hzv₁, hzv₀, hswap_sum⟩ := hex_pair
    -- 1. Baseline sum over `G`:
    let G_1before0 := G.filter (fun π => (pos π v₁).1 < (pos π v₀).1)
    let G_0before1 := G.filter (fun π => ¬ ((pos π v₁).1 < (pos π v₀).1))
    have hhalf1 : 2 * G_1before0.card = G.card := by
      rw [hG_card]
      exact card_first_of_pair hv_ne
    have hpart_G : G_1before0.card + G_0before1.card = G.card :=
      Finset.card_filter_add_card_filter_not _
    have hhalf0 : 2 * G_0before1.card = G.card := by omega
    have hG_union : G = G_1before0 ∪ G_0before1 := by
      ext π
      simp only [G, G_1before0, G_0before1, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]
      exact em _
    have hG_disj : Disjoint G_1before0 G_0before1 := by
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hbase_10 :
        ∑ π ∈ G, (Real.log (bp π v₁) + Real.log (bp π v₀)) =
          (G.card : ℝ) * ((1 / 2) * (Real.log q1 + Real.log (1 - q2) + Real.log (1 - q1))) := by
      have h_on_1 : ∀ π ∈ G_1before0,
          Real.log (bp π v₁) + Real.log (bp π v₀) = Real.log q1 + Real.log (1 - q2) := by
        intro π hπ
        have hlt : (pos π v₁).1 < (pos π v₀).1 := (Finset.mem_filter.mp hπ).2
        have hnot0 : v₀ ∉ seenBefore π v₁ := by simp [seenBefore]; omega
        have hin1 : v₁ ∈ seenBefore π v₀ := by
          rw [seenBefore, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hlt⟩
        dsimp [bp, branchProb]
        rw [hp₁, hp₀, hzv₁, hzv₀]
        simp [hnot0, hin1]
      have h_on_0 : ∀ π ∈ G_0before1,
          Real.log (bp π v₁) + Real.log (bp π v₀) = Real.log (1 - q1) := by
        intro π hπ
        have hge : ¬ ((pos π v₁).1 < (pos π v₀).1) := (Finset.mem_filter.mp hπ).2
        have hne_p : (pos π v₁).1 ≠ (pos π v₀).1 := fun h =>
          hv_ne (pos_injective π (Fin.ext h))
        have hlt : (pos π v₀).1 < (pos π v₁).1 := by omega
        have hin0 : v₀ ∈ seenBefore π v₁ := by
          rw [seenBefore, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hlt⟩
        have hnot1 : v₁ ∉ seenBefore π v₀ := by simp [seenBefore]; omega
        dsimp [bp, branchProb]
        rw [hp₁, hp₀, hzv₁, hzv₀]
        simp [hin0, hnot1]
      have hc1 : (G_1before0.card : ℝ) = (G.card : ℝ) / 2 := by
        have : (2 : ℝ) * (G_1before0.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hhalf1
        linarith
      have hc0 : (G_0before1.card : ℝ) = (G.card : ℝ) / 2 := by
        have : (2 : ℝ) * (G_0before1.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hhalf0
        linarith
      calc
        ∑ π ∈ G, (Real.log (bp π v₁) + Real.log (bp π v₀))
            = (∑ π ∈ G_1before0, (Real.log (bp π v₁) + Real.log (bp π v₀))) +
              (∑ π ∈ G_0before1, (Real.log (bp π v₁) + Real.log (bp π v₀))) := by
                conv_lhs => rw [hG_union]
                exact Finset.sum_union hG_disj
        _ = (∑ _π ∈ G_1before0, (Real.log q1 + Real.log (1 - q2))) +
            (∑ _π ∈ G_0before1, Real.log (1 - q1)) := by
              rw [Finset.sum_congr rfl h_on_1, Finset.sum_congr rfl h_on_0]
        _ = (G_1before0.card : ℝ) * (Real.log q1 + Real.log (1 - q2)) +
            (G_0before1.card : ℝ) * Real.log (1 - q1) := by
              rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ = (G.card : ℝ) * ((1 / 2) * (Real.log q1 + Real.log (1 - q2) + Real.log (1 - q1))) := by
              rw [hc1, hc0]; ring
    -- 2. Bonus on `v₀` (since `z (partner v₀) = z v₁ = true`, `v₀` is sensitive!):
    have hzpv₀ : z (partner v₀) = true := by rwa [hp₀]
    obtain ⟨A, hv₀A, hAk, hforce⟩ := exists_crit_varset hkF hcons hz hzpv₀
    let E := G.filter (fun π => IsLastIn π A v₀)
    have hr1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨v₀, hv₀A⟩
    have hE_card : (A.card : ℝ) * (E.card : ℝ) = (G.card : ℝ) := by
      have := card_isLastIn A hv₀A
      rw [← hG_card] at this
      exact_mod_cast this
    have hpt_E : ∀ π ∈ E, -Real.log (1 - q2) ≤ gain π v₀ := by
      intro π hπ
      have hlast : IsLastIn π A v₀ := (Finset.mem_filter.mp hπ).2
      have hno_alt : ¬ HasAltExt S (seenBefore π v₀) v₀ z := hforce π hlast
      dsimp [gain, bp, branchProb]
      simp only [hno_alt, ↓reduceIte]
      rw [hp₀, hzv₁, hzv₀]
      by_cases hp_in : v₁ ∈ seenBefore π v₀
      · simp [hp_in]
      · simp only [hp_in, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
        have : Real.log (1 - q1) ≤ Real.log (1 - q2) :=
          Real.log_le_log (by linarith) (by linarith)
        linarith
    have hgain_v₀ : ((1 / (k : ℝ)) * (-Real.log (1 - q2))) * (G.card : ℝ) ≤
        ∑ π ∈ G, gain π v₀ := by
      have hlog_pos : 0 ≤ -Real.log (1 - q2) := by
        have := Real.log_nonpos (by linarith) (by linarith : 1 - q2 ≤ 1)
        linarith
      have hcard_ge : (G.card : ℝ) / (k : ℝ) ≤ (E.card : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        rw [div_le_iff₀ hk_pos, ← hE_card, mul_comm (E.card : ℝ) (k : ℝ)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAk) (Nat.cast_nonneg _)
      calc
        ((1 / (k : ℝ)) * (-Real.log (1 - q2))) * (G.card : ℝ)
            = ((G.card : ℝ) / (k : ℝ)) * (-Real.log (1 - q2)) := by ring
        _ ≤ (E.card : ℝ) * (-Real.log (1 - q2)) :=
              mul_le_mul_of_nonneg_right hcard_ge hlog_pos
        _ = ∑ _π ∈ E, (-Real.log (1 - q2)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ π ∈ E, gain π v₀ := Finset.sum_le_sum hpt_E
        _ ≤ ∑ π ∈ G, gain π v₀ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun π _ _ => hgain_nonneg π v₀)
    have hgain_v₁ : 0 ≤ ∑ π ∈ G, gain π v₁ :=
      Finset.sum_nonneg fun π _ => hgain_nonneg π v₁
    rw [le_div_iff₀ hG_pos]
    calc
      L10 k q1 q2 * (G.card : ℝ)
          = (G.card : ℝ) * ((1 / 2) * (Real.log q1 + Real.log (1 - q2) + Real.log (1 - q1))) +
              ((1 / (k : ℝ)) * (-Real.log (1 - q2))) * (G.card : ℝ) := by
              unfold L10; ring
      _ ≤ (∑ π ∈ G, (Real.log (bp π v₁) + Real.log (bp π v₀))) +
            (∑ π ∈ G, gain π v₁) + (∑ π ∈ G, gain π v₀) := by linarith
      _ = ∑ π ∈ G, (Real.log (swt π v₁) + Real.log (swt π v₀)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [hlog_eq π v₁, hlog_eq π v₀]; ring
      _ = ∑ π ∈ G, (Real.log (swt π u) + Real.log (swt π w)) :=
            Finset.sum_congr rfl fun π _ => (hswap_sum π).symm

end CoordBound

section MainLower

private def pairWt (w10 w11 : ℝ) (bx by_ : Bool) : ℝ :=
  if bx then (if by_ then w11 else w10) else (if by_ then w10 else 0)

private def assignWt {n : ℕ} (w10 w11 : ℝ) (z : Assign n) : ℝ :=
  ∏ i : Fin n, pairWt w10 w11 (z (i, false)) (z (i, true))

private lemma assignWt_nonneg {n : ℕ} {w10 w11 : ℝ} (h10 : 0 ≤ w10) (h11 : 0 ≤ w11)
    (z : Assign n) : 0 ≤ assignWt w10 w11 z := by
  apply Finset.prod_nonneg
  intro i _
  unfold pairWt
  split_ifs <;> linarith

private lemma assignWt_eq_zero_of_not_noZZ {n : ℕ} (w10 w11 : ℝ) {z : Assign n}
    (hz : z ∉ NoZeroZero n) : assignWt w10 w11 z = 0 := by
  simp only [NoZeroZero, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hz
  rcases hz with ⟨i, hnot⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases hx : z (i, false) <;> cases hy : z (i, true)
  · simp [pairWt]
  · exfalso; exact hnot (Or.inr hy)
  · exfalso; exact hnot (Or.inl hx)
  · exfalso; exact hnot (Or.inl hx)

/-- Key per-CNF inequality: for every consistent `k`-CNF `F` and `0 < q2 ≤ q1 < 1`,
`∑ z ∈ SolNoZZ F, assignWt (exp L10) (exp L11) z ≤ 1`. -/
private lemma sum_solNoZZ_assignWt_le_one {n k : ℕ} (hk1 : 1 ≤ k) {F : CNF n}
    (hkF : CNF.IsKCNF k F)
    (hcons : ∀ z' : Assign n, CNF.eval F z' = true → innerProduct n z' = true)
    {q1 q2 : ℝ} (hq2_pos : 0 < q2) (hq21 : q2 ≤ q1) (hq1_lt : q1 < 1) :
    ∑ z ∈ SolNoZZ F, assignWt (Real.exp (L10 k q1 q2)) (Real.exp (L11 k q1 q2)) z ≤ 1 := by
  let G := (Finset.univ : Finset (Equiv.Perm (Fin (2 * n))))
  have hG_ne : G.Nonempty := ⟨1, Finset.mem_univ 1⟩
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_ne.card_pos
  have hq1_pos : 0 < q1 := lt_of_lt_of_le hq2_pos hq21
  have hq2_lt : q2 < 1 := lt_of_le_of_lt hq21 hq1_lt
  have hq1_01 : 0 ≤ q1 ∧ q1 ≤ 1 := ⟨le_of_lt hq1_pos, le_of_lt hq1_lt⟩
  have hq2_01 : 0 ≤ q2 ∧ q2 ≤ 1 := ⟨le_of_lt hq2_pos, le_of_lt hq2_lt⟩
  have hq1_open : 0 < q1 ∧ q1 < 1 := ⟨hq1_pos, hq1_lt⟩
  have hq2_open : 0 < q2 ∧ q2 < 1 := ⟨hq2_pos, hq2_lt⟩
  -- Pointwise: for each `z ∈ SolNoZZ F`, `assignWt z ≤ (∑ π ∈ G, leafWeight ... π z) / G.card`:
  have hpt : ∀ z ∈ SolNoZZ F,
      assignWt (Real.exp (L10 k q1 q2)) (Real.exp (L11 k q1 q2)) z ≤
        (∑ π ∈ G, leafWeight (SolNoZZ F) q1 q2 π z) / (G.card : ℝ) := by
    intro z hz
    have hz_noZZ : z ∈ NoZeroZero n := (Finset.mem_filter.mp hz).1
    have hpair_eq : ∀ i : Fin n,
        pairWt (Real.exp (L10 k q1 q2)) (Real.exp (L11 k q1 q2)) (z (i, false)) (z (i, true)) =
          Real.exp (if (z (i, false) && z (i, true)) = true then L11 k q1 q2 else L10 k q1 q2) := by
      intro i
      have hno := (Finset.mem_filter.mp hz_noZZ).2 i
      cases hx : z (i, false) <;> cases hy : z (i, true)
      · exfalso; simp [hx, hy] at hno
      · simp [pairWt]
      · simp [pairWt]
      · simp [pairWt]
    have hprod_exp :
        assignWt (Real.exp (L10 k q1 q2)) (Real.exp (L11 k q1 q2)) z =
          Real.exp (∑ i : Fin n,
            (if (z (i, false) && z (i, true)) = true then L11 k q1 q2 else L10 k q1 q2)) := by
      unfold assignWt
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => hpair_eq i
    have hleaf_exp : ∀ π : Equiv.Perm (Fin (2 * n)),
        leafWeight (SolNoZZ F) q1 q2 π z =
          Real.exp (∑ i : Fin n,
            (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
             Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) := by
      intro π
      unfold leafWeight
      have hprod_split :
          (∏ v : CoordVar n, stepWeight (SolNoZZ F) q1 q2 (seenBefore π v) v z) =
            ∏ i : Fin n,
              (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z *
               stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.prod_bool, mul_comm]
      rw [hprod_split, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hp1 := stepWeight_pos_of_noZZ (SolNoZZ F) hq1_open hq2_open (seenBefore π (i, false)) (i, false) hz_noZZ
      have hp2 := stepWeight_pos_of_noZZ (SolNoZZ F) hq1_open hq2_open (seenBefore π (i, true)) (i, true) hz_noZZ
      rw [Real.exp_add, Real.exp_log hp1, Real.exp_log hp2]
    have hsum_coord :
        ∑ i : Fin n, (if (z (i, false) && z (i, true)) = true then L11 k q1 q2 else L10 k q1 q2) ≤
          (∑ π ∈ G, ∑ i : Fin n,
            (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
             Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) /
            (G.card : ℝ) := by
      calc
        ∑ i : Fin n, (if (z (i, false) && z (i, true)) = true then L11 k q1 q2 else L10 k q1 q2)
            ≤ ∑ i : Fin n,
                (∑ π ∈ G,
                  (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
                   Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) /
                  (G.card : ℝ) :=
              Finset.sum_le_sum fun i _ =>
                coord_avg_log_ge hk1 hkF hcons hq2_pos hq21 hq1_lt hz i
        _ = (∑ i : Fin n, ∑ π ∈ G,
              (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
               Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) /
              (G.card : ℝ) := by simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ = (∑ π ∈ G, ∑ i : Fin n,
              (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
               Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) /
              (G.card : ℝ) := by rw [Finset.sum_comm]
    rw [hprod_exp]
    calc
      Real.exp (∑ i : Fin n,
          (if (z (i, false) && z (i, true)) = true then L11 k q1 q2 else L10 k q1 q2))
          ≤ Real.exp ((∑ π ∈ G, ∑ i : Fin n,
              (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
               Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z))) /
              (G.card : ℝ)) := Real.exp_le_exp.mpr hsum_coord
      _ ≤ (∑ π ∈ G, Real.exp (∑ i : Fin n,
              (Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, false)) (i, false) z) +
               Real.log (stepWeight (SolNoZZ F) q1 q2 (seenBefore π (i, true)) (i, true) z)))) /
              (G.card : ℝ) := exp_avg_le_avg_exp G hG_ne _
      _ = (∑ π ∈ G, leafWeight (SolNoZZ F) q1 q2 π z) / (G.card : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun π _ => (hleaf_exp π).symm
  calc
    ∑ z ∈ SolNoZZ F, assignWt (Real.exp (L10 k q1 q2)) (Real.exp (L11 k q1 q2)) z
        ≤ ∑ z ∈ SolNoZZ F, (∑ π ∈ G, leafWeight (SolNoZZ F) q1 q2 π z) / (G.card : ℝ) :=
          Finset.sum_le_sum hpt
    _ = (∑ z ∈ SolNoZZ F, ∑ π ∈ G, leafWeight (SolNoZZ F) q1 q2 π z) / (G.card : ℝ) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (∑ π ∈ G, ∑ z ∈ SolNoZZ F, leafWeight (SolNoZZ F) q1 q2 π z) / (G.card : ℝ) := by
          rw [Finset.sum_comm]
    _ ≤ (∑ _π ∈ G, (1 : ℝ)) / (G.card : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hG_pos)
          exact Finset.sum_le_sum fun π _ => sum_leafWeight_le_one (SolNoZZ F) hq1_01 hq2_01 π
    _ = 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact div_self (ne_of_gt hG_pos)

/-- Splitting equivalence `Assign (n + 1) ≃ (Bool × Bool) × Assign n`. -/
private def assignSuccEquiv (n : ℕ) : Assign (n + 1) ≃ (Bool × Bool) × Assign n where
  toFun z := ((z (0, false), z (0, true)), fun v => z (v.1.succ, v.2))
  invFun p v := Fin.cases (if v.2 then p.1.2 else p.1.1) (fun j => p.2 (j, v.2)) v.1
  left_inv z := by
    funext ⟨i, b⟩
    refine Fin.cases ?_ (fun j => rfl) i
    cases b <;> rfl
  right_inv p := by
    rcases p with ⟨⟨bx, by_⟩, z'⟩
    ext <;> rfl

/-- Exact algebraic evaluation of `2 * ∑_{IP_n(z) = true} assignWt w10 w11 z`. -/
private lemma two_mul_sum_ip_assignWt (w10 w11 : ℝ) :
    ∀ n : ℕ,
      2 * (∑ z ∈ (Finset.univ : Finset (Assign n)).filter (fun z => innerProduct n z = true),
            assignWt w10 w11 z) =
        (2 * w10 + w11) ^ n - (2 * w10 - w11) ^ n := by
  have hplus_minus : ∀ n : ℕ,
      (∑ z : Assign n, assignWt w10 w11 z = (2 * w10 + w11) ^ n) ∧
      (∑ z : Assign n, (if innerProduct n z = true then (-1 : ℝ) else 1) * assignWt w10 w11 z =
        (2 * w10 - w11) ^ n) := by
    intro n
    induction n with
    | zero =>
      let z0 : Assign 0 := fun v => Fin.elim0 v.1
      have hcard1 : ∀ z : Assign 0, z = z0 := by
        intro z; funext ⟨i, _⟩; exact Fin.elim0 i
      have huniv : (Finset.univ : Finset (Assign 0)) = {z0} := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact hcard1 z
      have hip0 : innerProduct 0 z0 = false := rfl
      have hwt0 : assignWt w10 w11 z0 = 1 := by simp [assignWt]
      rw [huniv]
      simp [hip0, hwt0]
    | succ n ih =>
      let e := (assignSuccEquiv n).symm
      have hwt_succ : ∀ (bx by_ : Bool) (z' : Assign n),
          assignWt w10 w11 (e ((bx, by_), z')) =
            pairWt w10 w11 bx by_ * assignWt w10 w11 z' := by
        intro bx by_ z'
        unfold assignWt
        rw [Fin.prod_univ_succ]
        rfl
      have hip_succ : ∀ (bx by_ : Bool) (z' : Assign n),
          (if innerProduct (n + 1) (e ((bx, by_), z')) = true then (-1 : ℝ) else 1) =
            (if (bx && by_) = true then (-1 : ℝ) else 1) *
              (if innerProduct n z' = true then (-1 : ℝ) else 1) := by
        intro bx by_ z'
        let S_succ := (Finset.univ : Finset (Fin (n + 1))).filter (fun i =>
          (e ((bx, by_), z') (i, false) && e ((bx, by_), z') (i, true)) = true)
        let S_tail := (Finset.univ : Finset (Fin n)).filter (fun j =>
          (z' (j, false) && z' (j, true)) = true)
        have hcard_rel : S_succ.card = (if (bx && by_) = true then 1 else 0) + S_tail.card := by
          have hsum1 : S_succ.card =
              ∑ i : Fin (n + 1), (if (e ((bx, by_), z') (i, false) &&
                e ((bx, by_), z') (i, true)) = true then 1 else 0) := by
            dsimp [S_succ]; rw [Finset.card_filter]
          rw [hsum1, Fin.sum_univ_succ]
          have h0 : (e ((bx, by_), z') (0, false) && e ((bx, by_), z') (0, true)) = (bx && by_) := rfl
          have htail : (∑ j : Fin n, (if (e ((bx, by_), z') (j.succ, false) &&
              e ((bx, by_), z') (j.succ, true)) = true then 1 else 0)) = S_tail.card := by
            dsimp [S_tail]; rw [Finset.card_filter]; rfl
          rw [h0, htail]
        have hip_L : innerProduct (n + 1) (e ((bx, by_), z')) = (S_succ.card % 2 == 1) := rfl
        have hip_R : innerProduct n z' = (S_tail.card % 2 == 1) := rfl
        rw [hip_L, hip_R, hcard_rel]
        cases hbb : (bx && by_)
        · simp
        · simp only [↓reduceIte, beq_iff_eq]
          by_cases hodd : S_tail.card % 2 = 1
          · have hnot : ¬ ((1 + S_tail.card) % 2 = 1) := by omega
            simp [hodd, hnot]
          · have hyes : (1 + S_tail.card) % 2 = 1 := by omega
            simp [hodd, hyes]
      constructor
      · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        calc
          ∑ p : Bool × Bool, ∑ z' : Assign n, assignWt w10 w11 (e (p, z'))
              = ∑ p : Bool × Bool, pairWt w10 w11 p.1 p.2 * (∑ z' : Assign n, assignWt w10 w11 z') := by
                  refine Finset.sum_congr rfl fun ⟨bx, by_⟩ _ => ?_
                  dsimp only
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z' _ => hwt_succ bx by_ z'
          _ = (∑ p : Bool × Bool, pairWt w10 w11 p.1 p.2) * (2 * w10 + w11) ^ n := by
                  rw [ih.1, ← Finset.sum_mul]
          _ = (2 * w10 + w11) ^ (n + 1) := by
                  rw [Fintype.sum_prod_type]
                  simp only [Fintype.sum_bool, pairWt, pow_succ]
                  norm_num
                  ring
      · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        calc
          ∑ p : Bool × Bool, ∑ z' : Assign n,
              (if innerProduct (n + 1) (e (p, z')) = true then (-1 : ℝ) else 1) *
                assignWt w10 w11 (e (p, z'))
              = ∑ p : Bool × Bool,
                  ((if (p.1 && p.2) = true then (-1 : ℝ) else 1) * pairWt w10 w11 p.1 p.2) *
                    (∑ z' : Assign n,
                      (if innerProduct n z' = true then (-1 : ℝ) else 1) * assignWt w10 w11 z') := by
                  refine Finset.sum_congr rfl fun ⟨bx, by_⟩ _ => ?_
                  dsimp only
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z' _ => ?_
                  rw [hip_succ bx by_ z', hwt_succ bx by_ z']
                  ring
          _ = (∑ p : Bool × Bool,
                (if (p.1 && p.2) = true then (-1 : ℝ) else 1) * pairWt w10 w11 p.1 p.2) *
                (2 * w10 - w11) ^ n := by
                  rw [ih.2, ← Finset.sum_mul]
          _ = (2 * w10 - w11) ^ (n + 1) := by
                  rw [Fintype.sum_prod_type]
                  simp only [Fintype.sum_bool, pairWt, pow_succ]
                  norm_num
                  ring
  intro n
  obtain ⟨hp, hm⟩ := hplus_minus n
  rw [← hp, ← hm, ← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hip : innerProduct n z = true
  · simp [hip]; ring
  · simp [hip]

/-- Parametric master lower bound for any `0 < q2 ≤ q1 < 1` and `k ≥ 1`. -/
private lemma parametric_sigma3_lower {n k : ℕ} (hk1 : 1 ≤ k)
    (C : Sigma3Circuit n) (hkC : C.IsSigma3K k) (hcomp : C.ComputesIP n)
    {q1 q2 : ℝ} (hq2_pos : 0 < q2) (hq21 : q2 ≤ q1) (hq1_lt : q1 < 1) :
    let w10 := Real.exp (L10 k q1 q2)
    let w11 := Real.exp (L11 k q1 q2)
    (2 * w10 + w11) ^ n - (2 * w10 - w11) ^ n ≤ 2 * (C.length : ℝ) := by
  intro w10 w11
  have hw10 : 0 ≤ w10 := le_of_lt (Real.exp_pos _)
  have hw11 : 0 ≤ w11 := le_of_lt (Real.exp_pos _)
  -- Every `F ∈ C` is consistent with `innerProduct n`:
  have hF_cons : ∀ F ∈ C, ∀ z : Assign n, CNF.eval F z = true → innerProduct n z = true := by
    intro F hFC z hFz
    rw [← hcomp z]
    unfold Sigma3Circuit.eval
    exact List.any_eq_true.mpr ⟨F, hFC, hFz⟩
  -- Every `z` with `innerProduct n z = true` and `z ∈ NoZeroZero n` lies in `SolNoZZ F` for some `F ∈ C`:
  let IP1 := (Finset.univ : Finset (Assign n)).filter (fun z => innerProduct n z = true)
  have hlist_cover :
      ∀ (ls : List (CNF n)) (S : Finset (Assign n)),
        (∀ z ∈ S, z ∉ NoZeroZero n ∨ ∃ F ∈ ls, z ∈ SolNoZZ F) →
        ∑ z ∈ S, assignWt w10 w11 z ≤ (ls.map (fun F => ∑ z ∈ SolNoZZ F, assignWt w10 w11 z)).sum := by
    intro ls
    induction ls with
    | nil =>
      intro S hcov
      simp only [List.map_nil, List.sum_nil]
      have hzero : ∀ z ∈ S, assignWt w10 w11 z = 0 := by
        intro z hz
        rcases hcov z hz with hnot | ⟨_, hmem, _⟩
        · exact assignWt_eq_zero_of_not_noZZ w10 w11 hnot
        · cases hmem
      rw [Finset.sum_eq_zero hzero]
    | cons F Fs ih =>
      intro S hcov
      simp only [List.map_cons, List.sum_cons]
      let S_F := S ∩ SolNoZZ F
      let S_rem := S \ SolNoZZ F
      have hunion : S = S_F ∪ S_rem := by
        ext z
        by_cases hzF : z ∈ SolNoZZ F <;> simp [S_F, S_rem, hzF]
      have hdisj : Disjoint S_F S_rem := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hS_F_le : ∑ z ∈ S_F, assignWt w10 w11 z ≤ ∑ z ∈ SolNoZZ F, assignWt w10 w11 z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun z _ _ => assignWt_nonneg hw10 hw11 z)
      have hS_rem_cov : ∀ z ∈ S_rem, z ∉ NoZeroZero n ∨ ∃ F' ∈ Fs, z ∈ SolNoZZ F' := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hznotF⟩
        rcases hcov z hzS with hnot | ⟨F', hF'mem, hzF'⟩
        · exact Or.inl hnot
        · rcases List.mem_cons.mp hF'mem with rfl | hF'Fs
          · exact False.elim (hznotF hzF')
          · exact Or.inr ⟨F', hF'Fs, hzF'⟩
      calc
        ∑ z ∈ S, assignWt w10 w11 z
            = (∑ z ∈ S_F, assignWt w10 w11 z) + (∑ z ∈ S_rem, assignWt w10 w11 z) := by
                conv_lhs => rw [hunion]
                exact Finset.sum_union hdisj
        _ ≤ (∑ z ∈ SolNoZZ F, assignWt w10 w11 z) +
            (List.map (fun G => ∑ z ∈ SolNoZZ G, assignWt w10 w11 z) Fs).sum :=
              add_le_add hS_F_le (ih S_rem hS_rem_cov)
  have hIP1_cov : ∀ z ∈ IP1, z ∉ NoZeroZero n ∨ ∃ F ∈ C, z ∈ SolNoZZ F := by
    intro z hz
    by_cases hno : z ∈ NoZeroZero n
    · right
      have hip : innerProduct n z = true := (Finset.mem_filter.mp hz).2
      rw [← hcomp z] at hip
      rcases List.any_eq_true.mp hip with ⟨F, hFC, hFz⟩
      exact ⟨F, hFC, Finset.mem_filter.mpr ⟨hno, hFz⟩⟩
    · exact Or.inl hno
  have hlist_le_len :
      ∀ ls : List (CNF n),
        (∀ F ∈ ls, ∑ z ∈ SolNoZZ F, assignWt w10 w11 z ≤ 1) →
        (ls.map (fun F => ∑ z ∈ SolNoZZ F, assignWt w10 w11 z)).sum ≤ (ls.length : ℝ) := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons F Fs ih =>
      intro hle
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hF : ∑ z ∈ SolNoZZ F, assignWt w10 w11 z ≤ 1 := hle F List.mem_cons_self
      have hFs := ih (fun G hG => hle G (List.mem_cons_of_mem F hG))
      linarith
  have hsum_le : ∑ z ∈ IP1, assignWt w10 w11 z ≤ (C.length : ℝ) := by
    calc
      ∑ z ∈ IP1, assignWt w10 w11 z
          ≤ (C.map (fun F => ∑ z ∈ SolNoZZ F, assignWt w10 w11 z)).sum :=
            hlist_cover C IP1 hIP1_cov
      _ ≤ (C.length : ℝ) := by
            apply hlist_le_len C
            intro F hFC
            exact sum_solNoZZ_assignWt_le_one hk1 (hkC F hFC) (hF_cons F hFC) hq2_pos hq21 hq1_lt
  rw [← two_mul_sum_ip_assignWt w10 w11 n]
  linarith

/-- Concrete `k = 3` lower bound specialization (`q1 = q2 = 5 / 7`). -/
theorem innerProduct_sigma3_three_lower_proof {n : ℕ} (_hn : 1 ≤ n)
    (C : Sigma3Circuit n) (hk : C.IsSigma3K 3) (hcomp : C.ComputesIP n) :
    ((13717 : ℝ) / 10000) ^ n - ((1 : ℝ) / 10) ^ n ≤ 2 * (C.length : ℝ) := by
  have hparam := parametric_sigma3_lower (by omega : 1 ≤ 3) C hk hcomp
    (q1 := (5 : ℝ) / 7) (q2 := (5 : ℝ) / 7) (by norm_num) (le_refl _) (by norm_num)
  dsimp only at hparam
  set w10 := Real.exp (L10 3 ((5 : ℝ) / 7) ((5 : ℝ) / 7))
  set w11 := Real.exp (L11 3 ((5 : ℝ) / 7) ((5 : ℝ) / 7))
  have hw10_pos : 0 < 2 * w10 := by positivity
  have hw11_pos : 0 < w11 := Real.exp_pos _
  -- Compute `(2 * w10) ^ 6 = 128000 / 823543` and `w11 ^ 3 = 625 / 2401`:
  have hw10_pow6 : (2 * w10) ^ 6 = (128000 : ℝ) / 823543 := by
    have h6 : w10 ^ 6 = Real.exp (6 * L10 3 ((5 : ℝ) / 7) ((5 : ℝ) / 7)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_eq : 6 * L10 3 ((5 : ℝ) / 7) ((5 : ℝ) / 7) =
        3 * Real.log ((5 : ℝ) / 7) + 4 * Real.log ((2 : ℝ) / 7) := by
      unfold L10
      have hsub : (1 : ℝ) - 5 / 7 = 2 / 7 := by norm_num
      rw [hsub]
      norm_num
      ring
    have heval : Real.exp (3 * Real.log ((5 : ℝ) / 7) + 4 * Real.log ((2 : ℝ) / 7)) =
        ((5 : ℝ) / 7) ^ 3 * ((2 : ℝ) / 7) ^ 4 := by
      rw [Real.exp_add]
      have p1 : Real.exp (3 * Real.log ((5 : ℝ) / 7)) = ((5 : ℝ) / 7) ^ 3 := by
        have := Real.exp_nat_mul (Real.log ((5 : ℝ) / 7)) 3
        rw [Real.exp_log (by norm_num)] at this
        simpa using this
      have p2 : Real.exp (4 * Real.log ((2 : ℝ) / 7)) = ((2 : ℝ) / 7) ^ 4 := by
        have := Real.exp_nat_mul (Real.log ((2 : ℝ) / 7)) 4
        rw [Real.exp_log (by norm_num)] at this
        simpa using this
      rw [p1, p2]
    calc
      (2 * w10) ^ 6 = 64 * w10 ^ 6 := by ring
      _ = 64 * (((5 : ℝ) / 7) ^ 3 * ((2 : ℝ) / 7) ^ 4) := by rw [h6, hexp_eq, heval]
      _ = (128000 : ℝ) / 823543 := by norm_num
  have hw11_pow3 : w11 ^ 3 = (625 : ℝ) / 2401 := by
    have h3 : w11 ^ 3 = Real.exp (3 * L11 3 ((5 : ℝ) / 7) ((5 : ℝ) / 7)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_eq : 3 * L11 3 ((5 : ℝ) / 7) ((5 : ℝ) / 7) = 4 * Real.log ((5 : ℝ) / 7) := by
      unfold L11; norm_num; ring
    rw [h3, hexp_eq]
    have := Real.exp_nat_mul (Real.log ((5 : ℝ) / 7)) 4
    rw [Real.exp_log (by norm_num)] at this
    calc
      Real.exp (4 * Real.log ((5 : ℝ) / 7)) = ((5 : ℝ) / 7) ^ 4 := by simpa using this
      _ = (625 : ℝ) / 2401 := by norm_num
  -- Rational enclosures `2933 / 4000 ≤ 2 * w10 ≤ 36663 / 50000` and `1277 / 2000 ≤ w11 ≤ 63851 / 100000`:
  have ha_lo : (2933 : ℝ) / 4000 ≤ 2 * w10 := by
    by_contra! hlt
    have : (2 * w10) ^ 6 < ((2933 : ℝ) / 4000) ^ 6 :=
      pow_lt_pow_left₀ hlt (le_of_lt hw10_pos) (by omega)
    rw [hw10_pow6] at this
    norm_num at this
  have ha_hi : 2 * w10 ≤ (36663 : ℝ) / 50000 := by
    by_contra! hgt
    have : ((36663 : ℝ) / 50000) ^ 6 < (2 * w10) ^ 6 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [hw10_pow6] at this
    norm_num at this
  have hb_lo : (1277 : ℝ) / 2000 ≤ w11 := by
    by_contra! hlt
    have : w11 ^ 3 < ((1277 : ℝ) / 2000) ^ 3 :=
      pow_lt_pow_left₀ hlt (le_of_lt hw11_pos) (by omega)
    rw [hw11_pow3] at this
    norm_num at this
  have hb_hi : w11 ≤ (63851 : ℝ) / 100000 := by
    by_contra! hgt
    have : ((63851 : ℝ) / 100000) ^ 3 < w11 ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [hw11_pow3] at this
    norm_num at this
  have hsum_ge : (13717 : ℝ) / 10000 ≤ 2 * w10 + w11 := by linarith
  have hdiff_nonneg : 0 ≤ 2 * w10 - w11 := by linarith
  have hdiff_le : 2 * w10 - w11 ≤ (1 : ℝ) / 10 := by linarith
  have hpow_sum : ((13717 : ℝ) / 10000) ^ n ≤ (2 * w10 + w11) ^ n :=
    pow_le_pow_left₀ (by norm_num) hsum_ge n
  have hpow_diff : (2 * w10 - w11) ^ n ≤ ((1 : ℝ) / 10) ^ n :=
    pow_le_pow_left₀ hdiff_nonneg hdiff_le n
  linarith

/-- Universal `k ≥ 2` lower bound specialization (`q1 = 3 / 4`, `q2 = 2 / 3`). -/
theorem innerProduct_sigma3_all_k_lower_proof {k n : ℕ} (hk2 : 2 ≤ k) (_hn : 1 ≤ n)
    (C : Sigma3Circuit n) (hk : C.IsSigma3K k) (hcomp : C.ComputesIP n) :
    (2 : ℝ) ^ (((13 : ℝ) * (n : ℝ)) / ((10 : ℝ) * (k : ℝ))) - ((3 : ℝ) / 8) ^ n ≤
      2 * (C.length : ℝ) := by
  have hparam := parametric_sigma3_lower (by omega : 1 ≤ k) C hk hcomp
    (q1 := (3 : ℝ) / 4) (q2 := (2 : ℝ) / 3) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hparam
  set w10 := Real.exp (L10 k ((3 : ℝ) / 4) ((2 : ℝ) / 3))
  set w11 := Real.exp (L11 k ((3 : ℝ) / 4) ((2 : ℝ) / 3))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
  -- Simplify `L10` and `L11` at `(3/4, 2/3)`:
  let x : ℝ := Real.log 3 / (k : ℝ)
  let y : ℝ := 2 * ((k : ℝ) * Real.log ((3 : ℝ) / 2) + Real.log ((4 : ℝ) / 3)) /
    ((k : ℝ) * ((k : ℝ) + 1))
  have h2w10_eq : 2 * w10 = (1 / 2) * Real.exp x := by
    have hL10 : L10 k ((3 : ℝ) / 4) ((2 : ℝ) / 3) = -Real.log 4 + x := by
      unfold L10
      have h1 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
      have h2 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
      rw [h1, h2]
      have l1 : Real.log ((3 : ℝ) / 4) = Real.log 3 - Real.log 4 :=
        Real.log_div (by norm_num) (by norm_num)
      have l2 : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
        rw [one_div, Real.log_inv]
      have l3 : Real.log ((1 : ℝ) / 4) = -Real.log 4 := by
        rw [one_div, Real.log_inv]
      rw [l1, l2, l3]
      dsimp [x]; ring
    dsimp [w10]
    rw [hL10, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  have hw11_eq : w11 = (1 / 2) * Real.exp y := by
    have hL11 : L11 k ((3 : ℝ) / 4) ((2 : ℝ) / 3) = -Real.log 2 + y := by
      unfold L11
      have l1 : Real.log ((3 : ℝ) / 4) = -Real.log ((4 : ℝ) / 3) := by
        rw [← Real.log_inv]; norm_num
      have l2 : Real.log ((2 : ℝ) / 3) = -Real.log ((3 : ℝ) / 2) := by
        rw [← Real.log_inv]; norm_num
      have lsum : -Real.log ((4 : ℝ) / 3) + -Real.log ((3 : ℝ) / 2) = -Real.log 2 := by
        have hprod : Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) = Real.log 2 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        linarith
      rw [l1, l2]
      have hy_simp : 2 * (((k : ℝ) * - -Real.log ((3 : ℝ) / 2) + - -Real.log ((4 : ℝ) / 3)) /
          ((k : ℝ) * ((k : ℝ) + 1))) = y := by
        dsimp [y]; ring
      rw [hy_simp, lsum]
    dsimp [w11]
    rw [hL11, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  -- 1. Lower bound `2 * w10 + w11 ≥ 2 ^ (13 / (10 * k))`:
  have hmidpoint : Real.exp ((x + y) / 2) ≤ 2 * w10 + w11 := by
    rw [h2w10_eq, hw11_eq]
    have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2 := sq_nonneg _
    have hx2 : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hy2 : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hxy : Real.exp (x / 2) * Real.exp (y / 2) = Real.exp ((x + y) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hexpand :
        (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2 =
          Real.exp x + Real.exp y - 2 * Real.exp ((x + y) / 2) := by
      calc
        (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2
            = Real.exp (x / 2) ^ 2 + Real.exp (y / 2) ^ 2 -
                2 * (Real.exp (x / 2) * Real.exp (y / 2)) := by ring
        _ = Real.exp x + Real.exp y - 2 * Real.exp ((x + y) / 2) := by rw [hx2, hy2, hxy]
    linarith
  have hlog3_gt : (11 : ℝ) * Real.log 2 ≤ 7 * Real.log 3 := by
    have hpow : (2 : ℝ) ^ 11 ≤ (3 : ℝ) ^ 7 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hxy_ge : (13 : ℝ) / (10 * (k : ℝ)) * Real.log 2 ≤ (x + y) / 2 := by
    have hl32 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hl43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hxy_simp : (x + y) / 2 =
        ((3 * (k : ℝ) - 1) * Real.log 3 + (4 - 2 * (k : ℝ)) * Real.log 2) /
          (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
      dsimp [x, y]
      rw [hl32, hl43]
      have hdenom : (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp
      ring
    rw [hxy_simp]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdenom_pos : 0 < 2 * (k : ℝ) * ((k : ℝ) + 1) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    have h3k1 : 0 ≤ 3 * (k : ℝ) - 1 := by linarith
    -- Multiply by `7 * 10 * k`? Even simpler: substitute `7 * log 3 ≥ 11 * log 2` directly!
    have hstep1 :
        (11 * (3 * (k : ℝ) - 1) + 7 * (4 - 2 * (k : ℝ))) * Real.log 2 ≤
          7 * ((3 * (k : ℝ) - 1) * Real.log 3 + (4 - 2 * (k : ℝ)) * Real.log 2) := by
      have := mul_le_mul_of_nonneg_left hlog3_gt h3k1
      linarith
    have hstep2 :
        7 * (((13 : ℝ) / (10 * (k : ℝ)) * Real.log 2) * (2 * (k : ℝ) * ((k : ℝ) + 1))) ≤
          (11 * (3 * (k : ℝ) - 1) + 7 * (4 - 2 * (k : ℝ))) * Real.log 2 := by
      have hcancel : ((13 : ℝ) / (10 * (k : ℝ))) * (2 * (k : ℝ) * ((k : ℝ) + 1)) =
          (13 : ℝ) * ((k : ℝ) + 1) / 5 := by
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        field_simp
        ring
      have hlin : 7 * ((13 : ℝ) * ((k : ℝ) + 1) / 5) ≤
          11 * (3 * (k : ℝ) - 1) + 7 * (4 - 2 * (k : ℝ)) := by
        linarith
      calc
        7 * (((13 : ℝ) / (10 * (k : ℝ)) * Real.log 2) * (2 * (k : ℝ) * ((k : ℝ) + 1)))
            = (7 * (((13 : ℝ) / (10 * (k : ℝ))) * (2 * (k : ℝ) * ((k : ℝ) + 1)))) *
                Real.log 2 := by ring
        _ = (7 * ((13 : ℝ) * ((k : ℝ) + 1) / 5)) * Real.log 2 := by rw [hcancel]
        _ ≤ (11 * (3 * (k : ℝ) - 1) + 7 * (4 - 2 * (k : ℝ))) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hlin (le_of_lt hlog2_pos)
    linarith
  have hsum_pow :
      (2 : ℝ) ^ (((13 : ℝ) * (n : ℝ)) / ((10 : ℝ) * (k : ℝ))) ≤ (2 * w10 + w11) ^ n := by
    have hbase : (2 : ℝ) ^ ((13 : ℝ) / (10 * (k : ℝ))) ≤ 2 * w10 + w11 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
      exact le_trans (Real.exp_le_exp.mpr hxy_ge) hmidpoint
    have hrpow_n :
        (2 : ℝ) ^ (((13 : ℝ) * (n : ℝ)) / ((10 : ℝ) * (k : ℝ))) =
          ((2 : ℝ) ^ ((13 : ℝ) / (10 * (k : ℝ)))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hrpow_n]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase n
  -- 2. Upper bound `(2 * w10 - w11) ^ n ≤ (3 / 8) ^ n` via `1 / 2 ≤ 2 * w10 ≤ 7 / 8` and `1 / 2 ≤ w11 ≤ 7 / 8`:
  have hw10_bounds : (1 : ℝ) / 2 ≤ 2 * w10 ∧ 2 * w10 ≤ (7 : ℝ) / 8 := by
    rw [h2w10_eq]
    have hx_nonneg : 0 ≤ x := by
      dsimp [x]; exact div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hk_pos)
    have hx_le : x ≤ Real.log ((7 : ℝ) / 4) := by
      have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hx2 : x ≤ Real.log 3 / 2 := by
        dsimp [x]
        exact div_le_div_of_nonneg_left hlog3_pos (by norm_num) hk_ge2
      have h49 : Real.log 3 ≤ 2 * Real.log ((7 : ℝ) / 4) := by
        have : (3 : ℝ) ≤ ((7 : ℝ) / 4) ^ 2 := by norm_num
        have h := Real.log_le_log (by norm_num) this
        rw [Real.log_pow] at h; norm_num at h; exact h
      linarith
    constructor
    · have := Real.one_le_exp hx_nonneg; linarith
    · have := Real.exp_le_exp.mpr hx_le
      rw [Real.exp_log (by norm_num)] at this
      linarith
  have hw11_bounds : (1 : ℝ) / 2 ≤ w11 ∧ w11 ≤ (7 : ℝ) / 8 := by
    rw [hw11_eq]
    have hy_nonneg : 0 ≤ y := by
      dsimp [y]
      have l1 : 0 ≤ Real.log ((3 : ℝ) / 2) := Real.log_nonneg (by norm_num)
      have l2 : 0 ≤ Real.log ((4 : ℝ) / 3) := Real.log_nonneg (by norm_num)
      positivity
    have hy_le : y ≤ Real.log ((3 : ℝ) / 2) := by
      dsimp [y]
      have l_le : Real.log ((4 : ℝ) / 3) ≤ Real.log ((3 : ℝ) / 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      have hnum :
          2 * ((k : ℝ) * Real.log ((3 : ℝ) / 2) + Real.log ((4 : ℝ) / 3)) ≤
            Real.log ((3 : ℝ) / 2) * ((k : ℝ) * ((k : ℝ) + 1)) := by
        have l1 : 0 ≤ Real.log ((3 : ℝ) / 2) := Real.log_nonneg (by norm_num)
        have hquad : 2 * ((k : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hk_ge2 (by positivity)
        nlinarith
      exact (div_le_iff₀ (by positivity)).mpr hnum
    constructor
    · have := Real.one_le_exp hy_nonneg; linarith
    · have := Real.exp_le_exp.mpr hy_le
      rw [Real.exp_log (by norm_num)] at this
      linarith
  have habs_diff : |2 * w10 - w11| ≤ (3 : ℝ) / 8 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff_pow : (2 * w10 - w11) ^ n ≤ ((3 : ℝ) / 8) ^ n := by
    calc
      (2 * w10 - w11) ^ n ≤ |(2 * w10 - w11) ^ n| := le_abs_self _
      _ = |2 * w10 - w11| ^ n := abs_pow _ n
      _ ≤ ((3 : ℝ) / 8) ^ n := pow_le_pow_left₀ (abs_nonneg _) habs_diff n
  linarith

end MainLower

end TruthMines.Complexity.DepthThreeInnerProductCircuits
