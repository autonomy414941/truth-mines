module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Verification.KernelFixedPoint
public import TruthMines.Core.Verification.IntervalChainEngine

/-!
# Mathematical Soundness of the Interval-Chain and Balanced-Search Engine

Establishes Mathlib real-valued, order, and list-membership soundness for
`TruthMines.Core.IntervalChainEngine` and `TruthMines.Core.Verification.KernelFixedPoint.{minNat, natAbsDiff}`:

1. **`KernelFixedPoint` order and absolute-difference bridge lemmas**:
   `minNat_eq_min` and `natAbsDiff_cast`.
2. **1D contiguous, monotone-Pareto, and full-line interval covers**:
   `checkContiguousChain_cover_sound`, `checkMonotoneUpperChain_ray_sound`, and
   `checkFullLineChain_cover_sound`.
3. **Generic balanced binary search trees (`BalancedSearchTree`)**: `NodesIn`,
   `ofSortedList_nodesIn`, `lookupInterval_mem`, and `lookupBy_mem`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.IntervalChain

open TruthMines.Core.Verification.KernelFixedPoint (minNat natAbsDiff)

/-! ### `KernelFixedPoint` `minNat` and `natAbsDiff` Soundness -/

@[simp] theorem minNat_eq_min (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, Nat.min_eq_left h]
  · have hnb : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)
    rw [hnb]
    simp [Nat.min_eq_right (le_of_lt (Nat.lt_of_not_ge h))]

theorem natAbsDiff_cast (a b : ℕ) :
    ((natAbsDiff a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natAbsDiff
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

/-! ### Contiguous, Monotone-Pareto, and Full-Line Interval Cover Soundness -/

theorem checkContiguousChain_cover_sound {α : Type}
    {lo hi : α → ℕ} {valid : α → Bool} {scale : ℝ}
    {cs : List α} {cur target : ℕ}
    (hok : checkContiguousChain lo hi valid cs cur target = true)
    {t : ℝ} (hlo : (cur : ℝ) / scale ≤ t) (hhi : t < (target : ℝ) / scale) :
    ∃ c ∈ cs, valid c = true ∧
      ((lo c : ℕ) : ℝ) / scale ≤ t ∧ t ≤ ((hi c : ℕ) : ℝ) / scale := by
  induction cs generalizing cur with
  | nil =>
    simp only [checkContiguousChain, Nat.beq_eq] at hok
    subst hok
    linarith
  | cons c rest ih =>
    simp only [checkContiguousChain, Bool.and_eq_true, Nat.beq_eq] at hok
    rcases hok with ⟨⟨hka, hval⟩, hrest⟩
    subst hka
    rcases le_or_gt t (((hi c : ℕ) : ℝ) / scale) with hle | hgt
    · exact ⟨c, List.mem_cons_self, hval, hlo, hle⟩
    · obtain ⟨c', hc'_mem, hc'_ok⟩ := ih hrest hgt.le
      exact ⟨c', List.mem_cons_of_mem c hc'_mem, hc'_ok⟩

theorem checkMonotoneUpperChain_ray_sound {α : Type}
    {lo hi ub : α → ℕ} {tailFloor : ℕ}
    {xScale uScale : ℝ} (hu : 0 < uScale)
    {UpperAt : ℝ → ℝ → Prop}
    (hmono : ∀ {x u₁ u₂ : ℝ}, UpperAt x u₁ → u₁ ≤ u₂ → UpperAt x u₂)
    {bs : List α} {curK targetK prevUb : ℕ}
    (hchain : checkMonotoneUpperChain lo hi ub tailFloor bs curK targetK prevUb = true)
    (hcells : ∀ b ∈ bs, ∀ x : ℝ,
      ((lo b : ℕ) : ℝ) / xScale ≤ x → x ≤ ((hi b : ℕ) : ℝ) / xScale →
      UpperAt x (((ub b : ℕ) : ℝ) / uScale))
    (htail : ∀ x : ℝ, (targetK : ℝ) / xScale ≤ x → UpperAt x ((tailFloor : ℝ) / uScale)) :
    (∀ x : ℝ, (curK : ℝ) / xScale ≤ x → UpperAt x ((prevUb : ℝ) / uScale)) ∧
    (∀ b ∈ bs, ∀ x : ℝ,
      ((lo b : ℕ) : ℝ) / xScale ≤ x → UpperAt x (((ub b : ℕ) : ℝ) / uScale)) := by
  induction bs generalizing curK prevUb with
  | nil =>
    simp only [checkMonotoneUpperChain, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hchain
    rcases hchain with ⟨rfl, hub⟩
    refine ⟨fun x hx => hmono (htail x hx) ?_, fun _ hb => by simp at hb⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hub) hu.le
  | cons b rest ih =>
    simp only [checkMonotoneUpperChain, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq,
      Nat.ble_eq] at hchain
    rcases hchain with ⟨⟨⟨hka_eq, _⟩, hub_le⟩, hrest⟩
    have hih := ih hrest (fun b' hb' => hcells b' (List.mem_cons_of_mem b hb'))
    have hb_ray : ∀ x : ℝ,
        ((lo b : ℕ) : ℝ) / xScale ≤ x → UpperAt x (((ub b : ℕ) : ℝ) / uScale) := by
      intro x hx
      rcases le_total x (((hi b : ℕ) : ℝ) / xScale) with hle | hge
      · exact hcells b List.mem_cons_self x hx hle
      · exact hih.1 x hge
    refine ⟨fun x hx => ?_, fun b' hb' x hx => ?_⟩
    · rw [← hka_eq] at hx
      exact hmono (hb_ray x hx) (div_le_div_of_nonneg_right (by exact_mod_cast hub_le) hu.le)
    · rcases List.mem_cons.mp hb' with rfl | hmem
      · exact hb_ray x hx
      · exact hih.2 b' hmem x hx

private theorem checkFullLineChain_ray_sound {α : Type}
    {allowOverlap : Bool} {loEnd hiEnd : α → Option Int}
    {qCell : ℝ} (hq : 0 < qCell) (κ : ℝ) :
    ∀ (reach : Int) (certs : List α),
      checkFullLineChain allowOverlap loEnd hiEnd (some reach) certs = true →
      (reach : ℝ) / qCell < κ →
      ∃ c ∈ certs,
        (∀ loN : Int, loEnd c = some loN → (loN : ℝ) / qCell ≤ κ) ∧
        (∀ hiN : Int, hiEnd c = some hiN → κ ≤ (hiN : ℝ) / qCell)
  | _, [], h => by simp [checkFullLineChain] at h
  | reach, c :: rest, h => by
    intro hgt
    unfold checkFullLineChain at h
    cases hlo : loEnd c with
    | none => simp [hlo] at h
    | some loN =>
      cases hhi : hiEnd c with
      | none =>
        rw [hlo, hhi] at h
        have hlo_le : loN ≤ reach := by
          cases allowOverlap
          · cases rest with
            | nil => simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h; omega
            | cons _ _ => simp at h
          · simp only [↓reduceIte, decide_eq_true_eq] at h; exact h
        have hlo_div : (loN : ℝ) / qCell ≤ (reach : ℝ) / qCell :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlo_le) hq.le
        refine ⟨c, List.mem_cons_self, ?_, ?_⟩
        · intro lo' heq; rw [hlo] at heq; injection heq with h_eq; subst h_eq; linarith
        · intro hi' heq; rw [hhi] at heq; simp at heq
      | some hiN =>
        rw [hlo, hhi] at h
        by_cases hκ : κ ≤ (hiN : ℝ) / qCell
        · have hlo_le : loN ≤ reach := by
            cases allowOverlap
            · cases rest with
              | nil => simp at h
              | cons _ _ =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  decide_eq_true_eq] at h
                omega
            · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
              exact h.1.1
          have hlo_div : (loN : ℝ) / qCell ≤ (reach : ℝ) / qCell :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlo_le) hq.le
          refine ⟨c, List.mem_cons_self, ?_, ?_⟩
          · intro lo' heq; rw [hlo] at heq; injection heq with h_eq; subst h_eq; linarith
          · intro hi' heq; rw [hhi] at heq; injection heq with h_eq; subst h_eq; exact hκ
        · have hκ_gt : (hiN : ℝ) / qCell < κ := lt_of_not_ge hκ
          cases allowOverlap
          · cases rest with
            | nil => simp at h
            | cons nxt tail =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
              obtain ⟨c', hc'_mem, hc'_in⟩ :=
                checkFullLineChain_ray_sound hq κ hiN (nxt :: tail) h.2 hκ_gt
              exact ⟨c', List.mem_cons_of_mem c hc'_mem, hc'_in⟩
          · simp only [↓reduceIte, Bool.and_eq_true] at h
            set nextReach : Int := if decide (reach ≤ hiN) then hiN else reach
            have hnext_gt : (nextReach : ℝ) / qCell < κ := by
              dsimp only [nextReach]
              split_ifs <;> assumption
            obtain ⟨c', hc'_mem, hc'_in⟩ :=
              checkFullLineChain_ray_sound hq κ nextReach rest h.2 hnext_gt
            exact ⟨c', List.mem_cons_of_mem c hc'_mem, hc'_in⟩

theorem checkFullLineChain_cover_sound {α : Type}
    {allowOverlap : Bool} {loEnd hiEnd : α → Option Int}
    {qCell : ℝ} (hq : 0 < qCell) (κ : ℝ) (certs : List α)
    (hcov : checkFullLineChain allowOverlap loEnd hiEnd none certs = true) :
    ∃ c ∈ certs,
      (∀ loN : Int, loEnd c = some loN → (loN : ℝ) / qCell ≤ κ) ∧
      (∀ hiN : Int, hiEnd c = some hiN → κ ≤ (hiN : ℝ) / qCell) := by
  cases certs with
  | nil => simp [checkFullLineChain] at hcov
  | cons c0 rest =>
    unfold checkFullLineChain at hcov
    cases hlo : loEnd c0 with
    | some _ => simp [hlo] at hcov
    | none =>
      cases hhi : hiEnd c0 with
      | none => simp [hlo, hhi] at hcov
      | some hi0 =>
        rw [hlo, hhi] at hcov
        by_cases hκ : κ ≤ (hi0 : ℝ) / qCell
        · refine ⟨c0, List.mem_cons_self, ?_, ?_⟩
          · intro lo' heq; rw [hlo] at heq; simp at heq
          · intro hi' heq; rw [hhi] at heq; injection heq with h_eq; subst h_eq; exact hκ
        · obtain ⟨c', hc'_mem, hc'_in⟩ :=
            checkFullLineChain_ray_sound hq κ hi0 rest hcov (lt_of_not_ge hκ)
          exact ⟨c', List.mem_cons_of_mem c0 hc'_mem, hc'_in⟩

/-! ### `BalancedSearchTree` Membership Soundness -/

/-- Every node stored in `t` belongs to `xs`. -/
def BalancedSearchTree.NodesIn {α : Type} (xs : List α) : BalancedSearchTree α → Prop
  | .nil => True
  | .node v l r => v ∈ xs ∧ BalancedSearchTree.NodesIn xs l ∧ BalancedSearchTree.NodesIn xs r

theorem BalancedSearchTree.ofSortedList_nodesIn {α : Type} :
    ∀ (fuel : ℕ) (ys xs : List α),
      (∀ v ∈ ys, v ∈ xs) →
      BalancedSearchTree.NodesIn xs (BalancedSearchTree.ofSortedList fuel ys)
  | 0, _, _, _ => trivial
  | _ + 1, [], _, _ => trivial
  | fuel + 1, y :: ys, xs, hsub => by
    unfold BalancedSearchTree.ofSortedList
    dsimp only
    cases hdrop : List.drop ((y :: ys).length / 2) (y :: ys) with
    | nil => trivial
    | cons v right =>
      dsimp only [BalancedSearchTree.NodesIn]
      have hmem_drop : ∀ z ∈ v :: right, z ∈ y :: ys := by
        intro z hz; rw [← hdrop] at hz; exact List.mem_of_mem_drop hz
      refine ⟨hsub v (hmem_drop v List.mem_cons_self), ?_, ?_⟩
      · exact BalancedSearchTree.ofSortedList_nodesIn fuel _ xs
          (fun z hz => hsub z (List.mem_of_mem_take hz))
      · exact BalancedSearchTree.ofSortedList_nodesIn fuel right xs
          (fun z hz => hsub z (hmem_drop z (List.mem_cons_of_mem v hz)))

theorem BalancedSearchTree.lookupInterval_mem {α : Type} (lo hi : α → ℕ) :
    ∀ (t : BalancedSearchTree α) (xs : List α) (k0 : ℕ) (b : α),
      BalancedSearchTree.NodesIn xs t → t.lookupInterval lo hi k0 = some b → b ∈ xs
  | .nil, _, _, _, _, h => by simp [BalancedSearchTree.lookupInterval] at h
  | .node b0 l r, xs, k0, b, ⟨hb0, hl, hr⟩, h => by
    unfold BalancedSearchTree.lookupInterval at h
    split_ifs at h with h1 h2
    · exact BalancedSearchTree.lookupInterval_mem lo hi l xs k0 b hl h
    · simp only [Option.some.injEq] at h; subst h; exact hb0
    · exact BalancedSearchTree.lookupInterval_mem lo hi r xs k0 b hr h

theorem BalancedSearchTree.lookupBy_mem {α : Type} (cmp : α → Ordering) :
    ∀ (t : BalancedSearchTree α) (xs : List α) (v : α),
      BalancedSearchTree.NodesIn xs t → t.lookupBy cmp = some v → v ∈ xs
  | .nil, _, _, _, h => by simp [BalancedSearchTree.lookupBy] at h
  | .node a l r, xs, v, ⟨ha, hl, hr⟩, h => by
    unfold BalancedSearchTree.lookupBy at h
    cases hcmp : cmp a with
    | lt => simp only [hcmp] at h; exact BalancedSearchTree.lookupBy_mem cmp l xs v hl h
    | gt => simp only [hcmp] at h; exact BalancedSearchTree.lookupBy_mem cmp r xs v hr h
    | eq => simp only [hcmp, Option.some.injEq] at h; subst h; exact ha

end TruthMines.Core.Verification.IntervalChain
