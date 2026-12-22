import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TruthMines.RandomizedTarskiTripling.Main

/-!
# Unbounded-Horizon Strategies and Measure-Theoretic Random-Tape Lower Bounds

This module bridges unbounded-horizon adaptive online query strategies (which carry no a priori cap
on the number of oracle queries or on the number of random coins consumed) and the finite
`QueryTree` / `RandomizedQueryAlg` framework of `Basic.lean` and `Main.lean`:

1. `OnlineStrategy n d`: an arbitrary deterministic adaptive online strategy mapping any finite
   query-answer history `List (Grid n d × Grid n d)` either to a halting candidate fixed point
   `Sum.inl ans` or to a next oracle query `Sum.inr x`, with no predetermined depth bound.
2. `yao_exists_hard_instance_unbounded_tape`,
   `exists_unique_tarski_hard_instance_unbounded_tape`,
   `las_vegas_unbounded_tape_parametric_lower_bound`,
   `six_dim_las_vegas_unbounded_tape_cubic_lower_bound`,
   `las_vegas_unbounded_tape_tripling_lower_bound`, and their zero-error Las Vegas corollaries:
   extend all randomized dimension-tripling query lower bounds directly to arbitrary probability
   spaces `(Ω, μ)` (including infinite coin-stream spaces `Ω = (ℕ → Bool)`) and measurable families
   of unbounded-horizon online strategies `alg : Ω → OnlineStrategy n d` whose expected query cost
   is measured by the Lebesgue integral `∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ`.
-/

namespace TruthMines.RandomizedTarskiTripling

open MeasureTheory

/-- An unbounded-horizon deterministic adaptive online query strategy on `Grid n d`. Given the
ordered list of `(query, answer)` pairs observed so far, `Sum.inl ans` halts and outputs candidate
fixed point `ans`, while `Sum.inr x` issues the next oracle query at `x`. -/
abbrev OnlineStrategy (n d : ℕ) : Type :=
  List (Grid n d × Grid n d) → Grid n d ⊕ Grid n d

/-- Fuel-bounded execution of an `OnlineStrategy` on oracle `f` starting from history `hist`,
returning `some (ans, used)` if the strategy halts within `fuel` additional queries (making `used`
additional queries) and `none` otherwise. -/
def OnlineStrategy.runAux {n d : ℕ} (S : OnlineStrategy n d) (f : Grid n d → Grid n d) :
    ℕ → List (Grid n d × Grid n d) → Option (Grid n d × ℕ)
  | 0, hist =>
      match S hist with
      | .inl ans => some (ans, 0)
      | .inr _ => none
  | fuel + 1, hist =>
      match S hist with
      | .inl ans => some (ans, 0)
      | .inr x =>
          match S.runAux f fuel (hist ++ [(x, f x)]) with
          | none => none
          | some (ans, used) => some (ans, 1 + used)

/-- Number of oracle queries issued by `S` on `f` starting from `hist` before either halting or
exhausting `fuel` steps. -/
def OnlineStrategy.stepsAtAux {n d : ℕ} (S : OnlineStrategy n d) (f : Grid n d → Grid n d) :
    ℕ → List (Grid n d × Grid n d) → ℕ
  | 0, _ => 0
  | fuel + 1, hist =>
      match S hist with
      | .inl _ => 0
      | .inr x => 1 + S.stepsAtAux f fuel (hist ++ [(x, f x)])

/-- `S.SucceedsWithin f fuel` holds if `S` halts within `fuel` oracle queries on `f` and outputs a
fixed point of `f`. -/
def OnlineStrategy.SucceedsWithin {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) (fuel : ℕ) : Prop :=
  ∃ ans used, S.runAux f fuel [] = some (ans, used) ∧ f ans = ans

/-- `S.SucceedsOn f` holds if `S` halts in finitely many queries on `f` and outputs a fixed point
of `f`. -/
def OnlineStrategy.SucceedsOn {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) : Prop :=
  ∃ fuel, S.SucceedsWithin f fuel

/-- Extended-nonnegative-real total query count of `S` on `f` (`(used : ENNReal)` when `S` halts
after `used` queries, and `⊤` if `S` never halts on `f`). -/
noncomputable def OnlineStrategy.queriesUsedENNReal {n d : ℕ}
    (S : OnlineStrategy n d) (f : Grid n d → Grid n d) : ENNReal :=
  ⨆ fuel : ℕ, (S.stepsAtAux f fuel [] : ENNReal)

/-- Depth-`fuel` truncation of an `OnlineStrategy` into a finite `QueryTree n d` (defaulting to
`dflt` only on branches that have not halted after `fuel` queries). -/
def OnlineStrategy.toQueryTreeAux {n d : ℕ} (S : OnlineStrategy n d) (dflt : Grid n d) :
    ℕ → List (Grid n d × Grid n d) → QueryTree n d
  | 0, hist =>
      match S hist with
      | .inl ans => .leaf ans
      | .inr _ => .leaf dflt
  | fuel + 1, hist =>
      match S hist with
      | .inl ans => .leaf ans
      | .inr x => .query x (fun y => S.toQueryTreeAux dflt fuel (hist ++ [(x, y)]))

/-- Depth-`fuel` truncation of `S` starting from the empty history `[]`. -/
def OnlineStrategy.toQueryTree {n d : ℕ} (S : OnlineStrategy n d) (dflt : Grid n d)
    (fuel : ℕ) : QueryTree n d :=
  S.toQueryTreeAux dflt fuel []

/-! ## Basic Structural Properties of `OnlineStrategy` -/

lemma OnlineStrategy.stepsAtAux_le_fuel {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) :
    ∀ (fuel : ℕ) (hist : List (Grid n d × Grid n d)), S.stepsAtAux f fuel hist ≤ fuel
  | 0, _ => le_rfl
  | fuel + 1, hist => by
      simp only [OnlineStrategy.stepsAtAux]
      cases hS : S hist with
      | inl _ => simp
      | inr x =>
          simp only []
          have ih := S.stepsAtAux_le_fuel f fuel (hist ++ [(x, f x)])
          omega

lemma OnlineStrategy.runAux_mono {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) :
    ∀ {fuel₁ fuel₂ : ℕ} (_ : fuel₁ ≤ fuel₂) {hist : List (Grid n d × Grid n d)}
      {res : Grid n d × ℕ},
      S.runAux f fuel₁ hist = some res → S.runAux f fuel₂ hist = some res
  | 0, 0, _, _, _, hrun => hrun
  | 0, fuel₂ + 1, _, hist, res, hrun => by
      simp only [OnlineStrategy.runAux] at hrun ⊢
      cases hS : S hist <;> simp [hS] at hrun ⊢
      exact hrun
  | fuel₁ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | fuel₁ + 1, fuel₂ + 1, h, hist, res, hrun => by
      simp only [OnlineStrategy.runAux] at hrun ⊢
      cases hS : S hist with
      | inl ans =>
          simp [hS] at hrun ⊢
          exact hrun
      | inr x =>
          simp only [hS] at hrun ⊢
          cases hsub : S.runAux f fuel₁ (hist ++ [(x, f x)]) with
          | none => simp [hsub] at hrun
          | some p =>
              have hsub₂ := S.runAux_mono f (Nat.le_of_succ_le_succ h) hsub
              simp [hsub] at hrun
              simp [hsub₂, hrun]

lemma OnlineStrategy.succeedsWithin_mono {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) :
    S.SucceedsWithin f fuel₁ → S.SucceedsWithin f fuel₂ := by
  rintro ⟨ans, used, hrun, hfix⟩
  exact ⟨ans, used, S.runAux_mono f h hrun, hfix⟩

lemma OnlineStrategy.toQueryTreeAux_queriesUsed {n d : ℕ} (S : OnlineStrategy n d)
    (dflt : Grid n d) (f : Grid n d → Grid n d) :
    ∀ (fuel : ℕ) (hist : List (Grid n d × Grid n d)),
      (S.toQueryTreeAux dflt fuel hist).queriesUsed f = S.stepsAtAux f fuel hist
  | 0, hist => by
      simp only [OnlineStrategy.toQueryTreeAux, OnlineStrategy.stepsAtAux]
      cases S hist <;> rfl
  | fuel + 1, hist => by
      simp only [OnlineStrategy.toQueryTreeAux, OnlineStrategy.stepsAtAux]
      cases S hist with
      | inl _ => rfl
      | inr x =>
          simp only [QueryTree.queriesUsed]
          rw [S.toQueryTreeAux_queriesUsed dflt f fuel (hist ++ [(x, f x)])]

lemma OnlineStrategy.toQueryTree_queriesUsed {n d : ℕ} (S : OnlineStrategy n d)
    (dflt : Grid n d) (f : Grid n d → Grid n d) (fuel : ℕ) :
    (S.toQueryTree dflt fuel).queriesUsed f = S.stepsAtAux f fuel [] :=
  S.toQueryTreeAux_queriesUsed dflt f fuel []

lemma OnlineStrategy.toQueryTreeAux_eval_of_runAux {n d : ℕ} (S : OnlineStrategy n d)
    (dflt : Grid n d) (f : Grid n d → Grid n d) :
    ∀ (fuel : ℕ) (hist : List (Grid n d × Grid n d)) {ans : Grid n d} {used : ℕ},
      S.runAux f fuel hist = some (ans, used) →
      (S.toQueryTreeAux dflt fuel hist).eval f = ans
  | 0, hist, ans, used, hrun => by
      simp only [OnlineStrategy.runAux] at hrun
      simp only [OnlineStrategy.toQueryTreeAux]
      cases hS : S hist <;> simp [hS, QueryTree.eval] at hrun ⊢
      exact hrun.1
  | fuel + 1, hist, ans, used, hrun => by
      simp only [OnlineStrategy.runAux] at hrun
      simp only [OnlineStrategy.toQueryTreeAux]
      cases hS : S hist with
      | inl a =>
          simp [hS, QueryTree.eval] at hrun ⊢
          exact hrun.1
      | inr x =>
          simp only [hS, QueryTree.eval] at hrun ⊢
          cases hsub : S.runAux f fuel (hist ++ [(x, f x)]) with
          | none => simp [hsub] at hrun
          | some p =>
              simp only [hsub, Option.some.injEq, Prod.mk.injEq] at hrun
              rw [S.toQueryTreeAux_eval_of_runAux dflt f fuel _ hsub, hrun.1]

lemma OnlineStrategy.succeedsNat_toQueryTree_eq_one_of_succeedsWithin {n d : ℕ}
    (S : OnlineStrategy n d) (dflt : Grid n d) (f : Grid n d → Grid n d) {fuel : ℕ}
    (h : S.SucceedsWithin f fuel) :
    (S.toQueryTree dflt fuel).succeedsNat f = 1 := by
  rcases h with ⟨ans, used, hrun, hfix⟩
  unfold OnlineStrategy.toQueryTree QueryTree.succeedsNat
  rw [S.toQueryTreeAux_eval_of_runAux dflt f fuel [] hrun]
  simp only [hfix, ↓reduceIte]

/-! ## Measurability and `ENNReal` Summation Helpers for Unbounded Random Tapes -/

private lemma measurableSet_stepsAtAux_eq {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (f : Grid n d → Grid n d) :
    ∀ (fuel : ℕ) (hist : List (Grid n d × Grid n d)) (k : ℕ),
      MeasurableSet {ω : Ω | (alg ω).stepsAtAux f fuel hist = k}
  | 0, hist, 0 => by
      have : {ω : Ω | (alg ω).stepsAtAux f 0 hist = 0} = Set.univ := by
        ext ω; simp [OnlineStrategy.stepsAtAux]
      rw [this]; exact MeasurableSet.univ
  | 0, hist, k + 1 => by
      have : {ω : Ω | (alg ω).stepsAtAux f 0 hist = k + 1} = ∅ := by
        ext ω; simp [OnlineStrategy.stepsAtAux]
      rw [this]; exact MeasurableSet.empty
  | fuel + 1, hist, 0 => by
      have hEq :
          {ω : Ω | (alg ω).stepsAtAux f (fuel + 1) hist = 0} =
            ⋃ ans ∈ (Finset.univ : Finset (Grid n d)),
              {ω : Ω | alg ω hist = .inl ans} := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
        show (alg ω).stepsAtAux f (fuel + 1) hist = 0 ↔ ∃ ans, alg ω hist = .inl ans
        simp only [OnlineStrategy.stepsAtAux]
        cases h : alg ω hist with
        | inl a => simp
        | inr x => simp
      rw [hEq]
      exact Finset.measurableSet_biUnion Finset.univ fun ans _ => halg hist (.inl ans)
  | fuel + 1, hist, k + 1 => by
      have hEq :
          {ω : Ω | (alg ω).stepsAtAux f (fuel + 1) hist = k + 1} =
            ⋃ x ∈ (Finset.univ : Finset (Grid n d)),
              ({ω : Ω | alg ω hist = .inr x} ∩
                {ω : Ω | (alg ω).stepsAtAux f fuel (hist ++ [(x, f x)]) = k}) := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
        show (alg ω).stepsAtAux f (fuel + 1) hist = k + 1 ↔
          ∃ x, alg ω hist = .inr x ∧ (alg ω).stepsAtAux f fuel (hist ++ [(x, f x)]) = k
        simp only [OnlineStrategy.stepsAtAux]
        cases h : alg ω hist with
        | inl a => simp
        | inr x =>
            simp only [Sum.inr.injEq]
            constructor
            · intro hk
              exact ⟨x, rfl, by omega⟩
            · rintro ⟨x', rfl, hk⟩
              omega
      rw [hEq]
      refine Finset.measurableSet_biUnion Finset.univ fun x _ => ?_
      exact (halg hist (.inr x)).inter
        (measurableSet_stepsAtAux_eq alg halg f fuel (hist ++ [(x, f x)]) k)

private lemma measurable_stepsAtAux_ennreal {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (f : Grid n d → Grid n d) (fuel : ℕ) :
    Measurable (fun ω : Ω => ((alg ω).stepsAtAux f fuel [] : ENNReal)) := by
  have hEq :
      (fun ω : Ω => ((alg ω).stepsAtAux f fuel [] : ENNReal)) =
        fun ω : Ω =>
          ∑ k ∈ Finset.range (fuel + 1),
            Set.indicator {ω' : Ω | (alg ω').stepsAtAux f fuel [] = k}
              (fun _ => (k : ENNReal)) ω := by
    ext ω
    have hlt : (alg ω).stepsAtAux f fuel [] ∈ Finset.range (fuel + 1) := by
      rw [Finset.mem_range]
      have := (alg ω).stepsAtAux_le_fuel f fuel []
      omega
    rw [Finset.sum_eq_single ((alg ω).stepsAtAux f fuel [])]
    · simp [Set.indicator]
    · intro k _ hne
      simp [Set.indicator, hne.symm]
    · intro hnot
      exact False.elim (hnot hlt)
  rw [hEq]
  refine Finset.measurable_sum (Finset.range (fuel + 1)) fun k _ => ?_
  exact measurable_const.indicator (measurableSet_stepsAtAux_eq alg halg f fuel [] k)

private lemma measurableSet_toQueryTreeAux_eval_eq {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (dflt : Grid n d) (f : Grid n d → Grid n d) :
    ∀ (fuel : ℕ) (hist : List (Grid n d × Grid n d)) (y : Grid n d),
      MeasurableSet {ω : Ω | ((alg ω).toQueryTreeAux dflt fuel hist).eval f = y}
  | 0, hist, y => by
      have hEq :
          {ω : Ω | ((alg ω).toQueryTreeAux dflt 0 hist).eval f = y} =
            {ω : Ω | alg ω hist = .inl y} ∪
              (if dflt = y then
                ⋃ x ∈ (Finset.univ : Finset (Grid n d)), {ω : Ω | alg ω hist = .inr x}
              else ∅) := by
        ext ω
        by_cases hd : dflt = y
        · simp only [hd, ↓reduceIte, Set.mem_union, Set.mem_iUnion, Finset.mem_univ,
            exists_true_left]
          show ((alg ω).toQueryTreeAux y 0 hist).eval f = y ↔
            alg ω hist = .inl y ∨ ∃ x, alg ω hist = .inr x
          simp only [OnlineStrategy.toQueryTreeAux]
          cases h : alg ω hist with
          | inl a => simp [QueryTree.eval]
          | inr x => simp [QueryTree.eval]
        · simp only [hd, ↓reduceIte, Set.union_empty]
          show ((alg ω).toQueryTreeAux dflt 0 hist).eval f = y ↔ alg ω hist = .inl y
          simp only [OnlineStrategy.toQueryTreeAux]
          cases h : alg ω hist with
          | inl a => simp [QueryTree.eval]
          | inr x => simp [QueryTree.eval, hd]
      rw [hEq]
      refine (halg hist (.inl y)).union ?_
      by_cases hd : dflt = y
      · simp only [hd, ↓reduceIte]
        exact Finset.measurableSet_biUnion Finset.univ fun x _ => halg hist (.inr x)
      · simp only [hd, ↓reduceIte]
        exact MeasurableSet.empty
  | fuel + 1, hist, y => by
      have hEq :
          {ω : Ω | ((alg ω).toQueryTreeAux dflt (fuel + 1) hist).eval f = y} =
            {ω : Ω | alg ω hist = .inl y} ∪
              ⋃ x ∈ (Finset.univ : Finset (Grid n d)),
                ({ω : Ω | alg ω hist = .inr x} ∩
                  {ω : Ω |
                    ((alg ω).toQueryTreeAux dflt fuel (hist ++ [(x, f x)])).eval f = y}) := by
        ext ω
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
          Set.mem_inter_iff]
        show ((alg ω).toQueryTreeAux dflt (fuel + 1) hist).eval f = y ↔
          alg ω hist = .inl y ∨
            ∃ x, alg ω hist = .inr x ∧
              ((alg ω).toQueryTreeAux dflt fuel (hist ++ [(x, f x)])).eval f = y
        simp only [OnlineStrategy.toQueryTreeAux]
        cases h : alg ω hist with
        | inl a =>
            simp [QueryTree.eval]
        | inr x =>
            simp only [QueryTree.eval, reduceCtorEq, false_or, Sum.inr.injEq]
            constructor
            · intro hy
              exact ⟨x, rfl, hy⟩
            · rintro ⟨x', rfl, hy⟩
              exact hy
      rw [hEq]
      refine (halg hist (.inl y)).union ?_
      refine Finset.measurableSet_biUnion Finset.univ fun x _ => ?_
      exact (halg hist (.inr x)).inter
        (measurableSet_toQueryTreeAux_eval_eq alg halg dflt f fuel (hist ++ [(x, f x)]) y)

private lemma measurableSet_toQueryTree_succeeds {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (dflt : Grid n d) (f : Grid n d → Grid n d) (fuel : ℕ) :
    MeasurableSet {ω : Ω | ((alg ω).toQueryTree dflt fuel).succeedsNat f = 1} := by
  classical
  have hEq :
      {ω : Ω | ((alg ω).toQueryTree dflt fuel).succeedsNat f = 1} =
        ⋃ y ∈ (Finset.univ.filter fun z : Grid n d => f z = z),
          {ω : Ω | ((alg ω).toQueryTreeAux dflt fuel []).eval f = y} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    show ((alg ω).toQueryTree dflt fuel).succeedsNat f = 1 ↔
      ∃ y, f y = y ∧ ((alg ω).toQueryTreeAux dflt fuel []).eval f = y
    simp only [OnlineStrategy.toQueryTree, QueryTree.succeedsNat]
    by_cases hfix : f (((alg ω).toQueryTreeAux dflt fuel []).eval f) =
        ((alg ω).toQueryTreeAux dflt fuel []).eval f
    · simp only [hfix, ↓reduceIte, true_iff]
      exact ⟨_, hfix, rfl⟩
    · simp only [hfix, ↓reduceIte]
      constructor
      · intro h01; omega
      · rintro ⟨y, hy, heq⟩
        rw [heq] at hfix
        exact False.elim (hfix hy)
  rw [hEq]
  refine Finset.measurableSet_biUnion _ fun y _ => ?_
  exact measurableSet_toQueryTreeAux_eval_eq alg halg dflt f fuel [] y

private lemma ennreal_finsetSum_iSup_of_monotone {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → ENNReal) (ha : ∀ i ∈ s, Monotone (a i)) :
    (∑ i ∈ s, ⨆ fuel : ℕ, a i fuel) = ⨆ fuel : ℕ, ∑ i ∈ s, a i fuel := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      have ha_s : ∀ i ∈ s, Monotone (a i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have ha₀ : Monotone (a i₀) := ha i₀ (Finset.mem_insert_self i₀ s)
      have hb : Monotone (fun fuel : ℕ => ∑ i ∈ s, a i fuel) := by
        intro u v huv
        exact Finset.sum_le_sum fun i hi => ha_s i hi huv
      rw [Finset.sum_insert hi₀, ih ha_s]
      simp_rw [Finset.sum_insert hi₀]
      refine le_antisymm ?_ ?_
      · rw [ENNReal.iSup_add]
        refine iSup_le fun u => ?_
        rw [ENNReal.add_iSup]
        refine iSup_le fun v => ?_
        calc
          a i₀ u + ∑ i ∈ s, a i v
              ≤ a i₀ (max u v) + ∑ i ∈ s, a i (max u v) :=
                add_le_add (ha₀ (Nat.le_max_left u v)) (hb (Nat.le_max_right u v))
          _ ≤ ⨆ fuel : ℕ, (a i₀ fuel + ∑ i ∈ s, a i fuel) :=
                le_iSup (fun fuel : ℕ => a i₀ fuel + ∑ i ∈ s, a i fuel) (max u v)
      · refine iSup_le fun u => ?_
        exact add_le_add
          (le_iSup (fun fuel : ℕ => a i₀ fuel) u)
          (le_iSup (fun fuel : ℕ => ∑ i ∈ s, a i fuel) u)

private lemma ennreal_card_mul_lt_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ENNReal) (x : ι → ENNReal) (hlt : ∀ i ∈ s, c < x i) :
    (s.card : ENNReal) * c < ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i₀ s hi₀ ih =>
      rw [Finset.card_insert_of_notMem hi₀, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Finset.sum_insert hi₀, add_comm ((s.card : ENNReal) * c) c]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, Finset.sum_empty]
        exact hlt i₀ (Finset.mem_insert_self i₀ ∅)
      · exact ENNReal.add_lt_add
          (hlt i₀ (Finset.mem_insert_self i₀ s))
          (ih hne fun i hi => hlt i (Finset.mem_insert_of_mem hi))

/-! ## Measure-Theoretic Linear Yao Principle for Unbounded Random Tapes -/

/-- Measure-theoretic linear Yao minimax theorem for unbounded-horizon randomized Tarski algorithms
over an arbitrary probability space `(Ω, μ)` (including infinite random-tape spaces). -/
theorem yao_exists_hard_instance_unbounded_tape
    {n d : ℕ} (hn : 1 ≤ n)
    {I : Type*} [Fintype I] [Nonempty I]
    (fam : I → Grid n d → Grid n d)
    (hfam : ∀ i : I, IsUniqueTarski (fam i))
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hdet : ∀ T : QueryTree n d,
      (∑ i : I, (T.succeedsNat (fam i) : ℝ)) ≤
        α * (Fintype.card I : ℝ) + β * (∑ i : I, (T.queriesUsed (fam i) : ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    ∃ i : I, μ {ω : Ω | (alg ω).SucceedsOn (fam i)} ≤ ENNReal.ofReal (α + β * Q) := by
  let dflt : Grid n d := fun _ => ⟨0, hn⟩
  have hfuel_bound :
      ∀ fuel : ℕ,
        (∑ i : I, μ {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel}) ≤
          (Fintype.card I : ENNReal) * ENNReal.ofReal (α + β * Q) := by
    intro fuel
    let T : Ω → QueryTree n d := fun ω => (alg ω).toQueryTree dflt fuel
    have hmeas_succ :
        ∀ i : I, Measurable (fun ω : Ω => ((T ω).succeedsNat (fam i) : ENNReal)) := by
      intro i
      have hInd :
          (fun ω : Ω => ((T ω).succeedsNat (fam i) : ENNReal)) =
            Set.indicator {ω : Ω | (T ω).succeedsNat (fam i) = 1} (fun _ => (1 : ENNReal)) := by
        ext ω
        dsimp only [T]
        unfold QueryTree.succeedsNat
        by_cases hfix : fam i (((alg ω).toQueryTree dflt fuel).eval (fam i)) =
            ((alg ω).toQueryTree dflt fuel).eval (fam i)
        · simp [hfix, Set.indicator]
        · simp [hfix, Set.indicator]
      rw [hInd]
      exact measurable_const.indicator (measurableSet_toQueryTree_succeeds alg halg dflt (fam i) fuel)
    have hmeas_q :
        ∀ i : I, Measurable (fun ω : Ω => ((T ω).queriesUsed (fam i) : ENNReal)) := by
      intro i
      have hEq :
          (fun ω : Ω => ((T ω).queriesUsed (fam i) : ENNReal)) =
            fun ω : Ω => ((alg ω).stepsAtAux (fam i) fuel [] : ENNReal) := by
        ext ω
        exact congrArg Nat.cast ((alg ω).toQueryTree_queriesUsed dflt (fam i) fuel)
      rw [hEq]
      exact measurable_stepsAtAux_ennreal alg halg (fam i) fuel
    have hpoint :
        ∀ ω : Ω,
          (∑ i : I, ((T ω).succeedsNat (fam i) : ENNReal)) ≤
            ENNReal.ofReal α * (Fintype.card I : ENNReal) +
              ENNReal.ofReal β * (∑ i : I, ((T ω).queriesUsed (fam i) : ENNReal)) := by
      intro ω
      have hreal := ENNReal.ofReal_le_ofReal (hdet (T ω))
      have hlhs :
          ENNReal.ofReal (∑ i : I, ((T ω).succeedsNat (fam i) : ℝ)) =
            ∑ i : I, ((T ω).succeedsNat (fam i) : ENNReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ENNReal.ofReal_natCast _
      have hrhs :
          ENNReal.ofReal
              (α * (Fintype.card I : ℝ) + β * (∑ i : I, ((T ω).queriesUsed (fam i) : ℝ))) =
            ENNReal.ofReal α * (Fintype.card I : ENNReal) +
              ENNReal.ofReal β * (∑ i : I, ((T ω).queriesUsed (fam i) : ENNReal)) := by
        have hsum_nn : 0 ≤ ∑ i : I, ((T ω).queriesUsed (fam i) : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        rw [ENNReal.ofReal_add (mul_nonneg hα (Nat.cast_nonneg _)) (mul_nonneg hβ hsum_nn),
          ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast, ENNReal.ofReal_mul hβ,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
        congr 2
        exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_natCast _
      rwa [hlhs, hrhs] at hreal
    have hstep1 :
        ∑ i : I, μ {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel} ≤
          ∑ i : I, ∫⁻ ω, ((T ω).succeedsNat (fam i) : ENNReal) ∂μ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub :
          {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel} ⊆
            {ω : Ω | (T ω).succeedsNat (fam i) = 1} :=
        fun ω hω => (alg ω).succeedsNat_toQueryTree_eq_one_of_succeedsWithin dflt (fam i) hω
      have hInd :
          (fun ω : Ω => ((T ω).succeedsNat (fam i) : ENNReal)) =
            {ω : Ω | (T ω).succeedsNat (fam i) = 1}.indicator 1 := by
        ext ω
        dsimp only [T]
        unfold QueryTree.succeedsNat
        by_cases hfix : fam i (((alg ω).toQueryTree dflt fuel).eval (fam i)) =
            ((alg ω).toQueryTree dflt fuel).eval (fam i)
        · simp [hfix, Set.indicator]
        · simp [hfix, Set.indicator]
      rw [hInd,
        lintegral_indicator_one (measurableSet_toQueryTree_succeeds alg halg dflt (fam i) fuel)]
      exact measure_mono hsub
    have hmeas_sum_q :
        Measurable (fun ω : Ω => ∑ i : I, ((T ω).queriesUsed (fam i) : ENNReal)) :=
      Finset.measurable_sum Finset.univ fun i _ => hmeas_q i
    calc
      ∑ i : I, μ {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel}
          ≤ ∑ i : I, ∫⁻ ω, ((T ω).succeedsNat (fam i) : ENNReal) ∂μ := hstep1
      _ = ∫⁻ ω, (∑ i : I, ((T ω).succeedsNat (fam i) : ENNReal)) ∂μ :=
            (lintegral_finsetSum Finset.univ fun i _ => hmeas_succ i).symm
      _ ≤ ∫⁻ ω,
            (ENNReal.ofReal α * (Fintype.card I : ENNReal) +
              ENNReal.ofReal β * (∑ i : I, ((T ω).queriesUsed (fam i) : ENNReal))) ∂μ :=
            lintegral_mono hpoint
      _ = (∫⁻ _ : Ω, ENNReal.ofReal α * (Fintype.card I : ENNReal) ∂μ) +
            ∫⁻ ω, ENNReal.ofReal β * (∑ i : I, ((T ω).queriesUsed (fam i) : ENNReal)) ∂μ :=
            lintegral_add_left measurable_const _
      _ = ENNReal.ofReal α * (Fintype.card I : ENNReal) +
            ENNReal.ofReal β * (∑ i : I, ∫⁻ ω, ((T ω).queriesUsed (fam i) : ENNReal) ∂μ) := by
            rw [lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ hmeas_sum_q,
              lintegral_finsetSum Finset.univ fun i _ => hmeas_q i]
      _ ≤ ENNReal.ofReal α * (Fintype.card I : ENNReal) +
            ENNReal.ofReal β * (∑ _i : I, ENNReal.ofReal Q) := by
            gcongr with i _
            refine le_trans (lintegral_mono fun ω => ?_) (hQ (fam i) (hfam i))
            dsimp only [T]
            rw [(alg ω).toQueryTree_queriesUsed dflt (fam i) fuel]
            exact le_iSup (fun k : ℕ => ((alg ω).stepsAtAux (fam i) k [] : ENNReal)) fuel
      _ = (Fintype.card I : ENNReal) * ENNReal.ofReal (α + β * Q) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [ENNReal.ofReal_add hα (mul_nonneg hβ hQ0), ENNReal.ofReal_mul hβ]
            ring
  have hsum_on :
      (∑ i : I, μ {ω : Ω | (alg ω).SucceedsOn (fam i)}) ≤
        (Fintype.card I : ENNReal) * ENNReal.ofReal (α + β * Q) := by
    have hUnion :
        ∀ i : I,
          μ {ω : Ω | (alg ω).SucceedsOn (fam i)} =
            ⨆ fuel : ℕ, μ {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel} := by
      intro i
      have hset :
          {ω : Ω | (alg ω).SucceedsOn (fam i)} =
            ⋃ fuel : ℕ, {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel} := by
        ext ω
        simp [OnlineStrategy.SucceedsOn]
      rw [hset]
      refine Monotone.measure_iUnion ?_
      intro u v huv ω hω
      exact (alg ω).succeedsWithin_mono (fam i) huv hω
    simp_rw [hUnion]
    rw [ennreal_finsetSum_iSup_of_monotone Finset.univ
      (fun i fuel => μ {ω : Ω | (alg ω).SucceedsWithin (fam i) fuel})
      (fun i _ u v huv => measure_mono fun ω hω => (alg ω).succeedsWithin_mono (fam i) huv hω)]
    exact iSup_le hfuel_bound
  by_contra! hgt
  have hstrict :
      (Fintype.card I : ENNReal) * ENNReal.ofReal (α + β * Q) <
        ∑ i : I, μ {ω : Ω | (alg ω).SucceedsOn (fam i)} := by
    simpa only [Finset.card_univ] using
      ennreal_card_mul_lt_sum (Finset.univ : Finset I) Finset.univ_nonempty
        (ENNReal.ofReal (α + β * Q))
        (fun i => μ {ω : Ω | (alg ω).SucceedsOn (fam i)})
        (fun i _ => hgt i)
  exact not_lt_of_ge hsum_on hstrict

/-! ## Main Unbounded Random-Tape / Las Vegas Lower Bounds -/

/-- Master hard-instance theorem for unbounded-horizon measurable randomized Tarski strategies over
an arbitrary probability space `(Ω, μ)`. -/
theorem exists_unique_tarski_hard_instance_unbounded_tape
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    ∃ f : Grid n d → Grid n d,
      IsUniqueTarski f ∧
        μ {ω : Ω | (alg ω).SucceedsOn f} ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2))) := by
  have hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
  have hw2 : 2 ≤ 4 ^ b :=
    le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hn₀ : 1 ≤ gridSize (4 ^ b) k := gridWidth_pos hw k (4 ^ b)
  have hn_pos : 1 ≤ n := le_trans hn₀ hn
  have : Nonempty (LevelSeed (4 ^ b) k (4 ^ b)) := nonempty_levelSeed hw k (4 ^ b)
  have : Nonempty (Fin (4 ^ b)) := ⟨⟨0, hw⟩⟩
  let fam : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b) → Grid n d → Grid n d :=
    fun p => embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)
  have hfam : ∀ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b), IsUniqueTarski (fam p) :=
    fun p => embedGridMap_isUniqueTarski hn₀ hn hd
      (levelMap_isUniqueTarski (4 ^ b) k (4 ^ b) hw2 hw p.1 p.2)
  obtain ⟨p, hp⟩ := yao_exists_hard_instance_unbounded_tape hn_pos fam hfam
    ((1 / 2 : ℝ) ^ b)
    ((8 * 24 ^ k : ℝ) / ((b : ℝ) ^ (k + 2)))
    (by positivity) (by positivity)
    (fun T => embedded_levelMap_tree_succeeds_sum_le_real k b n d hb hd hn T)
    μ alg halg Q hQ0 hQ
  exact ⟨fam p, hfam p, by simpa only [div_mul_eq_mul_div] using hp⟩

/-- Parametric all-`(k, b, δ)` Lebesgue-expected-query lower bound for unbounded-tape randomized
Tarski algorithms in dimension `d ≥ 2 * 3 ^ k`. -/
theorem las_vegas_unbounded_tape_parametric_lower_bound
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (δ Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      ENNReal.ofReal δ ≤ μ {ω : Ω | (alg ω).SucceedsOn f})
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    (δ - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) ≤ Q := by
  obtain ⟨f, hf, hprob⟩ :=
    exists_unique_tarski_hard_instance_unbounded_tape k b n d hb hd hn μ alg halg Q hQ0 hQ
  have hle_enn :
      ENNReal.ofReal δ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2))) :=
    le_trans (hsucc f hf) hprob
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by
    positivity
  have hδ : δ ≤ (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by
    by_cases hδ0 : 0 ≤ δ
    · exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_enn
    · linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ (k + 2) := by positivity
  have hden_pos : (0 : ℝ) < (8 * 24 ^ k : ℝ) := by positivity
  have hsub : δ - (1 / 2 : ℝ) ^ b ≤ ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsub (div_nonneg hb_pos.le hden_pos.le)
  have hrhs :
      (((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2))) *
          (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) = Q := by
    field_simp [hb_pos.ne', hden_pos.ne']
  linarith

/-- Cubic `Ω((log n)^3)` Lebesgue-expected-query lower bound in dimension `d ≥ 6` (`n ≥ 2 ^ 23`)
against unbounded-tape randomized strategies succeeding with probability at least `1 / 2` over an
arbitrary probability space `(Ω, μ)`. -/
theorem six_dim_las_vegas_unbounded_tape_cubic_lower_bound
    (n d : ℕ) (hd : 6 ≤ d) (hn : 2 ^ 23 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {ω : Ω | (alg ω).SucceedsOn f})
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q := by
  set Q' := max Q 0
  have hQ'0 : 0 ≤ Q' := le_max_right Q 0
  have hQ' : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q' :=
    fun f hf => le_trans (hQ f hf) (ENNReal.ofReal_le_ofReal (le_max_left Q 0))
  set L := Nat.log 2 n
  have hL23 : 23 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  set b := (L - 3) / 10
  have hb2 : 2 ≤ b := by omega
  have hn_ne : n ≠ 0 := by
    have : 1 ≤ 2 ^ 23 := Nat.one_le_two_pow
    omega
  have hgs : gridSize (4 ^ b) 1 ≤ n := by
    calc
      gridSize (4 ^ b) 1
          ≤ 2 ^ (10 * b + 3) := gridSize_one_le b hb2
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hparam := las_vegas_unbounded_tape_parametric_lower_bound 1 b n d
    (by omega) (by omega) hgs μ alg halg (1 / 2) Q' hQ'0 hsucc hQ'
  have hpow_half : (1 / 2 : ℝ) ^ b ≤ (1 / 4 : ℝ) := by
    calc
      (1 / 2 : ℝ) ^ b
          ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb2
      _ = 1 / 4 := by norm_num
  have hLb_nat : L ≤ 16 * b := by omega
  have hLb_real : (L : ℝ) / 16 ≤ (b : ℝ) := by
    have : (L : ℝ) ≤ 16 * (b : ℝ) := by exact_mod_cast hLb_nat
    linarith
  have hcube : ((L : ℝ) / 16) ^ 3 ≤ (b : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hLb_real 3
  have hbound : (L : ℝ) ^ 3 / 3145728 ≤ Q' := by
    calc
      (L : ℝ) ^ 3 / 3145728
          = (1 / 4 : ℝ) * ((((L : ℝ) / 16) ^ 3) / (8 * 24 ^ 1 : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (1 + 2)) / (8 * 24 ^ 1 : ℝ)) := by
            refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
            exact div_le_div_of_nonneg_right hcube (by positivity)
      _ ≤ Q' := hparam
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 / 3145728 := by
    have : (23 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL23
    positivity
  have hQ_nonneg : 0 ≤ Q := by
    by_contra hlt
    have hQ'eq : Q' = 0 := max_eq_right (le_of_not_ge hlt)
    linarith
  simpa only [Q', max_eq_left hQ_nonneg] using hbound

/-- Zero-error almost-surely halting Las Vegas cubic lower bound in dimension `d ≥ 6` (`n ≥ 2 ^ 23`)
over an arbitrary probability space `(Ω, μ)`. -/
theorem six_dim_zero_error_las_vegas_cubic_lower_bound
    (n d : ℕ) (hd : 6 ≤ d) (hn : 2 ^ 23 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      μ {ω : Ω | (alg ω).SucceedsOn f} = 1)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q := by
  refine six_dim_las_vegas_unbounded_tape_cubic_lower_bound n d hd hn μ alg halg Q ?_ hQ
  intro f hf
  rw [hsucc f hf, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- General dimension-tripling Lebesgue-expected-query lower bound of exponent
`2 + ⌊log₃(d / 2)⌋` across all dimensions `d ≥ 2` and `n ≥ 2 ^ (6 * (⌊log₃(d / 2)⌋ + 2) ^ 2)`
against unbounded-tape randomized strategies over an arbitrary probability space `(Ω, μ)`. -/
theorem las_vegas_unbounded_tape_tripling_lower_bound
    (n d : ℕ) (hd : 2 ≤ d) (hn : 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {ω : Ω | (alg ω).SucceedsOn f})
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
        (Nat.log 3 (d / 2) + 2)) /
      (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q := by
  set Q' := max Q 0
  have hQ'0 : 0 ≤ Q' := le_max_right Q 0
  have hQ' : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q' :=
    fun f hf => le_trans (hQ f hf) (ENNReal.ofReal_le_ofReal (le_max_left Q 0))
  set k := Nat.log 3 (d / 2)
  have hd_div : d / 2 ≠ 0 := by omega
  have h3k : 3 ^ k ≤ d / 2 := Nat.pow_log_le_self 3 hd_div
  have h23k : 2 * 3 ^ k ≤ d := by omega
  set L := Nat.log 2 n
  have hL_ge : 6 * (k + 2) ^ 2 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  set M := 3 * (k + 2) ^ 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have h2M_le : 2 * M ≤ L := by dsimp only [M]; linarith
  set b := L / M
  have hb2 : 2 ≤ b := (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)
  have hn_ne : n ≠ 0 := by
    have : 1 ≤ 2 ^ (6 * (k + 2) ^ 2) := Nat.one_le_two_pow
    omega
  have h3bk : 3 * b * (k + 2) ^ 2 ≤ L := by
    calc
      3 * b * (k + 2) ^ 2
          = b * M := by dsimp only [M]; ring
      _ ≤ L := Nat.div_mul_le_self L M
  have hgs : gridSize (4 ^ b) k ≤ n := by
    calc
      gridSize (4 ^ b) k
          ≤ 2 ^ (3 * b * (k + 2) ^ 2) := gridSize_le_two_pow b k hb2
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h3bk
      _ ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hparam := las_vegas_unbounded_tape_parametric_lower_bound k b n d
    (by omega) h23k hgs μ alg halg (1 / 2) Q' hQ'0 hsucc hQ'
  have hpow_half : (1 / 2 : ℝ) ^ b ≤ (1 / 4 : ℝ) := by
    calc
      (1 / 2 : ℝ) ^ b
          ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb2
      _ = 1 / 4 := by norm_num
  have hLb_nat : L ≤ (6 * (k + 2) ^ 2) * b := by
    have hdm : M * b + L % M = L := Nat.div_add_mod L M
    have hmod : L % M < M := Nat.mod_lt L hM_pos
    have hMb : M * 2 ≤ M * b := Nat.mul_le_mul_left M hb2
    have h2Mb : (2 * M) * b = M * b + M * b := by ring
    have h6M : 6 * (k + 2) ^ 2 = 2 * M := by dsimp only [M]; ring
    rw [h6M]
    linarith
  have hden_pos : (0 : ℝ) < 6 * ((k + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hLb_real : (L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hcast : (L : ℝ) ≤ ((6 * (k + 2) ^ 2 : ℕ) : ℝ) * (b : ℝ) := by
      exact_mod_cast hLb_nat
    have h6_eq : ((6 * (k + 2) ^ 2 : ℕ) : ℝ) = 6 * ((k + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; ring
    rw [h6_eq] at hcast
    linarith
  have hpow_b :
      ((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2) ≤ (b : ℝ) ^ (k + 2) :=
    pow_le_pow_left₀ (by positivity) hLb_real (k + 2)
  have h24_eq : (8 * 24 ^ k : ℝ) = 8 * (24 : ℝ) ^ k := by norm_num
  have hbound :
      (((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2)) / (32 * (24 : ℝ) ^ k) ≤ Q' := by
    calc
      (((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2)) / (32 * (24 : ℝ) ^ k)
          = (1 / 4 : ℝ) *
              ((((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2)) / (8 * (24 : ℝ) ^ k)) := by
            ring
      _ ≤ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) := by
            rw [h24_eq]
            refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
            exact div_le_div_of_nonneg_right hpow_b (by positivity)
      _ ≤ Q' := hparam
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have h24 : 24 ≤ L := by
      calc
        24 = 6 * 2 ^ 2 := by decide
        _ ≤ 6 * (k + 2) ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ L := hL_ge
    have : (24 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h24
    linarith
  have hlhs_pos :
      (0 : ℝ) < (((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2)) / (32 * (24 : ℝ) ^ k) := by
    positivity
  have hQ_nonneg : 0 ≤ Q := by
    by_contra hlt
    have hQ'eq : Q' = 0 := max_eq_right (le_of_not_ge hlt)
    linarith
  simpa only [Q', max_eq_left hQ_nonneg] using hbound

/-- Zero-error almost-surely halting Las Vegas dimension-tripling lower bound of exponent
`2 + ⌊log₃(d / 2)⌋` across all `d ≥ 2` and `n ≥ 2 ^ (6 * (⌊log₃(d / 2)⌋ + 2) ^ 2)`. -/
theorem zero_error_las_vegas_tripling_lower_bound
    (n d : ℕ) (hd : 2 ≤ d) (hn : 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → OnlineStrategy n d)
    (halg : ∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
      MeasurableSet {ω : Ω | alg ω hist = choice})
    (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      μ {ω : Ω | (alg ω).SucceedsOn f} = 1)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f →
      (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) :
    (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
        (Nat.log 3 (d / 2) + 2)) /
      (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q := by
  refine las_vegas_unbounded_tape_tripling_lower_bound n d hd hn μ alg halg Q ?_ hQ
  intro f hf
  rw [hsucc f hf, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end TruthMines.RandomizedTarskiTripling
