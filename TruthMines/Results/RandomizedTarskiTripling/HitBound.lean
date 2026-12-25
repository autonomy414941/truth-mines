module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Dedup
public import TruthMines.Results.RandomizedTarskiTripling.Basic

/-!
# Adaptive Coordinate-Hit Inequalities and Hit-Gated Oracle Compilation

This module establishes the information-theoretic core of the randomized dimension-tripling proof,
formulated purely via `ℕ`-valued finite-sum inequalities:

1. `OracleProg` and `dedup`: deterministic adaptive query trees over arbitrary query/response
   alphabets, together with list-memoized deduplication of threshold queries `ℕ → Bool` and the
   distinct-query cardinality bound `dedup_queriesUsed_le_card`.
2. `label_guess_bound`: any binary threshold decision tree over `j : Fin L`
   (`labelOracle j t = decide (t ≤ j)`) for a predicate `good : Fin L → Ans → Bool` where each
   answer is good for at most one `j` satisfies
   `b * ∑ j, good_ind j ≤ b * 2 ^ b + ∑ j, P.queriesUsed (labelOracle j)`.
3. `ParamProg` and `paramProg_hit_sum_le`: any ternary comparison tree over `Fin (4 ^ b)` satisfies
   `b * ∑ p, hit_ind p ≤ 2 * ∑ p, P.queries p`.
4. `StepProg` and `compileProg_queriesUsed_sum_le`: any oracle family specified by a hit-gated
   coordinate-comparison machine `stepSim : Q → StepProg m (4 ^ b) thresholds R` of comparison
   depth at most `C_cmp` and per-coordinate threshold list length at most `K` compiles for each
   fixed seed `ω : Fin m → Fin (4 ^ b)` into an exact threshold-oracle program `compileProg` whose
   seed-summed threshold query count satisfies
   `b * ∑ ω, (compileProg stepSim ω P).queriesUsed lbl ≤ (2 * K * C_cmp) * ∑ ω, P.queriesUsed ...`.
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

/-! ## General Adaptive Oracle Programs and Deduplication -/

/-- A finite adaptive deterministic query program making queries in `Q`, receiving responses in
`R`, and returning an answer in `Ans`. -/
inductive OracleProg (Q R Ans : Type) : Type
  | done (ans : Ans) : OracleProg Q R Ans
  | query (q : Q) (next : R → OracleProg Q R Ans) : OracleProg Q R Ans

/-- Output of `P` when run against oracle `O : Q → R`. -/
def OracleProg.eval {Q R Ans : Type} : OracleProg Q R Ans → (Q → R) → Ans
  | .done ans, _ => ans
  | .query q next, O => (next (O q)).eval O

/-- Number of oracle queries made by `P` along its execution path on `O : Q → R`. -/
def OracleProg.queriesUsed {Q R Ans : Type} : OracleProg Q R Ans → (Q → R) → ℕ
  | .done _, _ => 0
  | .query q next, O => 1 + (next (O q)).queriesUsed O

/-- Convert a `QueryTree n d` into an `OracleProg`. -/
def QueryTree.toOracleProg {n d : ℕ} :
    QueryTree n d → OracleProg (Grid n d) (Grid n d) (Grid n d)
  | .leaf ans => .done ans
  | .query x next => .query x fun y => (next y).toOracleProg

@[simp]
lemma QueryTree.toOracleProg_eval {n d : ℕ} (T : QueryTree n d) (f : Grid n d → Grid n d) :
    T.toOracleProg.eval f = T.eval f := by
  induction T with
  | leaf _ => rfl
  | query x next ih => exact ih (f x)

@[simp]
lemma QueryTree.toOracleProg_queriesUsed {n d : ℕ} (T : QueryTree n d) (f : Grid n d → Grid n d) :
    T.toOracleProg.queriesUsed f = T.queriesUsed f := by
  induction T with
  | leaf _ => rfl
  | query x next ih =>
      simp [QueryTree.toOracleProg, OracleProg.queriesUsed, QueryTree.queriesUsed, ih]

/-- Lookup a cached boolean response for threshold `t : ℕ` in an association list. -/
def lookupCache : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | (k, v) :: rest, t => if t = k then some v else lookupCache rest t

/-- Deduplicate threshold queries in an `OracleProg ℕ Bool Ans` using an accumulated cache. -/
def dedupWith {Ans : Type} (cache : List (ℕ × Bool)) :
    OracleProg ℕ Bool Ans → OracleProg ℕ Bool Ans
  | .done ans => .done ans
  | .query t next =>
      match lookupCache cache t with
      | some b => dedupWith cache (next b)
      | none => .query t fun b => dedupWith ((t, b) :: cache) (next b)

/-- Deduplicate repeated threshold queries in an `OracleProg ℕ Bool Ans`. -/
def dedup {Ans : Type} (P : OracleProg ℕ Bool Ans) : OracleProg ℕ Bool Ans :=
  dedupWith [] P

lemma dedupWith_eval {Ans : Type} (P : OracleProg ℕ Bool Ans) (lbl : ℕ → Bool) :
    ∀ (cache : List (ℕ × Bool)),
      (∀ t b, lookupCache cache t = some b → b = lbl t) →
      (dedupWith cache P).eval lbl = P.eval lbl := by
  induction P with
  | done _ =>
      intro _ _
      rfl
  | query t next ih =>
      intro cache hcache
      simp only [dedupWith, OracleProg.eval]
      cases hlook : lookupCache cache t with
      | some b =>
          simp only
          rw [hcache t b hlook]
          exact ih (lbl t) cache hcache
      | none =>
          simp only [OracleProg.eval]
          refine ih (lbl t) ((t, lbl t) :: cache) ?_
          intro t' b' h'
          simp only [lookupCache] at h'
          split_ifs at h' with heq
          · cases h'
            rw [heq]
          · exact hcache t' b' h'

@[simp]
lemma dedup_eval {Ans : Type} (P : OracleProg ℕ Bool Ans) (lbl : ℕ → Bool) :
    (dedup P).eval lbl = P.eval lbl :=
  dedupWith_eval P lbl [] (fun _ _ h => by simp [lookupCache] at h)

/-- Predicate stating that every query issued by `P` along path `lbl` belongs to `allowed`. -/
def allQueriesIn {Ans : Type} : OracleProg ℕ Bool Ans → (ℕ → Bool) → Finset ℕ → Prop
  | .done _, _, _ => True
  | .query t next, lbl, allowed => t ∈ allowed ∧ allQueriesIn (next (lbl t)) lbl allowed

lemma dedupWith_queriesUsed_le {Ans : Type} (P : OracleProg ℕ Bool Ans)
    (lbl : ℕ → Bool) (allowed : Finset ℕ) :
    ∀ (cache : List (ℕ × Bool)),
      (∀ t b, lookupCache cache t = some b → b = lbl t) →
      allQueriesIn P lbl allowed →
      (dedupWith cache P).queriesUsed lbl ≤
        (allowed.filter fun t => (lookupCache cache t).isNone).card := by
  induction P with
  | done _ =>
      intro _ _ _
      simp [dedupWith, OracleProg.queriesUsed]
  | query t next ih =>
      intro cache hcache ⟨ht, hnext⟩
      simp only [dedupWith]
      cases hlook : lookupCache cache t with
      | some b =>
          simp only
          rw [hcache t b hlook]
          exact ih (lbl t) cache hcache hnext
      | none =>
          simp only [OracleProg.queriesUsed]
          have hcons :
              ∀ t' b', lookupCache ((t, lbl t) :: cache) t' = some b' → b' = lbl t' := by
            intro t' b' h'
            simp only [lookupCache] at h'
            split_ifs at h' with heq
            · cases h'
              rw [heq]
            · exact hcache t' b' h'
          have hih := ih (lbl t) ((t, lbl t) :: cache) hcons hnext
          have ht_mem : t ∈ allowed.filter (fun s => (lookupCache cache s).isNone) := by
            rw [Finset.mem_filter]
            exact ⟨ht, by simp [hlook]⟩
          have hsub :
              (allowed.filter fun s => (lookupCache ((t, lbl t) :: cache) s).isNone) ⊆
                (allowed.filter fun s => (lookupCache cache s).isNone).erase t := by
            intro s hs
            rw [Finset.mem_filter] at hs
            rcases hs with ⟨hs_mem, hs_none⟩
            dsimp only [lookupCache] at hs_none
            by_cases heq : s = t
            · simp [heq] at hs_none
            · rw [ite_eq_right heq] at hs_none
              rw [Finset.mem_erase, Finset.mem_filter]
              exact ⟨heq, hs_mem, hs_none⟩
          have hcard := Finset.card_le_card hsub
          have herase := Finset.card_erase_add_one ht_mem
          omega

lemma dedup_queriesUsed_le_card {Ans : Type} (P : OracleProg ℕ Bool Ans)
    (lbl : ℕ → Bool) (allowed : Finset ℕ) (hall : allQueriesIn P lbl allowed) :
    (dedup P).queriesUsed lbl ≤ allowed.card := by
  have h := dedupWith_queriesUsed_le P lbl allowed [] (fun _ _ h => by simp [lookupCache] at h) hall
  exact le_trans h (Finset.card_filter_le _ _)

/-! ## Binary Label-Guessing Bound -/

/-- Threshold comparison oracle `t ↦ decide (t ≤ j)` associated with label `j : ℕ`. -/
def labelOracle (j : ℕ) (t : ℕ) : Bool :=
  decide (t ≤ j)

lemma card_good_within_le_two_pow {Ans : Type} {L : ℕ}
    (good : Fin L → Ans → Bool)
    (huniq : ∀ ans j₁ j₂, good j₁ ans = true → good j₂ ans = true → j₁ = j₂)
    (P : OracleProg ℕ Bool Ans) :
    ∀ q : ℕ,
      (Finset.univ.filter fun j : Fin L =>
        good j (P.eval (labelOracle j.1)) = true ∧
          P.queriesUsed (labelOracle j.1) ≤ q).card ≤ 2 ^ q := by
  induction P with
  | done ans =>
      intro q
      have hle1 :
          (Finset.univ.filter fun j : Fin L =>
            good j ans = true ∧ 0 ≤ q).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        rw [Finset.mem_filter] at hj₁ hj₂
        exact huniq ans j₁ j₂ hj₁.2.1 hj₂.2.1
      simpa [OracleProg.eval, OracleProg.queriesUsed] using
        le_trans hle1 Nat.one_le_two_pow
  | query t next ih =>
      intro q
      cases q with
      | zero =>
          have hemp :
              (Finset.univ.filter fun j : Fin L =>
                good j ((OracleProg.query t next).eval (labelOracle j.1)) = true ∧
                  (OracleProg.query t next).queriesUsed (labelOracle j.1) ≤ 0) = ∅ := by
            ext j
            simp [OracleProg.queriesUsed]
          rw [hemp]
          simp
      | succ q' =>
          have hsub :
              (Finset.univ.filter fun j : Fin L =>
                good j ((OracleProg.query t next).eval (labelOracle j.1)) = true ∧
                  (OracleProg.query t next).queriesUsed (labelOracle j.1) ≤ q' + 1) ⊆
              (Finset.univ.filter fun j : Fin L =>
                good j ((next true).eval (labelOracle j.1)) = true ∧
                  (next true).queriesUsed (labelOracle j.1) ≤ q') ∪
              (Finset.univ.filter fun j : Fin L =>
                good j ((next false).eval (labelOracle j.1)) = true ∧
                  (next false).queriesUsed (labelOracle j.1) ≤ q') := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hj with ⟨_, hgood, hq⟩
            dsimp only [OracleProg.eval, OracleProg.queriesUsed] at hgood hq
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            cases hlt : labelOracle j.1 t
            · right
              rw [hlt] at hgood hq
              exact ⟨Finset.mem_univ j, hgood, by omega⟩
            · left
              rw [hlt] at hgood hq
              exact ⟨Finset.mem_univ j, hgood, by omega⟩
          calc
            (Finset.univ.filter fun j : Fin L =>
                good j ((OracleProg.query t next).eval (labelOracle j.1)) = true ∧
                  (OracleProg.query t next).queriesUsed (labelOracle j.1) ≤ q' + 1).card
                ≤ _ := Finset.card_le_card hsub
            _ ≤ _ := Finset.card_union_le _ _
            _ ≤ 2 ^ q' + 2 ^ q' := Nat.add_le_add (ih true q') (ih false q')
            _ = 2 ^ (q' + 1) := by omega

/-- Binary label-guessing inequality: in a binary threshold tree over `Fin L` where each answer is
valid for at most one label `j : Fin L`, `b` times the number of solved labels is at most
`b * 2 ^ b` plus the sum of threshold queries made across all `j : Fin L`. -/
theorem label_guess_bound {Ans : Type} {L : ℕ}
    (good : Fin L → Ans → Bool)
    (huniq : ∀ ans j₁ j₂, good j₁ ans = true → good j₂ ans = true → j₁ = j₂)
    (P : OracleProg ℕ Bool Ans) (b : ℕ) :
    b * (∑ j : Fin L, if good j (P.eval (labelOracle j.1)) = true then 1 else 0) ≤
      b * 2 ^ b + ∑ j : Fin L, P.queriesUsed (labelOracle j.1) := by
  let S := Finset.univ.filter fun j : Fin L => good j (P.eval (labelOracle j.1)) = true
  let S_le := Finset.univ.filter fun j : Fin L =>
    good j (P.eval (labelOracle j.1)) = true ∧ P.queriesUsed (labelOracle j.1) ≤ b
  let S_gt := Finset.univ.filter fun j : Fin L =>
    good j (P.eval (labelOracle j.1)) = true ∧ ¬ P.queriesUsed (labelOracle j.1) ≤ b
  have hsum_eq :
      (∑ j : Fin L, if good j (P.eval (labelOracle j.1)) = true then 1 else 0) = S.card := by
    simp [S, Finset.sum_boole]
  have hunion : S ⊆ S_le ∪ S_gt := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hle : P.queriesUsed (labelOracle j.1) ≤ b
    · exact Or.inl ⟨Finset.mem_univ j, hj.2, hle⟩
    · exact Or.inr ⟨Finset.mem_univ j, hj.2, hle⟩
  have hcard_S : S.card ≤ S_le.card + S_gt.card :=
    le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
  have hle_part : b * S_le.card ≤ b * 2 ^ b :=
    Nat.mul_le_mul_left b (card_good_within_le_two_pow good huniq P b)
  have hgt_part : b * S_gt.card ≤ ∑ j : Fin L, P.queriesUsed (labelOracle j.1) := by
    calc
      b * S_gt.card
          = ∑ _j ∈ S_gt, b := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ j ∈ S_gt, P.queriesUsed (labelOracle j.1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_filter] at hj
            have hnot := hj.2.2
            omega
      _ ≤ ∑ j : Fin L, P.queriesUsed (labelOracle j.1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [hsum_eq]
  calc
    b * S.card ≤ b * (S_le.card + S_gt.card) := Nat.mul_le_mul_left b hcard_S
    _ = b * S_le.card + b * S_gt.card := Nat.mul_add _ _ _
    _ ≤ b * 2 ^ b + ∑ j : Fin L, P.queriesUsed (labelOracle j.1) :=
          Nat.add_le_add hle_part hgt_part

/-! ## Ternary Single-Coordinate Hit-Versus-Query Inequality -/

/-- A finite ternary comparison tree testing an unknown coordinate `p : Fin W` against adaptive
pivots (`p < pivot`, `p = pivot`, `p > pivot`). -/
inductive ParamProg (W : ℕ) : Type
  | done : ParamProg W
  | step (pivot : Fin W) (ltB eqB gtB : ParamProg W) : ParamProg W

/-- Whether `P` ever queries the exact value `pivot = p` along its execution on `p`. -/
def ParamProg.hit {W : ℕ} : ParamProg W → Fin W → Bool
  | .done, _ => false
  | .step pivot ltB _ gtB, p =>
      if p < pivot then ltB.hit p
      else if p = pivot then true
      else gtB.hit p

/-- Number of ternary comparisons executed by `P` on input `p`. -/
def ParamProg.queries {W : ℕ} : ParamProg W → Fin W → ℕ
  | .done, _ => 0
  | .step pivot ltB eqB gtB, p =>
      1 + if p < pivot then ltB.queries p
          else if p = pivot then eqB.queries p
          else gtB.queries p

lemma ParamProg.card_hit_within_add_one_le {W : ℕ} (P : ParamProg W) :
    ∀ q : ℕ,
      (Finset.univ.filter fun p : Fin W => P.hit p = true ∧ P.queries p ≤ q).card + 1 ≤
        2 ^ q := by
  induction P with
  | done =>
      intro q
      simp [ParamProg.hit, Nat.one_le_two_pow]
  | step pivot ltB eqB gtB ihLt _ ihGt =>
      intro q
      cases q with
      | zero =>
          have hemp :
              (Finset.univ.filter fun p : Fin W =>
                (ParamProg.step pivot ltB eqB gtB).hit p = true ∧
                  (ParamProg.step pivot ltB eqB gtB).queries p ≤ 0) = ∅ := by
            ext p
            simp [ParamProg.queries]
          rw [hemp]
          simp
      | succ q' =>
          have hsub :
              (Finset.univ.filter fun p : Fin W =>
                (ParamProg.step pivot ltB eqB gtB).hit p = true ∧
                  (ParamProg.step pivot ltB eqB gtB).queries p ≤ q' + 1) ⊆
              ({pivot} : Finset (Fin W)) ∪
              ((Finset.univ.filter fun p : Fin W => ltB.hit p = true ∧ ltB.queries p ≤ q') ∪
               (Finset.univ.filter fun p : Fin W => gtB.hit p = true ∧ gtB.queries p ≤ q')) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            rcases hp with ⟨_, hhit, hq⟩
            dsimp only [ParamProg.hit, ParamProg.queries] at hhit hq
            rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_union,
              Finset.mem_filter, Finset.mem_filter]
            by_cases hlt : p < pivot
            · rw [ite_eq_left hlt] at hhit hq
              exact Or.inr (Or.inl ⟨Finset.mem_univ p, hhit, by omega⟩)
            · rw [ite_eq_right hlt] at hhit hq
              by_cases heq : p = pivot
              · exact Or.inl heq
              · rw [ite_eq_right heq] at hhit hq
                exact Or.inr (Or.inr ⟨Finset.mem_univ p, hhit, by omega⟩)
          have hcard1 := Finset.card_le_card hsub
          have hcard2 := Finset.card_union_le ({pivot} : Finset (Fin W))
            ((Finset.univ.filter fun p : Fin W => ltB.hit p = true ∧ ltB.queries p ≤ q') ∪
             (Finset.univ.filter fun p : Fin W => gtB.hit p = true ∧ gtB.queries p ≤ q'))
          have hcard3 := Finset.card_union_le
            (Finset.univ.filter fun p : Fin W => ltB.hit p = true ∧ ltB.queries p ≤ q')
            (Finset.univ.filter fun p : Fin W => gtB.hit p = true ∧ gtB.queries p ≤ q')
          have hlt_ih := ihLt q'
          have hgt_ih := ihGt q'
          simp only [Finset.card_singleton] at hcard2
          omega

/-- Exact `ℕ` hit-versus-query inequality on `Fin (4 ^ b)`: for every ternary comparison tree
`P : ParamProg (4 ^ b)` and every `b : ℕ`,
`b * ∑ p, (if P.hit p then 1 else 0) ≤ 2 * ∑ p, P.queries p`. -/
theorem paramProg_hit_sum_le (b : ℕ) (P : ParamProg (4 ^ b)) :
    b * (∑ p : Fin (4 ^ b), if P.hit p = true then 1 else 0) ≤
      2 * (∑ p : Fin (4 ^ b), P.queries p) := by
  cases P with
  | done =>
      simp [ParamProg.hit, ParamProg.queries]
  | step pivot ltB eqB gtB =>
      have hroot :
          4 ^ b ≤ ∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p := by
        calc
          4 ^ b = ∑ _p : Fin (4 ^ b), 1 := by simp
          _ ≤ ∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p := by
                refine Finset.sum_le_sum fun p _ => ?_
                simp only [ParamProg.queries]
                omega
      let H := Finset.univ.filter fun p : Fin (4 ^ b) =>
        (ParamProg.step pivot ltB eqB gtB).hit p = true
      let H_le := Finset.univ.filter fun p : Fin (4 ^ b) =>
        (ParamProg.step pivot ltB eqB gtB).hit p = true ∧
          (ParamProg.step pivot ltB eqB gtB).queries p ≤ b
      let H_gt := Finset.univ.filter fun p : Fin (4 ^ b) =>
        (ParamProg.step pivot ltB eqB gtB).hit p = true ∧
          ¬ (ParamProg.step pivot ltB eqB gtB).queries p ≤ b
      have hsum_eq :
          (∑ p : Fin (4 ^ b),
            if (ParamProg.step pivot ltB eqB gtB).hit p = true then 1 else 0) = H.card := by
        simp [H, Finset.sum_boole]
      have hunion : H ⊆ H_le ∪ H_gt := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hle : (ParamProg.step pivot ltB eqB gtB).queries p ≤ b
        · exact Or.inl ⟨Finset.mem_univ p, hp.2, hle⟩
        · exact Or.inr ⟨Finset.mem_univ p, hp.2, hle⟩
      have hcard_H : H.card ≤ H_le.card + H_gt.card :=
        le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
      have hle_card : H_le.card ≤ 2 ^ b := by
        have h1 := ParamProg.card_hit_within_add_one_le (ParamProg.step pivot ltB eqB gtB) b
        dsimp only [H_le]
        omega
      have hb_pow : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
      have hfour : 2 ^ b * 2 ^ b = 4 ^ b := by
        calc
          2 ^ b * 2 ^ b = (2 * 2) ^ b := (Nat.mul_pow 2 2 b).symm
          _ = 4 ^ b := rfl
      have hle_part :
          b * H_le.card ≤ ∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p := by
        calc
          b * H_le.card ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hb_pow hle_card
          _ = 4 ^ b := hfour
          _ ≤ ∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p := hroot
      have hgt_part :
          b * H_gt.card ≤ ∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p := by
        calc
          b * H_gt.card = ∑ _p ∈ H_gt, b := by simp [Finset.sum_const, Nat.mul_comm]
          _ ≤ ∑ p ∈ H_gt, (ParamProg.step pivot ltB eqB gtB).queries p := by
                refine Finset.sum_le_sum fun p hp => ?_
                rw [Finset.mem_filter] at hp
                have hnot := hp.2.2
                omega
          _ ≤ ∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [hsum_eq]
      calc
        b * H.card ≤ b * (H_le.card + H_gt.card) := Nat.mul_le_mul_left b hcard_H
        _ = b * H_le.card + b * H_gt.card := Nat.mul_add _ _ _
        _ ≤ (∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p) +
              (∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p) :=
              Nat.add_le_add hle_part hgt_part
        _ = 2 * (∑ p : Fin (4 ^ b), (ParamProg.step pivot ltB eqB gtB).queries p) :=
              (Nat.two_mul _).symm

/-! ## Hit-Gated Coordinate-Comparison Oracle Step Machines -/

/-- A single-query hit-gated coordinate-comparison step machine over `m` coordinates in `Fin W`.
Notice that `ltB` and `gtB` have no access to the label oracle `lbl : ℕ → Bool`; only `eqB` (entered
when `ω i = pivot`, i.e., a coordinate hit on `i`) receives `lbl` evaluated on `thresholds i`. -/
inductive StepProg (m W : ℕ) (thresholds : Fin m → List ℕ) (R : Type) : Type
  | ret (r : R) : StepProg m W thresholds R
  | cmp (i : Fin m) (pivot : Fin W)
      (ltB : StepProg m W thresholds R)
      (eqB : (Fin (thresholds i).length → Bool) → StepProg m W thresholds R)
      (gtB : StepProg m W thresholds R) : StepProg m W thresholds R

/-- Evaluate a `StepProg` on seed `ω : Fin m → Fin W` and threshold oracle `lbl : ℕ → Bool`. -/
def StepProg.eval {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) : StepProg m W thresholds R → R
  | .ret r => r
  | .cmp i pivot ltB eqB gtB =>
      if ω i < pivot then ltB.eval ω lbl
      else if ω i = pivot then (eqB fun k => lbl ((thresholds i).get k)).eval ω lbl
      else gtB.eval ω lbl

/-- Comparison-depth bound predicate for a `StepProg`. -/
def StepProg.DepthLe {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type} :
    StepProg m W thresholds R → ℕ → Prop
  | .ret _, _ => True
  | .cmp _ _ _ _ _, 0 => False
  | .cmp _ _ ltB eqB gtB, d + 1 =>
      ltB.DepthLe d ∧ (∀ f, (eqB f).DepthLe d) ∧ gtB.DepthLe d

/-- Sequentially query a list of thresholds `ts : List ℕ` in an `OracleProg ℕ Bool Ans`. -/
def askList {Ans : Type} :
    (ts : List ℕ) → ((Fin ts.length → Bool) → OracleProg ℕ Bool Ans) → OracleProg ℕ Bool Ans
  | [], cont => cont Fin.elim0
  | t :: ts, cont =>
      .query t fun b =>
        askList ts fun rest =>
          cont (Fin.cases b rest)

lemma askList_eval {Ans : Type} (ts : List ℕ)
    (cont : (Fin ts.length → Bool) → OracleProg ℕ Bool Ans) (lbl : ℕ → Bool) :
    (askList ts cont).eval lbl = (cont fun k => lbl (ts.get k)).eval lbl := by
  induction ts with
  | nil =>
      dsimp only [askList]
      congr 2
      funext k
      exact Fin.elim0 k
  | cons t ts ih =>
      simp only [askList, OracleProg.eval]
      rw [ih]
      congr 2
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro j
        rfl

lemma askList_allQueriesIn {Ans : Type} (ts : List ℕ)
    (cont : (Fin ts.length → Bool) → OracleProg ℕ Bool Ans)
    (lbl : ℕ → Bool) (allowed : Finset ℕ)
    (hts : ∀ t ∈ ts, t ∈ allowed)
    (hcont : allQueriesIn (cont fun k => lbl (ts.get k)) lbl allowed) :
    allQueriesIn (askList ts cont) lbl allowed := by
  induction ts with
  | nil =>
      have heq : (Fin.elim0 : Fin 0 → Bool) = (fun k => lbl ([].get k)) := by
        funext k
        exact Fin.elim0 k
      dsimp only [askList]
      rw [heq]
      exact hcont
  | cons t ts ih =>
      refine ⟨hts t List.mem_cons_self, ?_⟩
      refine ih (fun rest => cont (Fin.cases (lbl t) rest))
        (fun s hs => hts s (List.mem_cons_of_mem t hs)) ?_
      convert hcont using 2
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro j
        rfl

/-- Compile a single `StepProg` for fixed seed `ω` into an `OracleProg ℕ Bool Ans`. -/
def StepProg.compile {m W : ℕ} {thresholds : Fin m → List ℕ} {R Ans : Type}
    (ω : Fin m → Fin W) :
    StepProg m W thresholds R → (R → OracleProg ℕ Bool Ans) → OracleProg ℕ Bool Ans
  | .ret r, cont => cont r
  | .cmp i pivot ltB eqB gtB, cont =>
      if ω i < pivot then ltB.compile ω cont
      else if ω i = pivot then
        askList (thresholds i) fun vals => (eqB vals).compile ω cont
      else gtB.compile ω cont

lemma StepProg.compile_eval {m W : ℕ} {thresholds : Fin m → List ℕ} {R Ans : Type}
    (ω : Fin m → Fin W) (s : StepProg m W thresholds R)
    (cont : R → OracleProg ℕ Bool Ans) (lbl : ℕ → Bool) :
    (s.compile ω cont).eval lbl = (cont (s.eval ω lbl)).eval lbl := by
  induction s with
  | ret r => rfl
  | cmp i pivot ltB eqB gtB ihLt ihEq ihGt =>
      simp only [StepProg.compile, StepProg.eval]
      by_cases hlt : ω i < pivot
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        exact ihLt
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        by_cases heq : ω i = pivot
        · rw [ite_eq_left heq, ite_eq_left heq, askList_eval]
          exact ihEq _
        · rw [ite_eq_right heq, ite_eq_right heq]
          exact ihGt

/-- Raw (un-deduplicated) compilation of an `OracleProg Q R Ans` through `stepSim` at fixed `ω`. -/
def compileProgRaw {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W) :
    OracleProg Q R Ans → OracleProg ℕ Bool Ans
  | .done ans => .done ans
  | .query q next => (stepSim q).compile ω fun r => compileProgRaw stepSim ω (next r)

/-- Deduplicated threshold-query compilation of `P : OracleProg Q R Ans` at fixed seed `ω`. -/
def compileProg {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W)
    (P : OracleProg Q R Ans) : OracleProg ℕ Bool Ans :=
  dedup (compileProgRaw stepSim ω P)

lemma compileProgRaw_eval {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W)
    (P : OracleProg Q R Ans) (lbl : ℕ → Bool) :
    (compileProgRaw stepSim ω P).eval lbl = P.eval (fun q => (stepSim q).eval ω lbl) := by
  induction P with
  | done _ => rfl
  | query q next ih =>
      simp only [compileProgRaw, OracleProg.eval, StepProg.compile_eval]
      exact ih _

@[simp]
theorem compileProg_eval {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W)
    (P : OracleProg Q R Ans) (lbl : ℕ → Bool) :
    (compileProg stepSim ω P).eval lbl = P.eval (fun q => (stepSim q).eval ω lbl) := by
  simp [compileProg, compileProgRaw_eval]

/-- Whether coordinate `i` is hit (`ω i = pivot`) during `s` or its continuation `cont`. -/
def StepProg.hitCoord {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) (i : Fin m) :
    StepProg m W thresholds R → (R → Bool) → Bool
  | .ret r, cont => cont r
  | .cmp j pivot ltB eqB gtB, cont =>
      if ω j < pivot then ltB.hitCoord ω lbl i cont
      else if ω j = pivot then
        decide (j = i) || (eqB fun k => lbl ((thresholds j).get k)).hitCoord ω lbl i cont
      else gtB.hitCoord ω lbl i cont

/-- Whether coordinate `i` is hit anywhere along the execution of `P` on `(ω, lbl)`. -/
def hitCoordProg {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W) (lbl : ℕ → Bool) (i : Fin m) :
    OracleProg Q R Ans → Bool
  | .done _ => false
  | .query q next => (stepSim q).hitCoord ω lbl i fun r => hitCoordProg stepSim ω lbl i (next r)

lemma StepProg.hitCoord_mono {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) (i : Fin m)
    (s : StepProg m W thresholds R) (cont : R → Bool)
    (h : cont (s.eval ω lbl) = true) :
    s.hitCoord ω lbl i cont = true := by
  induction s with
  | ret r => exact h
  | cmp j pivot ltB eqB gtB ihLt ihEq ihGt =>
      simp only [StepProg.hitCoord, StepProg.eval] at h ⊢
      by_cases hlt : ω j < pivot
      · rw [ite_eq_left hlt] at h ⊢
        exact ihLt h
      · rw [ite_eq_right hlt] at h ⊢
        by_cases heq : ω j = pivot
        · rw [ite_eq_left heq] at h ⊢
          rw [ihEq _ h, Bool.or_true]
        · rw [ite_eq_right heq] at h ⊢
          exact ihGt h

lemma StepProg.compile_allQueriesIn {m W : ℕ} {thresholds : Fin m → List ℕ} {R Ans : Type}
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) (allowed : Finset ℕ)
    (s : StepProg m W thresholds R) (cont : R → OracleProg ℕ Bool Ans)
    (tailHit : Fin m → R → Bool)
    (hallowed : ∀ i : Fin m, s.hitCoord ω lbl i (tailHit i) = true →
      ∀ t ∈ thresholds i, t ∈ allowed)
    (hcont : allQueriesIn (cont (s.eval ω lbl)) lbl allowed) :
    allQueriesIn (s.compile ω cont) lbl allowed := by
  induction s with
  | ret r => exact hcont
  | cmp j pivot ltB eqB gtB ihLt ihEq ihGt =>
      simp only [StepProg.compile, StepProg.eval, StepProg.hitCoord] at hallowed hcont ⊢
      by_cases hlt : ω j < pivot
      · simp only [hlt, ↓reduceIte] at hallowed hcont ⊢
        exact ihLt hallowed hcont
      · simp only [hlt, ↓reduceIte] at hallowed hcont ⊢
        by_cases heq : ω j = pivot
        · simp only [heq, ↓reduceIte] at hallowed hcont ⊢
          refine askList_allQueriesIn (thresholds j)
            (fun vals => (eqB vals).compile ω cont) lbl allowed ?_ ?_
          · intro t ht
            exact hallowed j (by simp) t ht
          · refine ihEq (fun k => lbl ((thresholds j).get k)) ?_ hcont
            intro i hi t ht
            exact hallowed i (by rw [hi, Bool.or_true]) t ht
        · simp only [heq, ↓reduceIte] at hallowed hcont ⊢
          exact ihGt hallowed hcont

lemma compileProgRaw_allQueriesIn {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W) (lbl : ℕ → Bool)
    (P : OracleProg Q R Ans) (allowed : Finset ℕ)
    (hallowed : ∀ i : Fin m, hitCoordProg stepSim ω lbl i P = true →
      ∀ t ∈ thresholds i, t ∈ allowed) :
    allQueriesIn (compileProgRaw stepSim ω P) lbl allowed := by
  induction P with
  | done _ => trivial
  | query q next ih =>
      simp only [compileProgRaw, hitCoordProg] at hallowed ⊢
      refine StepProg.compile_allQueriesIn ω lbl allowed (stepSim q)
        (fun r => compileProgRaw stepSim ω (next r))
        (fun i r => hitCoordProg stepSim ω lbl i (next r)) hallowed ?_
      refine ih ((stepSim q).eval ω lbl) ?_
      intro i hi t ht
      exact hallowed i (StepProg.hitCoord_mono ω lbl i (stepSim q) _ hi) t ht

lemma compileProg_queriesUsed_le_hitCoords {m W : ℕ} {thresholds : Fin m → List ℕ}
    {Q R Ans : Type} (stepSim : Q → StepProg m W thresholds R)
    (K : ℕ) (hK : ∀ i : Fin m, (thresholds i).length ≤ K)
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) (P : OracleProg Q R Ans) :
    (compileProg stepSim ω P).queriesUsed lbl ≤
      K * (∑ i : Fin m, if hitCoordProg stepSim ω lbl i P = true then 1 else 0) := by
  let hitSet := Finset.univ.filter fun i : Fin m => hitCoordProg stepSim ω lbl i P = true
  let allowed := hitSet.biUnion fun i => (thresholds i).toFinset
  have hall : allQueriesIn (compileProgRaw stepSim ω P) lbl allowed := by
    refine compileProgRaw_allQueriesIn stepSim ω lbl P allowed ?_
    intro i hi t ht
    rw [Finset.mem_biUnion]
    exact ⟨i, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hi⟩, List.mem_toFinset.mpr ht⟩
  have hsum_eq :
      (∑ i : Fin m, if hitCoordProg stepSim ω lbl i P = true then 1 else 0) = hitSet.card := by
    simp [hitSet, Finset.sum_boole]
  rw [hsum_eq]
  calc
    (compileProg stepSim ω P).queriesUsed lbl
        ≤ allowed.card := dedup_queriesUsed_le_card _ lbl allowed hall
    _ ≤ ∑ i ∈ hitSet, (thresholds i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ hitSet, K := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (List.toFinset_card_le (thresholds i)) (hK i)
    _ = K * hitSet.card := by simp [Finset.sum_const, Nat.mul_comm]

/-- Number of comparisons on coordinate `i` performed during `s` plus continuation `cont`. -/
def StepProg.coordQueries {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) (i : Fin m) :
    StepProg m W thresholds R → (R → ℕ) → ℕ
  | .ret r, cont => cont r
  | .cmp j pivot ltB eqB gtB, cont =>
      (if j = i then 1 else 0) +
        if ω j < pivot then ltB.coordQueries ω lbl i cont
        else if ω j = pivot then
          (eqB fun k => lbl ((thresholds j).get k)).coordQueries ω lbl i cont
        else gtB.coordQueries ω lbl i cont

/-- Total number of comparisons on coordinate `i` along the execution of `P` on `(ω, lbl)`. -/
def coordQueriesProg {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (ω : Fin m → Fin W) (lbl : ℕ → Bool) (i : Fin m) :
    OracleProg Q R Ans → ℕ
  | .done _ => 0
  | .query q next =>
      (stepSim q).coordQueries ω lbl i fun r => coordQueriesProg stepSim ω lbl i (next r)

lemma StepProg.sum_coordQueries_le {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (ω : Fin m → Fin W) (lbl : ℕ → Bool)
    (s : StepProg m W thresholds R) (cont : Fin m → R → ℕ) :
    ∀ d : ℕ, s.DepthLe d →
      (∑ i : Fin m, s.coordQueries ω lbl i (cont i)) ≤
        d + ∑ i : Fin m, cont i (s.eval ω lbl) := by
  induction s with
  | ret r =>
      intro d _
      simp [StepProg.coordQueries, StepProg.eval]
  | cmp j pivot ltB eqB gtB ihLt ihEq ihGt =>
      intro d hd
      cases d with
      | zero => cases hd
      | succ d' =>
          rcases hd with ⟨hLt, hEq, hGt⟩
          simp only [StepProg.coordQueries, StepProg.eval, Finset.sum_add_distrib]
          have hj_sum : (∑ i : Fin m, if j = i then 1 else 0) = 1 := by simp
          rw [hj_sum]
          by_cases hlt : ω j < pivot
          · simp only [ite_eq_left hlt]
            have h := ihLt d' hLt
            omega
          · simp only [ite_eq_right hlt]
            by_cases heq : ω j = pivot
            · simp only [ite_eq_left heq]
              have h := ihEq (fun k => lbl ((thresholds j).get k)) d' (hEq _)
              omega
            · simp only [ite_eq_right heq]
              have h := ihGt d' hGt
              omega

lemma sum_coordQueriesProg_le {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R)
    (C_cmp : ℕ) (hdepth : ∀ q : Q, (stepSim q).DepthLe C_cmp)
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) (P : OracleProg Q R Ans) :
    (∑ i : Fin m, coordQueriesProg stepSim ω lbl i P) ≤
      C_cmp * P.queriesUsed (fun q => (stepSim q).eval ω lbl) := by
  induction P with
  | done _ => simp [coordQueriesProg, OracleProg.queriesUsed]
  | query q next ih =>
      simp only [coordQueriesProg, OracleProg.queriesUsed]
      calc
        (∑ i : Fin m,
            (stepSim q).coordQueries ω lbl i fun r => coordQueriesProg stepSim ω lbl i (next r))
            ≤ C_cmp + ∑ i : Fin m, coordQueriesProg stepSim ω lbl i (next ((stepSim q).eval ω lbl)) :=
              StepProg.sum_coordQueries_le ω lbl (stepSim q) _ C_cmp (hdepth q)
        _ ≤ C_cmp + C_cmp * (next ((stepSim q).eval ω lbl)).queriesUsed
              (fun q' => (stepSim q').eval ω lbl) :=
              Nat.add_le_add_left (ih ((stepSim q).eval ω lbl)) C_cmp
        _ = C_cmp * (1 + (next ((stepSim q).eval ω lbl)).queriesUsed
              (fun q' => (stepSim q').eval ω lbl)) := by ring

/-- Slice a `StepProg` along coordinate `i` (fixing `lbl` and `ω j` for `j ≠ i`) into a single-
coordinate `ParamProg W`. -/
def StepProg.slice {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (lbl : ℕ → Bool) (i : Fin m) (ω : Fin m → Fin W) :
    StepProg m W thresholds R → (R → ParamProg W) → ParamProg W
  | .ret r, cont => cont r
  | .cmp j pivot ltB eqB gtB, cont =>
      if j = i then
        .step pivot
          (ltB.slice lbl i ω cont)
          ((eqB fun k => lbl ((thresholds j).get k)).slice lbl i ω cont)
          (gtB.slice lbl i ω cont)
      else
        if ω j < pivot then ltB.slice lbl i ω cont
        else if ω j = pivot then
          (eqB fun k => lbl ((thresholds j).get k)).slice lbl i ω cont
        else gtB.slice lbl i ω cont

/-- Slice a multi-query `OracleProg` along coordinate `i` into a `ParamProg W`. -/
def sliceOracleProg {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (lbl : ℕ → Bool) (i : Fin m) (ω : Fin m → Fin W) :
    OracleProg Q R Ans → ParamProg W
  | .done _ => .done
  | .query q next =>
      (stepSim q).slice lbl i ω fun r => sliceOracleProg stepSim lbl i ω (next r)

lemma StepProg.slice_hit {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (lbl : ℕ → Bool) (i : Fin m) (ω : Fin m → Fin W) (p : Fin W)
    (s : StepProg m W thresholds R) (cont : R → ParamProg W) :
    (s.slice lbl i ω cont).hit p =
      s.hitCoord (Function.update ω i p) lbl i (fun r => (cont r).hit p) := by
  induction s with
  | ret _ => rfl
  | cmp j pivot ltB eqB gtB ihLt ihEq ihGt =>
      simp only [StepProg.slice, StepProg.hitCoord]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, ParamProg.hit, Function.update_self, decide_true, Bool.true_or]
        by_cases hlt : p < pivot
        · simp [hlt, ihLt]
        · by_cases heq : p = pivot
          · simp [heq]
          · simp [hlt, heq, ihGt]
      · simp only [ite_eq_right hji, Function.update_of_ne hji, decide_eq_false hji, Bool.false_or]
        by_cases hlt : ω j < pivot
        · simp [hlt, ihLt]
        · by_cases heq : ω j = pivot
          · simp [heq, ihEq]
          · simp [hlt, heq, ihGt]

lemma StepProg.slice_queries {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (lbl : ℕ → Bool) (i : Fin m) (ω : Fin m → Fin W) (p : Fin W)
    (s : StepProg m W thresholds R) (cont : R → ParamProg W) :
    (s.slice lbl i ω cont).queries p =
      s.coordQueries (Function.update ω i p) lbl i (fun r => (cont r).queries p) := by
  induction s with
  | ret _ => rfl
  | cmp j pivot ltB eqB gtB ihLt ihEq ihGt =>
      simp only [StepProg.slice, StepProg.coordQueries]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, ParamProg.queries, Function.update_self]
        by_cases hlt : p < pivot
        · simp only [hlt, ↓reduceIte, ihLt]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : p = pivot
          · simp only [heq, ↓reduceIte]
            rw [← heq]
            exact congrArg (1 + ·) (ihEq _)
          · simp only [heq, ↓reduceIte, ihGt]
      · simp only [hji, ↓reduceIte, Function.update_of_ne hji, zero_add]
        by_cases hlt : ω j < pivot
        · simp only [hlt, ↓reduceIte, ihLt]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : ω j = pivot
          · simp only [heq, ↓reduceIte]
            exact ihEq _
          · simp only [heq, ↓reduceIte, ihGt]

lemma sliceOracleProg_hit {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (lbl : ℕ → Bool)
    (i : Fin m) (ω : Fin m → Fin W) (p : Fin W) (P : OracleProg Q R Ans) :
    (sliceOracleProg stepSim lbl i ω P).hit p =
      hitCoordProg stepSim (Function.update ω i p) lbl i P := by
  induction P with
  | done _ => rfl
  | query q next ih =>
      simp only [sliceOracleProg, hitCoordProg, StepProg.slice_hit]
      congr 1
      funext r
      exact ih r

lemma sliceOracleProg_queries {m W : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (stepSim : Q → StepProg m W thresholds R) (lbl : ℕ → Bool)
    (i : Fin m) (ω : Fin m → Fin W) (p : Fin W) (P : OracleProg Q R Ans) :
    (sliceOracleProg stepSim lbl i ω P).queries p =
      coordQueriesProg stepSim (Function.update ω i p) lbl i P := by
  induction P with
  | done _ => rfl
  | query q next ih =>
      simp only [sliceOracleProg, coordQueriesProg, StepProg.slice_queries]
      congr 1
      funext r
      exact ih r

/-- Split `(Fin m → α)` into coordinate `i` and the remaining coordinates `{j : Fin m // j ≠ i}`. -/
def piSplitAt {m : ℕ} {α : Type} (i : Fin m) :
    (Fin m → α) ≃ α × ({j : Fin m // j ≠ i} → α) where
  toFun ω := (ω i, fun j => ω j.1)
  invFun q j := if h : j = i then q.1 else q.2 ⟨j, h⟩
  left_inv ω := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  right_inv q := by
    rcases q with ⟨p, rest⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

lemma piSplitAt_invFun_eq_update {m : ℕ} {α : Type} (i : Fin m)
    (p p₀ : α) (rest : {j : Fin m // j ≠ i} → α) :
    (piSplitAt i).symm (p, rest) = Function.update ((piSplitAt i).symm (p₀, rest)) i p := by
  funext j
  by_cases h : j = i
  · subst h
    simp [piSplitAt]
  · simp [piSplitAt, h]

/-- Universal seed-summed threshold-query inequality for hit-gated step machines: for any
`stepSim : Q → StepProg m (4 ^ b) thresholds R` of comparison depth at most `C_cmp` and threshold
list length at most `K`, any `P : OracleProg Q R Ans`, and any fixed threshold oracle
`lbl : ℕ → Bool`,
`b * ∑ ω, (compileProg stepSim ω P).queriesUsed lbl ≤ (2 * K * C_cmp) * ∑ ω, P.queriesUsed ...`. -/
theorem compileProg_queriesUsed_sum_le {m : ℕ} {thresholds : Fin m → List ℕ} {Q R Ans : Type}
    (b K C_cmp : ℕ)
    (stepSim : Q → StepProg m (4 ^ b) thresholds R)
    (hK : ∀ i : Fin m, (thresholds i).length ≤ K)
    (hdepth : ∀ q : Q, (stepSim q).DepthLe C_cmp)
    (lbl : ℕ → Bool) (P : OracleProg Q R Ans) :
    b * (∑ ω : Fin m → Fin (4 ^ b), (compileProg stepSim ω P).queriesUsed lbl) ≤
      (2 * K * C_cmp) *
        (∑ ω : Fin m → Fin (4 ^ b), P.queriesUsed (fun q => (stepSim q).eval ω lbl)) := by
  have p₀ : Fin (4 ^ b) := ⟨0, Nat.pow_pos (by decide)⟩
  have hcoord : ∀ i : Fin m,
      b * (∑ ω : Fin m → Fin (4 ^ b),
            if hitCoordProg stepSim ω lbl i P = true then 1 else 0) ≤
        2 * (∑ ω : Fin m → Fin (4 ^ b), coordQueriesProg stepSim ω lbl i P) := by
    intro i
    rw [← Equiv.sum_comp (piSplitAt i).symm
          (fun ω => if hitCoordProg stepSim ω lbl i P = true then 1 else 0),
        ← Equiv.sum_comp (piSplitAt i).symm
          (fun ω => coordQueriesProg stepSim ω lbl i P)]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun rest _ => ?_
    let ω₀ := (piSplitAt i).symm (p₀, rest)
    have hlhs :
        (∑ p : Fin (4 ^ b),
          if hitCoordProg stepSim ((piSplitAt i).symm (p, rest)) lbl i P = true then 1 else 0) =
        (∑ p : Fin (4 ^ b),
          if (sliceOracleProg stepSim lbl i ω₀ P).hit p = true then 1 else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [piSplitAt_invFun_eq_update i p p₀ rest, sliceOracleProg_hit]
    have hrhs :
        (∑ p : Fin (4 ^ b),
          coordQueriesProg stepSim ((piSplitAt i).symm (p, rest)) lbl i P) =
        (∑ p : Fin (4 ^ b), (sliceOracleProg stepSim lbl i ω₀ P).queries p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [piSplitAt_invFun_eq_update i p p₀ rest, sliceOracleProg_queries]
    rw [hlhs, hrhs]
    exact paramProg_hit_sum_le b (sliceOracleProg stepSim lbl i ω₀ P)
  have hsum_coords :
      b * (∑ ω : Fin m → Fin (4 ^ b),
            ∑ i : Fin m, if hitCoordProg stepSim ω lbl i P = true then 1 else 0) ≤
        (2 * C_cmp) *
          (∑ ω : Fin m → Fin (4 ^ b), P.queriesUsed (fun q => (stepSim q).eval ω lbl)) := by
    calc
      b * (∑ ω : Fin m → Fin (4 ^ b),
            ∑ i : Fin m, if hitCoordProg stepSim ω lbl i P = true then 1 else 0)
          = b * (∑ i : Fin m,
                  ∑ ω : Fin m → Fin (4 ^ b),
                    if hitCoordProg stepSim ω lbl i P = true then 1 else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin m,
            b * (∑ ω : Fin m → Fin (4 ^ b),
                  if hitCoordProg stepSim ω lbl i P = true then 1 else 0) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin m,
            2 * (∑ ω : Fin m → Fin (4 ^ b), coordQueriesProg stepSim ω lbl i P) :=
            Finset.sum_le_sum fun i _ => hcoord i
      _ = 2 * (∑ i : Fin m, ∑ ω : Fin m → Fin (4 ^ b), coordQueriesProg stepSim ω lbl i P) :=
            (Finset.mul_sum _ _ _).symm
      _ = 2 * (∑ ω : Fin m → Fin (4 ^ b), ∑ i : Fin m, coordQueriesProg stepSim ω lbl i P) := by
            rw [Finset.sum_comm]
      _ ≤ 2 * (∑ ω : Fin m → Fin (4 ^ b),
                C_cmp * P.queriesUsed (fun q => (stepSim q).eval ω lbl)) := by
            refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun ω _ => ?_)
            exact sum_coordQueriesProg_le stepSim C_cmp hdepth ω lbl P
      _ = (2 * C_cmp) *
            (∑ ω : Fin m → Fin (4 ^ b), P.queriesUsed (fun q => (stepSim q).eval ω lbl)) := by
            rw [← Finset.mul_sum, Nat.mul_assoc]
  calc
    b * (∑ ω : Fin m → Fin (4 ^ b), (compileProg stepSim ω P).queriesUsed lbl)
        ≤ b * (∑ ω : Fin m → Fin (4 ^ b),
                K * (∑ i : Fin m, if hitCoordProg stepSim ω lbl i P = true then 1 else 0)) := by
          refine Nat.mul_le_mul_left b (Finset.sum_le_sum fun ω _ => ?_)
          exact compileProg_queriesUsed_le_hitCoords stepSim K hK ω lbl P
    _ = K * (b * (∑ ω : Fin m → Fin (4 ^ b),
                    ∑ i : Fin m, if hitCoordProg stepSim ω lbl i P = true then 1 else 0)) := by
          rw [← Finset.mul_sum]
          ring
    _ ≤ K * ((2 * C_cmp) *
              (∑ ω : Fin m → Fin (4 ^ b), P.queriesUsed (fun q => (stepSim q).eval ω lbl))) :=
          Nat.mul_le_mul_left K hsum_coords
    _ = (2 * K * C_cmp) *
          (∑ ω : Fin m → Fin (4 ^ b), P.queriesUsed (fun q => (stepSim q).eval ω lbl)) := by
          ring

end TruthMines.Results.RandomizedTarskiTripling
