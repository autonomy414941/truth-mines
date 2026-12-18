import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.ShannonCapacityComputability.MatchingSplitFactor

/-!
# Exact Auxiliary-Factor Shannon Capacity on Chvátal's Graph, Cycle Mycielskians, and Schrijver Graphs

In `arXiv:2612.24294v1` (Theorem 26.1 & Lemma 26.2), Chen, Chen, Liang, Mao, & Zuoning construct
dimension-`2` ordered fitting certificates on circular graphs whose homomorphism pullbacks reach
only graphs with circular chromatic number `χ_c < 3`. This repository's earlier `MatchingSplitCert`
method (`PetersenAuxiliaryFactor.lean`) extended ordered-fitting pullbacks to `χ = χ_c = 3`
(including the Petersen graph `KG(5, 2)`), but its block-degree-`≤ 2` and partial-matching
cross-edge assumptions forced maximum degree `Δ(H) ≤ 3` on every triangle-free target `H`,
limiting its method reach to `3`-colorable targets (`χ(H) ≤ 3`) by Brooks' theorem.

Using our arbitrary-degree `MonoCrossSplitCert` and symmetric fractional-perfect-matching upper
bounds (`OrderedFitFactor.lean`, `MatchingSplitFactor.lean`), this module establishes exact
auxiliary-factor multiplicativity `Λ(G) = α_f(G)` across three canonical triangle-free graph
classes in extremal graph theory—advancing the auxiliary-factor question of Acín, Duan, Roberson,
Sainz, & Winter (*Discrete Appl. Math.* **216**, 2017, 489–501, §6), Lavi & Sason (2026, §8
Question 4), and Chen, Chen, Liang, Mao, & Zuoning (`arXiv:2612.24294v1`, §§25–27), with
accompanying scope-validation coloring witnesses:

1. **Chvátal's `4`-regular triangle-free `4`-chromatic graph (`12` vertices, Chvátal 1970)**:
   - `chvatalGraph_auxiliaryFactor_eq_six`: `Λ(Chvátal) = 6`,
   - `chvatalGraph_auxiliaryFactor_eq_fractionalIndependenceNumber`:
     `Λ(Chvátal) = α_f(Chvátal)` (via a `K_{2,2} ⊔ 4 K_2` monochromatic non-matching cross-split),
   - Scope validation: `chvatalGraph_cliqueFree_three`, `chvatalGraph_degree_four`,
     `chvatalGraph_colorable_four`, and `chvatalGraph_not_colorable_three` (`χ = 4`).
2. **All cycle Mycielskians `μ(C_m)` for `m ≥ 6` (resolving every `4`-chromatic odd-cycle
   Mycielskian `μ(C_{2k+1})` for `2k + 1 ≥ 7`, Mycielski 1955)**:
   - `mycielskian_cycleGraph_auxiliaryFactor_eq`: `Λ(μ(C_m)) = (2m + 1) / 2` for all `m ≥ 6`,
   - `mycielskian_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber`:
     `Λ(μ(C_m)) = α_f(μ(C_m))` for all `m ≥ 6`,
   - Scope validation: `mycielskian_cycleGraph_cliqueFree_three` (`∀ m ≥ 6`) and
     `mycielskian_odd_cycleGraph_fourChromatic` (`χ(μ(C_{2k+1})) = 4` for all `k ≥ 1`).
3. **All triangle-free Schrijver graphs `SG(2k + 2, k)` for `k ≥ 3` (Schrijver 1978)**:
   - `card_schrijverVert_two_mul_add_two`: `|V(SG(2k + 2, k))| = (k + 1)^2`,
   - `schrijverGraph_auxiliaryFactor_eq`:
     `Λ(SG(2k + 2, k)) = (k + 1)^2 / 2` for all `k ≥ 3`,
   - `schrijverGraph_auxiliaryFactor_eq_fractionalIndependenceNumber`:
     `Λ(SG(2k + 2, k)) = α_f(SG(2k + 2, k))` for all `k ≥ 3`,
   - Scope validation: `schrijverGraph_cliqueFree_three` (`∀ k ≥ 3`),
     `schrijverGraph_colorable_four` (`∀ k ≥ 1`), and `schrijverGraph_8_3_not_colorable_three`
     (machine-checking `χ(SG(8, 3)) = 4` at `k = 3`; general `χ(SG(2k + 2, k)) = 4` for all
     `k ≥ 1` holds classically by Schrijver 1978).
-/

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.ShannonCapacitySevenCycle

/-! ## Section 0: One-Sided Kernel-Verified `3`-Colorability Refutation Helper -/

section ThreeColorObstruction

/-- Update a partial `Fin 3`-coloring at vertex `v`. -/
def assignColor {n : ℕ} (st : Fin n → Option (Fin 3)) (v : Fin n) (c : Fin 3) :
    Fin n → Option (Fin 3) :=
  fun u => if u = v then some c else st u

/-- Check whether assigning color `c` to `v` is consistent with all currently colored neighbors. -/
def colorConsistent {n : ℕ} (adj : Fin n → Fin n → Bool) (st : Fin n → Option (Fin 3))
    (v : Fin n) (c : Fin 3) : Bool :=
  (List.finRange n).all fun w =>
    if adj v w then
      match st w with
      | none => true
      | some cw => decide (c ≠ cw)
    else true

/-- Backtracking search over `seq : List (Fin n)` for a proper `3`-coloring extending `st`. -/
def can3ColorSeq {n : ℕ} (adj : Fin n → Fin n → Bool) :
    List (Fin n) → (Fin n → Option (Fin 3)) → Bool
  | [], _ => true
  | v :: rest, st =>
      (List.finRange 3).any fun c =>
        colorConsistent adj st v c && can3ColorSeq adj rest (assignColor st v c)

lemma colorConsistent_of_coloring {n : ℕ} (adj : Fin n → Fin n → Bool)
    (f : Fin n → Fin 3) (hadj : ∀ u v, adj u v = true → f u ≠ f v)
    (st : Fin n → Option (Fin 3)) (hst : ∀ u c, st u = some c → f u = c)
    (v : Fin n) :
    colorConsistent adj st v (f v) = true := by
  unfold colorConsistent
  rw [List.all_eq_true]
  intro w _
  by_cases hvw : adj v w = true
  · simp only [hvw, ↓reduceIte]
    cases hw : st w with
    | none => rfl
    | some cw =>
        have hfcw : f w = cw := hst w cw hw
        subst hfcw
        exact decide_eq_true (hadj v w hvw)
  · have hf : adj v w = false := Bool.eq_false_iff.mpr hvw
    simp [hf]

/-- One-sided completeness of `can3ColorSeq`: if `f` is a proper `3`-coloring of `adj` extending
the partial assignment `st`, then `can3ColorSeq adj seq st = true` for every vertex list `seq`
(so `can3ColorSeq adj seq st = false` refutes the existence of any such `3`-coloring). -/
lemma can3ColorSeq_complete {n : ℕ} (adj : Fin n → Fin n → Bool)
    (f : Fin n → Fin 3) (hadj : ∀ u v, adj u v = true → f u ≠ f v) :
    ∀ (seq : List (Fin n)) (st : Fin n → Option (Fin 3)),
      (∀ u c, st u = some c → f u = c) →
      can3ColorSeq adj seq st = true
  | [], _, _ => rfl
  | v :: rest, st, hst => by
      unfold can3ColorSeq
      rw [List.any_eq_true]
      refine ⟨f v, List.mem_finRange (f v), ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨colorConsistent_of_coloring adj f hadj st hst v, ?_⟩
      apply can3ColorSeq_complete adj f hadj rest (assignColor st v (f v))
      intro u c huc
      unfold assignColor at huc
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, Option.some.injEq] at huc
        exact huc
      · simp only [huv, ↓reduceIte] at huc
        exact hst u c huc

private lemma sigma3_injective (c₀ c₁ : Fin 3) (hc01 : c₀ ≠ c₁) :
    Function.Injective (fun x : Fin 3 => if x = c₀ then (0 : Fin 3) else if x = c₁ then 1 else 2) := by
  intro a b hab
  dsimp only at hab
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases a <;> fin_cases b <;> simp_all

/-- Any `3`-coloring of `G` can be permuted so that two adjacent anchor vertices `u₀ ~ u₁`
receive colors `0` and `1` respectively, enabling fast kernel-checked refutation from
`assignColor (assignColor (fun _ => none) u₀ 0) u₁ 1`. -/
theorem not_colorable_three_of_can3ColorSeq_false {n : ℕ} {G : SimpleGraph (Fin n)}
    (adj : Fin n → Fin n → Bool) (hadj_iff : ∀ u v, adj u v = true → G.Adj u v)
    (u₀ u₁ : Fin n) (h01 : G.Adj u₀ u₁) (_hne01 : u₀ ≠ u₁) (seq : List (Fin n))
    (hfalse : can3ColorSeq adj seq
      (assignColor (assignColor (fun _ => none) u₀ 0) u₁ 1) = false) :
    ¬ G.Colorable 3 := by
  rintro ⟨col⟩
  have hc01 : col u₀ ≠ col u₁ := col.valid h01
  let σ : Fin 3 → Fin 3 := fun x =>
    if x = col u₀ then 0 else if x = col u₁ then 1 else 2
  have hσ_inj : Function.Injective σ := sigma3_injective (col u₀) (col u₁) hc01
  let f : Fin n → Fin 3 := fun v => σ (col v)
  have hf_adj : ∀ u v, adj u v = true → f u ≠ f v := by
    intro u v huv heq
    exact col.valid (hadj_iff u v huv) (hσ_inj heq)
  have hst : ∀ u c,
      assignColor (assignColor (fun _ => none) u₀ 0) u₁ 1 u = some c → f u = c := by
    intro u c huc
    unfold assignColor at huc
    by_cases hu1 : u = u₁
    · subst hu1
      simp only [↓reduceIte, Option.some.injEq] at huc
      subst huc
      have hne : col u ≠ col u₀ := hc01.symm
      dsimp only [f, σ]
      simp [hne]
    · simp only [hu1, ↓reduceIte] at huc
      by_cases hu0 : u = u₀
      · subst hu0
        simp only [↓reduceIte, Option.some.injEq] at huc
        subst huc
        dsimp only [f, σ]
        simp
      · simp [hu0] at huc
  have htrue := can3ColorSeq_complete adj f hf_adj seq _ hst
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end ThreeColorObstruction

/-! ## Section 1: Chvátal's `4`-Regular Triangle-Free `4`-Chromatic Graph (`12` Vertices) -/

section ChvatalGraph

/-- Adjacency predicate of Chvátal's `12`-vertex `4`-regular triangle-free `4`-chromatic graph
(Chvátal, *J. Combin. Theory* **9** (1970), 93–94), in its `ℤ/4ℤ` three-orbit presentation. -/
def chvatalAdjBool (u v : Fin 12) : Bool :=
  let a := u.1
  let b := v.1
  let dir (x y : ℕ) : Bool :=
    ((x < 4) && (y == (x + 1) % 4 || y == 4 + x || y == 8 + x)) ||
    ((4 ≤ x && x < 8) &&
      (y == 4 + (x - 4 + 2) % 4 || y == 8 + (x - 4 + 1) % 4 || y == 8 + (x - 4 + 2) % 4)) ||
    ((8 ≤ x && x < 12) && (y == 8 + (x - 8 + 2) % 4))
  (a != b) && (dir a b || dir b a)

/-- Chvátal's `12`-vertex `4`-regular triangle-free `4`-chromatic graph. -/
def chvatalGraph : SimpleGraph (Fin 12) where
  Adj u v := chvatalAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel chvatalGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (chvatalAdjBool u v = true))

/-- Every vertex of `chvatalGraph` has degree `4`. -/
theorem chvatalGraph_degree_four :
    ∀ v : Fin 12, (chvatalGraph.neighborFinset v).card = 4 := by
  decide

/-- Explicit proper `4`-coloring of `chvatalGraph`. -/
theorem chvatalGraph_colorable_four : chvatalGraph.Colorable 4 := by
  let c : Fin 12 → Fin 4 := ![2, 0, 3, 1, 3, 1, 2, 0, 1, 1, 0, 0]
  have hvalid : ∀ u v : Fin 12, chvatalGraph.Adj u v → c u ≠ c v := by decide
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} h => hvalid u v h)⟩

/-- `chvatalGraph` is not `3`-colorable (`χ(chvatalGraph) = 4`). -/
theorem chvatalGraph_not_colorable_three : ¬ chvatalGraph.Colorable 3 := by
  apply not_colorable_three_of_can3ColorSeq_false chvatalAdjBool (fun _ _ h => h)
    1 5 (by decide) (by decide) [0, 2, 3, 7, 8, 10, 4, 6, 9, 11]
  decide

/-- Parity equivalence `Fin 12 ≃ Fin 6 ⊕ Fin 6` (`2k ↦ inl k`, `2k + 1 ↦ inr k`) splitting
`chvatalGraph` into two induced `K_{3,3} \ e` blocks joined by `K_{2,2} ⊔ 4 K_2`. -/
def chvatalParityEquiv : Fin 12 ≃ Fin 6 ⊕ Fin 6 where
  toFun v :=
    if v.1 % 2 = 0 then Sum.inl ⟨v.1 / 2, by omega⟩
    else Sum.inr ⟨v.1 / 2, by omega⟩
  invFun s := match s with
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  left_inv v := by
    apply Fin.ext
    by_cases h : v.1 % 2 = 0 <;> simp [h] <;> omega
  right_inv s := by
    rcases s with i | i
    · have h0 : (2 * i.1) % 2 = 0 := by omega
      have h1 : (2 * i.1) / 2 = i.1 := by omega
      simp only [h0, ↓reduceIte, Sum.inl.injEq]
      exact Fin.ext h1
    · have h0 : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
      have h1 : (2 * i.1 + 1) / 2 = i.1 := by omega
      simp only [h0, ↓reduceIte, Sum.inr.injEq]
      exact Fin.ext h1

abbrev chvatalSplitGraph : SimpleGraph (Fin 6 ⊕ Fin 6) :=
  chvatalGraph.comap chvatalParityEquiv.symm

instance : DecidableRel chvatalSplitGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (chvatalGraph.Adj (chvatalParityEquiv.symm x) (chvatalParityEquiv.symm y)))

/-- Explicit `MonoCrossSplitCert` on `chvatalSplitGraph` with non-matching `K_{2,2} ⊔ 4 K_2`
cross-edges. -/
def chvatalMonoCrossSplitCert : MonoCrossSplitCert chvatalSplitGraph where
  slopeA :=
    { bound := 2
      ord := ![2, 2, 1, 0, 1, 0]
      slope := ![(3 : ℚ), 3, 2, 0, 2, 0]
      ord_ne := by decide
      proper := by decide
      merge := by decide }
  slopeB :=
    { bound := 2
      ord := ![2, 2, 1, 0, 1, 0]
      slope := ![(2 : ℚ), 2, 3, 0, 3, 0]
      ord_ne := by decide
      proper := by decide
      merge := by decide }
  crossSlopeA := ![(2 : ℚ), 2, 3, 0, 0, 3]
  crossSlopeB := ![(3 : ℚ), 3, 0, 2, 2, 0]
  cross_adj := by decide

/-- Explicit perfect matching on `chvatalGraph` (`0 ↔ 1`, `2 ↔ 3`, `4 ↔ 9`, `6 ↔ 11`, `8 ↔ 7`,
`10 ↔ 5`). -/
def chvatalMatch : Fin 12 → Fin 12 :=
  ![1, 0, 3, 2, 9, 10, 11, 8, 7, 4, 5, 6]

lemma chvatalMatch_involutive : Function.Involutive chvatalMatch := by
  intro v; fin_cases v <;> rfl

lemma chvatalMatch_adj : ∀ v : Fin 12, chvatalGraph.Adj v (chvatalMatch v) := by decide

/-- `chvatalGraph` is triangle-free. -/
theorem chvatalGraph_cliqueFree_three : chvatalGraph.CliqueFree 3 := by
  let φ : chvatalGraph →g chvatalSplitGraph :=
    { toFun := chvatalParityEquiv
      map_rel' := by
        intro u v h
        simpa [chvatalSplitGraph] using h }
  exact cliqueFree_three_of_hom φ chvatalMonoCrossSplitCert.cliqueFree_three

/-- **Exact Auxiliary-Factor Shannon Capacity of Chvátal's `4`-Chromatic Graph**:
`Λ(chvatalGraph) = 6`. -/
theorem chvatalGraph_auxiliaryFactor_eq_six :
    auxiliaryFactor chvatalGraph = 6 := by
  let φ : chvatalGraph →g chvatalSplitGraph :=
    { toFun := chvatalParityEquiv
      map_rel' := by
        intro u v h
        simpa [chvatalSplitGraph] using h }
  let π : Fin 12 ≃ Fin 12 := chvatalMatch_involutive.toPerm
  have h := auxiliaryFactor_eq_half_of_hom_monoCrossSplit_adjEquiv φ
    chvatalMonoCrossSplitCert π chvatalMatch_adj
  rw [h]
  norm_num

/-- **Exact Auxiliary-Factor Multiplicativity on Chvátal's `4`-Chromatic Graph**:
`Λ(chvatalGraph) = α_f(chvatalGraph)`. -/
theorem chvatalGraph_auxiliaryFactor_eq_fractionalIndependenceNumber :
    auxiliaryFactor chvatalGraph = fractionalIndependenceNumber chvatalGraph := by
  let φ : chvatalGraph →g chvatalSplitGraph :=
    { toFun := chvatalParityEquiv
      map_rel' := by
        intro u v h
        simpa [chvatalSplitGraph] using h }
  let π : Fin 12 ≃ Fin 12 := chvatalMatch_involutive.toPerm
  exact auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_adjEquiv φ
    chvatalMonoCrossSplitCert π chvatalMatch_adj

end ChvatalGraph

/-! ## Section 2: Mycielskians and All Cycle Mycielskians `μ(C_m)` for `m ≥ 6` -/

section MycielskianCycles

/-- The Mycielskian `μ(G)` of a graph `G` on `V ⊕ V ⊕ Unit` (Mycielski, *Colloq. Math.* **3**
(1955), 161–162; corresponding to the `r = 1` single-step case of the generalized Mycielskian
`TruthMines.MycielskiHaemers.mycielski G 1` in `TruthMines/MycielskiHaemers/Basic.lean`):
- `Sum.inl x`: base copy `X`;
- `Sum.inr (Sum.inl y)`: shadow independent set `Y`;
- `Sum.inr (Sum.inr ())`: apex vertex `z`. -/
def mycielskian {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr (Sum.inl v) => G.Adj u v
    | Sum.inr (Sum.inl u), Sum.inl v => G.Adj u v
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => True
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (u | (u | ⟨⟩)) (v | (v | ⟨⟩)) h <;> try exact False.elim h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · trivial
    · trivial⟩
  loopless := ⟨by
    rintro (u | (u | ⟨⟩)) h
    · exact G.ne_of_adj h rfl
    · exact h
    · exact h⟩

/-- If `G` is `c`-colorable, `μ(G)` is `(c + 1)`-colorable. -/
theorem mycielskian_colorable_succ {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (hcol : G.Colorable c) : (mycielskian G).Colorable (c + 1) := by
  rcases hcol with ⟨col⟩
  let f : V ⊕ V ⊕ Unit → Fin (c + 1) := fun a => match a with
    | Sum.inl x => ⟨(col x).1, Nat.lt_succ_of_lt (col x).2⟩
    | Sum.inr (Sum.inl y) => ⟨(col y).1, Nat.lt_succ_of_lt (col y).2⟩
    | Sum.inr (Sum.inr ()) => ⟨c, Nat.lt_succ_self c⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  rintro (u | (u | ⟨⟩)) (v | (v | ⟨⟩)) hadj heq <;> try exact False.elim hadj
  · have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    exact col.valid hadj (Fin.ext hval)
  · have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    exact col.valid hadj (Fin.ext hval)
  · have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    exact col.valid hadj (Fin.ext hval)
  · have hlt := (col u).2
    have hval : (col u).1 = c := congrArg Fin.val heq
    omega
  · have hlt := (col v).2
    have hval : c = (col v).1 := congrArg Fin.val heq
    omega

/-- **Mycielski's Chromatic Lower-Bound Theorem (1955)**:
If `G` is not `c`-colorable (`c ≥ 1`), then `μ(G)` is not `(c + 1)`-colorable. -/
theorem mycielskian_not_colorable_succ {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (hnot : ¬ G.Colorable c) : ¬ (mycielskian G).Colorable (c + 1) := by
  rintro ⟨col⟩
  apply hnot
  set c₀ : Fin (c + 1) := col (Sum.inr (Sum.inr ())) with hc₀_def
  have hc₀_lt : c₀.1 < c + 1 := c₀.2
  let compress : { x : Fin (c + 1) // x ≠ c₀ } → Fin c := fun ⟨x, hx⟩ =>
    if hlt : x.1 < c₀.1 then
      ⟨x.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hc₀_lt)⟩
    else
      ⟨x.1 - 1, by
        have hx_ne : x.1 ≠ c₀.1 := fun h => hx (Fin.ext h)
        have hx_lt : x.1 < c + 1 := x.2
        have hx_pos : 1 ≤ x.1 := by omega
        omega⟩
  have hcomp_inj : ∀ a b : { x : Fin (c + 1) // x ≠ c₀ }, compress a = compress b → a.1 = b.1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    have hval := congrArg Fin.val heq
    have hx_ne : x.1 ≠ c₀.1 := fun h => hx (Fin.ext h)
    have hy_ne : y.1 ≠ c₀.1 := fun h => hy (Fin.ext h)
    dsimp only [compress] at hval
    split_ifs at hval with h1 h2 h2
    · exact Fin.ext hval
    · exfalso; dsimp only at hval; omega
    · exfalso; dsimp only at hval; omega
    · dsimp only at hval ⊢
      apply Fin.ext
      omega
  have hy_ne : ∀ y : V, col (Sum.inr (Sum.inl y)) ≠ c₀ := fun y => by
    rw [hc₀_def]
    exact col.valid (show (mycielskian G).Adj (Sum.inr (Sum.inl y)) (Sum.inr (Sum.inr ())) from trivial)
  let raw : V → { x : Fin (c + 1) // x ≠ c₀ } := fun v =>
    if h : col (Sum.inl v) = c₀ then ⟨col (Sum.inr (Sum.inl v)), hy_ne v⟩
    else ⟨col (Sum.inl v), h⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => compress (raw v)) ?_⟩
  intro u v hadj heq
  have hraw : (raw u).1 = (raw v).1 := hcomp_inj (raw u) (raw v) heq
  dsimp only [raw] at hraw
  by_cases hu : col (Sum.inl u) = c₀ <;> by_cases hv : col (Sum.inl v) = c₀
  · exact col.valid (show (mycielskian G).Adj (Sum.inl u) (Sum.inl v) from hadj) (hu.trans hv.symm)
  · simp only [hu, hv, ↓reduceDIte] at hraw
    exact col.valid (show (mycielskian G).Adj (Sum.inr (Sum.inl u)) (Sum.inl v) from hadj) hraw
  · simp only [hu, hv, ↓reduceDIte] at hraw
    exact col.valid (show (mycielskian G).Adj (Sum.inl u) (Sum.inr (Sum.inl v)) from hadj) hraw
  · simp only [hu, hv, ↓reduceDIte] at hraw
    exact col.valid (show (mycielskian G).Adj (Sum.inl u) (Sum.inl v) from hadj) hraw

private lemma cycleGraph_adj_nat {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (SimpleGraph.cycleGraph m).Adj i j ↔ (i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  have hsub : ∀ a b : Fin (k + 2), a - b = 1 ↔ (b.1 + 1) % (k + 2) = a.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    have h1 : (1 : Fin (k + 2)).1 = 1 := by
      change 1 % (k + 2) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.ext_iff, Fin.val_sub, h1]
    by_cases hlt : b.1 + 1 < k + 2
    · rw [Nat.mod_eq_of_lt hlt]
      constructor
      · intro h
        by_cases hba : b.1 ≤ a.1
        · have : (k + 2 - b.1 + a.1) % (k + 2) = a.1 - b.1 := by
            have heq : k + 2 - b.1 + a.1 = (a.1 - b.1) + (k + 2) := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (k + 2 - b.1 + a.1) % (k + 2) = k + 2 - (b.1 - a.1) := by
            have heq : k + 2 - b.1 + a.1 = k + 2 - (b.1 - a.1) := by omega
            rw [heq, Nat.mod_eq_of_lt (by omega)]
          omega
      · intro h
        rw [← h]
        have heq : k + 2 - b.1 + (b.1 + 1) = 1 + (k + 2) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hb_last : b.1 = k + 1 := by omega
      rw [hb_last]
      have hmod0 : (k + 1 + 1) % (k + 2) = 0 := Nat.mod_self (k + 2)
      rw [hmod0]
      have heq : k + 2 - (k + 1) + a.1 = a.1 + 1 := by omega
      rw [heq]
      constructor
      · intro h
        by_cases ha0 : a.1 = 0
        · exact ha0.symm
        · by_cases ha_last : a.1 = k + 1
          · rw [ha_last, Nat.mod_self] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · intro h
        rw [← h, Nat.mod_eq_of_lt (by omega)]
  rw [hsub i j, hsub j i, or_comm]

/-- Every cycle `C_m` (`m ≥ 3`) is `3`-colorable. -/
theorem cycleGraph_colorable_three (m : ℕ) (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).Colorable 3 := by
  let f : Fin m → Fin 3 := fun i =>
    if i.1 = m - 1 then ⟨2, by omega⟩ else ⟨i.1 % 2, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro i j hadj heq
  rw [cycleGraph_adj_nat hm] at hadj
  have hval := congrArg Fin.val heq
  dsimp only [f] at hval
  have hi := i.2; have hj := j.2
  by_cases hi_last : i.1 = m - 1 <;> by_cases hj_last : j.1 = m - 1 <;>
    simp only [hi_last, hj_last, ↓reduceIte] at hval
  · rcases hadj with h | h <;> {
      rw [hi_last, hj_last, Nat.sub_add_cancel (by omega), Nat.mod_self] at h
      omega }
  · omega
  · omega
  · rcases hadj with h | h
    · have hlt : i.1 + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have hlt : j.1 + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega

/-- Every odd cycle `C_{2k + 1}` (`k ≥ 1`) is not `2`-colorable. -/
theorem cycleGraph_odd_not_colorable_two (k : ℕ) (hk : 1 ≤ k) :
    ¬ (SimpleGraph.cycleGraph (2 * k + 1)).Colorable 2 := by
  rintro ⟨col⟩
  have hm : 3 ≤ 2 * k + 1 := by omega
  have hstep : ∀ t : ℕ, (ht : t < 2 * k + 1) →
      (col ⟨t, ht⟩).1 = ((col ⟨0, by omega⟩).1 + t) % 2 := by
    intro t
    induction t with
    | zero =>
        intro _
        have hlt := (col ⟨0, by omega⟩).2
        omega
    | succ t ih =>
        intro ht
        have ht0 : t < 2 * k + 1 := by omega
        have hadj : (SimpleGraph.cycleGraph (2 * k + 1)).Adj ⟨t, ht0⟩ ⟨t + 1, ht⟩ := by
          rw [cycleGraph_adj_nat hm]
          left
          exact Nat.mod_eq_of_lt ht
        have hne : (col ⟨t, ht0⟩).1 ≠ (col ⟨t + 1, ht⟩).1 := fun h =>
          col.valid hadj (Fin.ext h)
        have hc1 := (col ⟨t, ht0⟩).2
        have hc2 := (col ⟨t + 1, ht⟩).2
        have hih := ih ht0
        omega
  have hlast := hstep (2 * k) (by omega)
  have hadj_wrap : (SimpleGraph.cycleGraph (2 * k + 1)).Adj ⟨2 * k, by omega⟩ ⟨0, by omega⟩ := by
    rw [cycleGraph_adj_nat hm]
    left
    exact Nat.mod_self (2 * k + 1)
  have hne_wrap : (col ⟨2 * k, by omega⟩).1 ≠ (col ⟨0, by omega⟩).1 := fun h =>
    col.valid hadj_wrap (Fin.ext h)
  have hc0 := (col ⟨0, by omega⟩).2
  omega

/-- **Every odd-cycle Mycielskian `μ(C_{2k+1})` (`k ≥ 1`) is genuinely `4`-chromatic**
(`4`-colorable and not `3`-colorable). -/
theorem mycielskian_odd_cycleGraph_fourChromatic (k : ℕ) (hk : 1 ≤ k) :
    (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))).Colorable 4 ∧
      ¬ (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))).Colorable 3 :=
  ⟨mycielskian_colorable_succ (cycleGraph_colorable_three (2 * k + 1) (by omega)),
   mycielskian_not_colorable_succ (cycleGraph_odd_not_colorable_two k hk)⟩

private lemma sum_cycleGraph_adj_ite {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (c : ℝ) :
    ∑ j : Fin m, (if (SimpleGraph.cycleGraph m).Adj i j then c else 0) = 2 * c := by
  classical
  let j₁ : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let j₂ : Fin m := ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  have hj12_ne : j₁ ≠ j₂ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j₁, j₂] at hval
    have hi := i.2
    by_cases h0 : i.1 = 0
    · rw [h0] at hval
      simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hval
      omega
    · by_cases hlast : i.1 = m - 1
      · rw [hlast] at hval
        have h1 : (m - 1 + 1) % m = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have h2 : (m - 1 + (m - 1)) % m = m - 2 := by
          have : m - 1 + (m - 1) = (m - 2) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval
        omega
      · have h1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (i.1 + (m - 1)) % m = i.1 - 1 := by
          have : i.1 + (m - 1) = (i.1 - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval
        omega
  have hadj_iff : ∀ j : Fin m, (SimpleGraph.cycleGraph m).Adj i j ↔ j = j₁ ∨ j = j₂ := by
    intro j
    rw [cycleGraph_adj_nat hm]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (Fin.ext h1.symm)
      · right
        apply Fin.ext
        dsimp only [j₂]
        have hj := j.2
        have hmod : (j.1 + 1 + (m - 1)) % m = (i.1 + (m - 1)) % m := by
          calc (j.1 + 1 + (m - 1)) % m = ((j.1 + 1) % m + (m - 1)) % m :=
                (Nat.mod_add_mod _ _ _).symm
            _ = (i.1 + (m - 1)) % m := by rw [h2]
        have hsimp : (j.1 + 1 + (m - 1)) % m = j.1 := by
          have : j.1 + 1 + (m - 1) = j.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        omega
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        dsimp only [j₂]
        have hi := i.2
        calc ((i.1 + (m - 1)) % m + 1) % m = (i.1 + (m - 1) + 1) % m := Nat.mod_add_mod _ _ _
          _ = (i.1 + m) % m := by congr 1; omega
          _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simp_rw [hadj_iff]
  have hsub : ∑ j : Fin m, (if j = j₁ ∨ j = j₂ then c else 0) =
      ∑ j ∈ ({j₁, j₂} : Finset (Fin m)), (if j = j₁ ∨ j = j₂ then c else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]
  rw [hsub, Finset.sum_pair hj12_ne]
  simp
  ring

/-- Explicit symmetric fractional perfect matching on `μ(C_m)` for every `m ≥ 3`. -/
noncomputable def mycielskianCycleWeights (m : ℕ) :
    (Fin m ⊕ Fin m ⊕ Unit) → (Fin m ⊕ Fin m ⊕ Unit) → ℝ := by
  classical
  exact fun a b => match a, b with
    | Sum.inl i, Sum.inl j =>
        if (SimpleGraph.cycleGraph m).Adj i j then (1 : ℝ) / (2 * (m : ℝ)) else 0
    | Sum.inl i, Sum.inr (Sum.inl j) =>
        if (SimpleGraph.cycleGraph m).Adj i j then ((m : ℝ) - 1) / (2 * (m : ℝ)) else 0
    | Sum.inr (Sum.inl i), Sum.inl j =>
        if (SimpleGraph.cycleGraph m).Adj i j then ((m : ℝ) - 1) / (2 * (m : ℝ)) else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => (1 : ℝ) / (m : ℝ)
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => (1 : ℝ) / (m : ℝ)
    | _, _ => 0

theorem mycielskianCycleWeights_isFractionalPerfectMatching (m : ℕ) (hm : 3 ≤ m) :
    IsFractionalPerfectMatching (mycielskian (SimpleGraph.cycleGraph m))
      (mycielskianCycleWeights m) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) <;>
      simp only [mycielskianCycleWeights] <;>
      try { split_ifs <;> positivity } <;>
      positivity
  · rintro (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) hnz <;>
      simp only [mycielskianCycleWeights] at hnz
    · by_cases h : (SimpleGraph.cycleGraph m).Adj i j
      · exact h
      · simp [h] at hnz
    · by_cases h : (SimpleGraph.cycleGraph m).Adj i j
      · exact h
      · simp [h] at hnz
    · exact absurd rfl hnz
    · by_cases h : (SimpleGraph.cycleGraph m).Adj i j
      · exact h
      · simp [h] at hnz
    · exact absurd rfl hnz
    · trivial
    · exact absurd rfl hnz
    · trivial
    · exact absurd rfl hnz
  · rintro (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) <;>
      simp only [mycielskianCycleWeights]
    · by_cases h : (SimpleGraph.cycleGraph m).Adj i j
      · simp [h, h.symm]
      · have h' : ¬ (SimpleGraph.cycleGraph m).Adj j i := fun hji => h hji.symm
        simp [h, h']
    · by_cases h : (SimpleGraph.cycleGraph m).Adj i j
      · simp [h, h.symm]
      · have h' : ¬ (SimpleGraph.cycleGraph m).Adj j i := fun hji => h hji.symm
        simp [h, h']
    · by_cases h : (SimpleGraph.cycleGraph m).Adj i j
      · simp [h, h.symm]
      · have h' : ¬ (SimpleGraph.cycleGraph m).Adj j i := fun hji => h hji.symm
        simp [h, h']
  · intro u
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    rcases u with i | (i | ⟨⟩)
    · simp only [mycielskianCycleWeights, sum_cycleGraph_adj_ite hm i]
      field_simp [hm_ne]
      ring
    · simp only [mycielskianCycleWeights, sum_cycleGraph_adj_ite hm i, Finset.sum_const_zero]
      field_simp [hm_ne]
      ring
    · simp only [mycielskianCycleWeights, Finset.sum_const_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
      ring

/-- Partition predicate `isB` on `V(μ(C_m))` for `m ≥ 6`:
- `B` consists of `X`-vertices `{1, 2, 3}`, `Y`-vertices `{0, 2, 4}`, and apex `z`;
- `A` consists of `X`-path `4 - 5 - ... - (m - 1) - 0` and `Y \ {0, 2, 4}`. -/
def mycielskianCycleIsB (m : ℕ) : (Fin m ⊕ Fin m ⊕ Unit) → Bool
  | Sum.inl i => decide (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3)
  | Sum.inr (Sum.inl j) => decide (j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4)
  | Sum.inr (Sum.inr ()) => true

def mycielskianCycleSplitEquiv (m : ℕ) :
    (Fin m ⊕ Fin m ⊕ Unit) ≃
      { v : Fin m ⊕ Fin m ⊕ Unit // mycielskianCycleIsB m v = false } ⊕
      { v : Fin m ⊕ Fin m ⊕ Unit // mycielskianCycleIsB m v = true } where
  toFun v :=
    if h : mycielskianCycleIsB m v = true then Sum.inr ⟨v, h⟩
    else Sum.inl ⟨v, Bool.eq_false_iff.mpr h⟩
  invFun s := match s with
    | Sum.inl v => v.1
    | Sum.inr v => v.1
  left_inv v := by
    by_cases h : mycielskianCycleIsB m v = true <;> simp [h]
  right_inv s := by
    rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hnot : ¬ (mycielskianCycleIsB m v = true) := by simp [hv]
      simp [hnot]
    · simp [hv]

/-- Position along the `A`-path `4 - 5 - ... - (m - 1) - 0` in `C_m`. -/
def pathPosA (m : ℕ) (i : Fin m) : ℕ :=
  if 4 ≤ i.1 then i.1 - 4 else m - 4

/-- `3`-color assignment `{0, 1, 2}` on `V(μ(C_m))`. -/
def mycielskianCycleCol (m : ℕ) : (Fin m ⊕ Fin m ⊕ Unit) → ℚ
  | Sum.inl i =>
      if i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 then
        if i.1 = 2 then 2 else 1
      else
        if pathPosA m i % 2 = 0 then 1 else 2
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ()) => 2

/-- `Fin 3` layer assignment (`bound = 2`) on `V(μ(C_m))`. -/
def mycielskianCycleOrd (m : ℕ) : (Fin m ⊕ Fin m ⊕ Unit) → Fin 3
  | Sum.inl i =>
      if i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 then
        if i.1 = 2 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      else
        if pathPosA m i % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  | Sum.inr (Sum.inl j) =>
      if j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  | Sum.inr (Sum.inr ()) => ⟨2, by omega⟩

private lemma pathPosA_adj_diff_one {m : ℕ} (hm : 6 ≤ m) {i j : Fin m}
    (hiA : ¬ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3))
    (hjA : ¬ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3))
    (hadj : (SimpleGraph.cycleGraph m).Adj i j) :
    pathPosA m i + 1 = pathPosA m j ∨ pathPosA m j + 1 = pathPosA m i := by
  rw [cycleGraph_adj_nat (by omega)] at hadj
  have hi := i.2; have hj := j.2
  unfold pathPosA
  rcases hadj with h | h
  · by_cases hi_last : i.1 = m - 1
    · have hj0 : j.1 = 0 := by
        rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self] at h
        exact h.symm
      have h1 : 4 ≤ i.1 := by omega
      have h2 : ¬ (4 ≤ j.1) := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · have hj_eq : j.1 = i.1 + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
      have hi0_not : i.1 ≠ 0 := by omega
      have h1 : 4 ≤ i.1 := by omega
      have h2 : 4 ≤ j.1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
  · by_cases hj_last : j.1 = m - 1
    · have hi0 : i.1 = 0 := by
        rw [hj_last, Nat.sub_add_cancel (by omega), Nat.mod_self] at h
        exact h.symm
      have h1 : ¬ (4 ≤ i.1) := by omega
      have h2 : 4 ≤ j.1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · have hi_eq : i.1 = j.1 + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
      have hj0_not : j.1 ≠ 0 := by omega
      have h1 : 4 ≤ i.1 := by omega
      have h2 : 4 ≤ j.1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega

private lemma pathPosA_same_parity_of_common_Y_in_A {m : ℕ} (hm : 6 ≤ m) {j u w : Fin m}
    (hjA : ¬ (j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4))
    (huA : ¬ (u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3))
    (hwA : ¬ (w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3))
    (hu : (SimpleGraph.cycleGraph m).Adj j u)
    (hw : (SimpleGraph.cycleGraph m).Adj j w) :
    pathPosA m u % 2 = pathPosA m w % 2 := by
  rw [cycleGraph_adj_nat (by omega)] at hu hw
  have hj := j.2; have hu_lt := u.2; have hw_lt := w.2
  unfold pathPosA
  by_cases hj1 : j.1 = 1
  · have hu0 : u.1 = 0 := by
      rcases hu with h | h
      · rw [hj1, Nat.mod_eq_of_lt (by omega)] at h; omega
      · by_cases hul : u.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hul] at h; omega
        · have : u.1 = m - 1 := by omega
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
    have hw0 : w.1 = 0 := by
      rcases hw with h | h
      · rw [hj1, Nat.mod_eq_of_lt (by omega)] at h; omega
      · by_cases hwl : w.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hwl] at h; omega
        · have : w.1 = m - 1 := by omega
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
    have hsame : u.1 = w.1 := hu0.trans hw0.symm
    simp [hsame]
  · by_cases hj3 : j.1 = 3
    · have hu4 : u.1 = 4 := by
        rcases hu with h | h
        · rw [hj3, Nat.mod_eq_of_lt (by omega)] at h; omega
        · by_cases hul : u.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hul] at h; omega
          · have : u.1 = m - 1 := by omega
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
      have hw4 : w.1 = 4 := by
        rcases hw with h | h
        · rw [hj3, Nat.mod_eq_of_lt (by omega)] at h; omega
        · by_cases hwl : w.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hwl] at h; omega
          · have : w.1 = m - 1 := by omega
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
      have hsame : u.1 = w.1 := hu4.trans hw4.symm
      simp [hsame]
    · by_cases hjl : j.1 = m - 1
      · have hu_cases : u.1 = 0 ∨ u.1 = m - 2 := by
          rcases hu with h | h
          · rw [hjl, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; exact Or.inl h.symm
          · by_cases hul : u.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hul] at h; exact Or.inr (by omega)
            · have : u.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
        have hw_cases : w.1 = 0 ∨ w.1 = m - 2 := by
          rcases hw with h | h
          · rw [hjl, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; exact Or.inl h.symm
          · by_cases hwl : w.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hwl] at h; exact Or.inr (by omega)
            · have : w.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
        rcases hu_cases with hu0 | hum2 <;> rcases hw_cases with hw0 | hwm2
        · simp [hu0, hw0]
        · simp [hu0, hwm2, show 4 ≤ m - 2 by omega]; omega
        · simp [hum2, hw0, show 4 ≤ m - 2 by omega]; omega
        · simp [hum2, hwm2]
      · have hj5 : 5 ≤ j.1 := by omega
        have hu_cases : u.1 = j.1 + 1 ∨ u.1 + 1 = j.1 := by
          rcases hu with h | h
          · rw [Nat.mod_eq_of_lt (by omega)] at h; exact Or.inl h.symm
          · by_cases hul : u.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hul] at h; exact Or.inr h
            · have : u.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
        have hw_cases : w.1 = j.1 + 1 ∨ w.1 + 1 = j.1 := by
          rcases hw with h | h
          · rw [Nat.mod_eq_of_lt (by omega)] at h; exact Or.inl h.symm
          · by_cases hwl : w.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hwl] at h; exact Or.inr h
            · have : w.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
        have hu4 : 4 ≤ u.1 := by omega
        have hw4 : 4 ≤ w.1 := by omega
        simp only [hu4, hw4, ↓reduceIte]
        omega

/-- Closed-form `MonoCrossSplitCert` for `μ(C_m)` for every `m ≥ 6`. -/
noncomputable def mycielskianCycleMonoCrossSplitCert (m : ℕ) (hm : 6 ≤ m) :
    MonoCrossSplitCert
      ((mycielskian (SimpleGraph.cycleGraph m)).comap (mycielskianCycleSplitEquiv m).symm) where
  slopeA :=
    { bound := 2
      ord := fun a => mycielskianCycleOrd m a.1
      slope := fun a => mycielskianCycleCol m a.1
      ord_ne := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj heq
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj u v at hadj
        dsimp only at heq
        rcases u with i | (i | ⟨⟩) <;> rcases v with j | (j | ⟨⟩)
        · have hiA : ¬ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) := by simpa [mycielskianCycleIsB] using hu
          have hjA : ¬ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) := by simpa [mycielskianCycleIsB] using hv
          have hdiff := pathPosA_adj_diff_one hm hiA hjA hadj
          have hval := congrArg Fin.val heq
          simp only [mycielskianCycleOrd, hiA, hjA, ↓reduceIte] at hval
          by_cases hp1 : pathPosA m i % 2 = 0 <;> by_cases hp2 : pathPosA m j % 2 = 0 <;>
            simp only [hp1, hp2, ↓reduceIte] at hval <;> omega
        · have hiA : ¬ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) := by simpa [mycielskianCycleIsB] using hu
          have hjA : ¬ (j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4) := by simpa [mycielskianCycleIsB] using hv
          have hval := congrArg Fin.val heq
          simp only [mycielskianCycleOrd, hiA, hjA, ↓reduceIte] at hval
          by_cases hp : pathPosA m i % 2 = 0 <;> simp [hp] at hval
        · exact False.elim hadj
        · have hiA : ¬ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := by simpa [mycielskianCycleIsB] using hu
          have hjA : ¬ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) := by simpa [mycielskianCycleIsB] using hv
          have hval := congrArg Fin.val heq
          simp only [mycielskianCycleOrd, hiA, hjA, ↓reduceIte] at hval
          by_cases hp : pathPosA m j % 2 = 0 <;> simp [hp] at hval
        · exact False.elim hadj
        · simp [mycielskianCycleIsB] at hv
        · exact False.elim hadj
        · simp [mycielskianCycleIsB] at hu
        · exact False.elim hadj
      proper := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj heq
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj u v at hadj
        dsimp only at heq
        rcases u with i | (i | ⟨⟩) <;> rcases v with j | (j | ⟨⟩)
        · have hiA : ¬ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) := by simpa [mycielskianCycleIsB] using hu
          have hjA : ¬ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) := by simpa [mycielskianCycleIsB] using hv
          have hdiff := pathPosA_adj_diff_one hm hiA hjA hadj
          simp only [mycielskianCycleCol, hiA, hjA, ↓reduceIte] at heq
          by_cases hp1 : pathPosA m i % 2 = 0 <;> by_cases hp2 : pathPosA m j % 2 = 0 <;>
            simp only [hp1, hp2, ↓reduceIte] at heq <;> norm_num at heq <;> omega
        · have hiA : ¬ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) := by simpa [mycielskianCycleIsB] using hu
          simp only [mycielskianCycleCol, hiA, ↓reduceIte] at heq
          by_cases hp : pathPosA m i % 2 = 0 <;> simp [hp] at heq
        · exact False.elim hadj
        · have hjA : ¬ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) := by simpa [mycielskianCycleIsB] using hv
          simp only [mycielskianCycleCol, hjA, ↓reduceIte] at heq
          by_cases hp : pathPosA m j % 2 = 0 <;> simp [hp] at heq
        · exact False.elim hadj
        · simp [mycielskianCycleIsB] at hv
        · exact False.elim hadj
        · simp [mycielskianCycleIsB] at hu
        · exact False.elim hadj
      merge := by
        rintro ⟨a, ha⟩ ⟨u, hu⟩ ⟨w, hw⟩ hadj_u hadj_w hord_u hord_w
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj a u at hadj_u
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj a w at hadj_w
        dsimp only at hord_u hord_w ⊢
        rcases a with ia | (ja | ⟨⟩)
        · have hiaA : ¬ (ia.1 = 1 ∨ ia.1 = 2 ∨ ia.1 = 3) := by simpa [mycielskianCycleIsB] using ha
          have hord_ia : (mycielskianCycleOrd m (Sum.inl ia)).1 ≤ 1 := by
            simp only [mycielskianCycleOrd, hiaA, ↓reduceIte]
            split_ifs <;> simp
          have hu_col : mycielskianCycleCol m u = 1 := by
            rcases u with iu | (ju | ⟨⟩)
            · have hiuA : ¬ (iu.1 = 1 ∨ iu.1 = 2 ∨ iu.1 = 3) := by
                simpa [mycielskianCycleIsB] using hu
              simp only [mycielskianCycleOrd, hiuA, ↓reduceIte] at hord_u
              simp only [mycielskianCycleCol, hiuA, ↓reduceIte]
              by_cases hp : pathPosA m iu % 2 = 0
              · simp [hp]
              · simp only [hp, ↓reduceIte] at hord_u
                have hlt1 : 1 < (mycielskianCycleOrd m (Sum.inl ia)).1 := hord_u
                omega
            · have hjuA : ¬ (ju.1 = 0 ∨ ju.1 = 2 ∨ ju.1 = 4) := by
                simpa [mycielskianCycleIsB] using hu
              simp only [mycielskianCycleOrd, hjuA, ↓reduceIte] at hord_u
              omega
            · simp [mycielskianCycleIsB] at hu
          have hw_col : mycielskianCycleCol m w = 1 := by
            rcases w with iw | (jw | ⟨⟩)
            · have hiwA : ¬ (iw.1 = 1 ∨ iw.1 = 2 ∨ iw.1 = 3) := by
                simpa [mycielskianCycleIsB] using hw
              simp only [mycielskianCycleOrd, hiwA, ↓reduceIte] at hord_w
              simp only [mycielskianCycleCol, hiwA, ↓reduceIte]
              by_cases hp : pathPosA m iw % 2 = 0
              · simp [hp]
              · simp only [hp, ↓reduceIte] at hord_w
                have hlt1 : 1 < (mycielskianCycleOrd m (Sum.inl ia)).1 := hord_w
                omega
            · have hjwA : ¬ (jw.1 = 0 ∨ jw.1 = 2 ∨ jw.1 = 4) := by
                simpa [mycielskianCycleIsB] using hw
              simp only [mycielskianCycleOrd, hjwA, ↓reduceIte] at hord_w
              omega
            · simp [mycielskianCycleIsB] at hw
          exact hu_col.trans hw_col.symm
        · have hjaA : ¬ (ja.1 = 0 ∨ ja.1 = 2 ∨ ja.1 = 4) := by simpa [mycielskianCycleIsB] using ha
          rcases u with iu | (ju | ⟨⟩)
          · rcases w with iw | (jw | ⟨⟩)
            · have hiuA : ¬ (iu.1 = 1 ∨ iu.1 = 2 ∨ iu.1 = 3) := by
                simpa [mycielskianCycleIsB] using hu
              have hiwA : ¬ (iw.1 = 1 ∨ iw.1 = 2 ∨ iw.1 = 3) := by
                simpa [mycielskianCycleIsB] using hw
              have hpar := pathPosA_same_parity_of_common_Y_in_A hm hjaA hiuA hiwA hadj_u hadj_w
              simp only [mycielskianCycleCol, hiuA, hiwA, ↓reduceIte, hpar]
            · exact False.elim hadj_w
            · simp [mycielskianCycleIsB] at hw
          · exact False.elim hadj_u
          · simp [mycielskianCycleIsB] at hu
        · simp [mycielskianCycleIsB] at ha }
  slopeB :=
    { bound := 2
      ord := fun b => mycielskianCycleOrd m b.1
      slope := fun b => mycielskianCycleCol m b.1
      ord_ne := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj heq
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj u v at hadj
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rcases u with i | (i | ⟨⟩) <;> rcases v with j | (j | ⟨⟩) <;>
          try exact False.elim hadj
        · have hiB : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by simpa [mycielskianCycleIsB] using hu
          have hjB : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by simpa [mycielskianCycleIsB] using hv
          change (SimpleGraph.cycleGraph m).Adj i j at hadj
          rw [cycleGraph_adj_nat (by omega)] at hadj
          simp only [mycielskianCycleOrd, hiB, hjB, ↓reduceIte] at hval
          rcases hiB with h1 | h1 | h1 <;> rcases hjB with h2 | h2 | h2 <;>
            simp only [h1, h2] at hadj hval <;>
            norm_num at hval <;>
            rcases hadj with ha | ha <;>
            rw [Nat.mod_eq_of_lt (by omega)] at ha <;> omega
        · have hiB : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by simpa [mycielskianCycleIsB] using hu
          have hjB : j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 := by simpa [mycielskianCycleIsB] using hv
          simp only [mycielskianCycleOrd, hiB, hjB, ↓reduceIte] at hval
          by_cases h2 : i.1 = 2 <;> simp [h2] at hval
        · have hiB : i.1 = 0 ∨ i.1 = 2 ∨ j.1 = j.1 := Or.inr (Or.inr rfl)
          have hiB' : i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4 := by simpa [mycielskianCycleIsB] using hu
          have hjB : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by simpa [mycielskianCycleIsB] using hv
          simp only [mycielskianCycleOrd, hiB', hjB, ↓reduceIte] at hval
          by_cases h2 : j.1 = 2 <;> simp [h2] at hval
        · have hiB : i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4 := by simpa [mycielskianCycleIsB] using hu
          simp [mycielskianCycleOrd, hiB] at hval
        · have hjB : j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4 := by simpa [mycielskianCycleIsB] using hv
          simp [mycielskianCycleOrd, hjB] at hval
      proper := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj heq
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj u v at hadj
        dsimp only at heq
        rcases u with i | (i | ⟨⟩) <;> rcases v with j | (j | ⟨⟩) <;>
          try exact False.elim hadj
        · have hiB : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by simpa [mycielskianCycleIsB] using hu
          have hjB : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by simpa [mycielskianCycleIsB] using hv
          change (SimpleGraph.cycleGraph m).Adj i j at hadj
          rw [cycleGraph_adj_nat (by omega)] at hadj
          simp only [mycielskianCycleCol, hiB, hjB, ↓reduceIte] at heq
          rcases hiB with h1 | h1 | h1 <;> rcases hjB with h2 | h2 | h2 <;>
            simp only [h1, h2] at hadj heq <;>
            norm_num at heq <;>
            rcases hadj with ha | ha <;>
            rw [Nat.mod_eq_of_lt (by omega)] at ha <;> omega
        · have hiB : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by simpa [mycielskianCycleIsB] using hu
          simp only [mycielskianCycleCol, hiB, ↓reduceIte] at heq
          by_cases h2 : i.1 = 2 <;> simp [h2] at heq
        · have hjB : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by simpa [mycielskianCycleIsB] using hv
          simp only [mycielskianCycleCol, hjB, ↓reduceIte] at heq
          by_cases h2 : j.1 = 2 <;> simp [h2] at heq
        · simp [mycielskianCycleCol] at heq
        · simp [mycielskianCycleCol] at heq
      merge := by
        rintro ⟨b, hb⟩ ⟨u, hu⟩ ⟨w, hw⟩ hadj_u hadj_w hord_u hord_w
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj b u at hadj_u
        change (mycielskian (SimpleGraph.cycleGraph m)).Adj b w at hadj_w
        dsimp only at hord_u hord_w ⊢
        rcases b with ib | (jb | ⟨⟩)
        · have hibB : ib.1 = 1 ∨ ib.1 = 2 ∨ ib.1 = 3 := by simpa [mycielskianCycleIsB] using hb
          by_cases hib2 : ib.1 = 2
          · have hcol_of_adj2 : ∀ q, mycielskianCycleIsB m q = true →
                (mycielskian (SimpleGraph.cycleGraph m)).Adj (Sum.inl ib) q →
                mycielskianCycleCol m q = 1 := by
              intro q hq hadjq
              rcases q with iq | (jq | ⟨⟩)
              · have hiqB : iq.1 = 1 ∨ iq.1 = 2 ∨ iq.1 = 3 := by
                  simpa [mycielskianCycleIsB] using hq
                simp only [mycielskianCycleCol, hiqB, ↓reduceIte]
                have hne2 : iq.1 ≠ 2 := fun h2 =>
                  (SimpleGraph.cycleGraph m).ne_of_adj hadjq (Fin.ext (hib2.trans h2.symm))
                simp [hne2]
              · exfalso
                have hjqB : jq.1 = 0 ∨ jq.1 = 2 ∨ jq.1 = 4 := by
                  simpa [mycielskianCycleIsB] using hq
                change (SimpleGraph.cycleGraph m).Adj ib jq at hadjq
                rw [cycleGraph_adj_nat (by omega)] at hadjq
                rcases hjqB with hq_val | hq_val | hq_val <;>
                  rcases hadjq with ha | ha <;>
                  simp only [hib2, hq_val] at ha <;>
                  rw [Nat.mod_eq_of_lt (by omega)] at ha <;> omega
              · exact False.elim hadjq
            rw [hcol_of_adj2 u hu hadj_u, hcol_of_adj2 w hw hadj_w]
          · have hord1 : (mycielskianCycleOrd m (Sum.inl ib)).1 = 1 := by
              rcases hibB with h1 | h2 | h3
              · simp [mycielskianCycleOrd, h1]
              · exact absurd h2 hib2
              · simp [mycielskianCycleOrd, h3]
            have hcol0 : ∀ q, mycielskianCycleIsB m q = true →
                (mycielskianCycleOrd m q).1 < 1 → mycielskianCycleCol m q = 0 := by
              rintro (iq | (jq | ⟨⟩)) hq hlt
              · have hiqB : iq.1 = 1 ∨ iq.1 = 2 ∨ iq.1 = 3 := by
                  simpa [mycielskianCycleIsB] using hq
                simp only [mycielskianCycleOrd, hiqB, ↓reduceIte] at hlt
                by_cases h2 : iq.1 = 2 <;> simp [h2] at hlt
              · rfl
              · simp [mycielskianCycleOrd] at hlt
            rw [hord1] at hord_u hord_w
            rw [hcol0 u hu hord_u, hcol0 w hw hord_w]
        · have hjbB : jb.1 = 0 ∨ jb.1 = 2 ∨ jb.1 = 4 := by simpa [mycielskianCycleIsB] using hb
          simp only [mycielskianCycleOrd, hjbB, ↓reduceIte] at hord_u
          omega
        · rcases u with iu | (ju | ⟨⟩) <;> try exact False.elim hadj_u
          rcases w with iw | (jw | ⟨⟩) <;> try exact False.elim hadj_w
          rfl }
  crossSlopeA := fun a => match a.1 with
    | Sum.inl i => if i.1 = 0 ∨ i.1 = 4 then 1 else 0
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr ()) => 0
  crossSlopeB := fun b => match b.1 with
    | Sum.inl i => if i.1 = 1 then mycielskianCycleCol m (Sum.inl ⟨0, by omega⟩)
                   else if i.1 = 3 then mycielskianCycleCol m (Sum.inl ⟨4, by omega⟩)
                   else 0
    | Sum.inr (Sum.inl j) =>
        if j.1 = 0 then mycielskianCycleCol m (Sum.inl ⟨m - 1, by omega⟩)
        else if j.1 = 4 then mycielskianCycleCol m (Sum.inl ⟨5, by omega⟩)
        else 0
    | Sum.inr (Sum.inr ()) => 0
  cross_adj := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    change (mycielskian (SimpleGraph.cycleGraph m)).Adj a b at hadj
    dsimp only
    rcases a with ia | (ja | ⟨⟩) <;> rcases b with ib | (jb | ⟨⟩) <;>
      try exact False.elim hadj
    · have hiaA : ¬ (ia.1 = 1 ∨ ia.1 = 2 ∨ ia.1 = 3) := by simpa [mycielskianCycleIsB] using ha
      have hibB : ib.1 = 1 ∨ ib.1 = 2 ∨ ib.1 = 3 := by simpa [mycielskianCycleIsB] using hb
      change (SimpleGraph.cycleGraph m).Adj ia ib at hadj
      rw [cycleGraph_adj_nat (by omega)] at hadj
      have hia := ia.2; have hib := ib.2
      have hcases : (ia.1 = 0 ∧ ib.1 = 1) ∨ (ia.1 = 4 ∧ ib.1 = 3) := by
        rcases hibB with hb1 | hb2 | hb3
        · left
          refine ⟨?_, hb1⟩
          rcases hadj with h | h
          · by_cases hial : ia.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hial] at h; omega
            · have : ia.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [hb1, Nat.mod_eq_of_lt (by omega)] at h; omega
        · exfalso
          rcases hadj with h | h
          · by_cases hial : ia.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hial] at h; omega
            · have : ia.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [hb2, Nat.mod_eq_of_lt (by omega)] at h; omega
        · right
          refine ⟨?_, hb3⟩
          rcases hadj with h | h
          · by_cases hial : ia.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hial] at h; omega
            · have : ia.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [hb3, Nat.mod_eq_of_lt (by omega)] at h; omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h4, h3⟩
      · have hia_eq : ia = ⟨0, by omega⟩ := Fin.ext h0
        rw [hia_eq]
        simp [mycielskianCycleCol, h1]
      · have hia_eq : ia = ⟨4, by omega⟩ := Fin.ext h4
        rw [hia_eq]
        simp [mycielskianCycleCol, h3]
    · have hiaA : ¬ (ia.1 = 1 ∨ ia.1 = 2 ∨ ia.1 = 3) := by simpa [mycielskianCycleIsB] using ha
      have hjbB : jb.1 = 0 ∨ jb.1 = 2 ∨ jb.1 = 4 := by simpa [mycielskianCycleIsB] using hb
      change (SimpleGraph.cycleGraph m).Adj ia jb at hadj
      rw [cycleGraph_adj_nat (by omega)] at hadj
      have hia := ia.2; have hjb := jb.2
      have hcases : (jb.1 = 0 ∧ ia.1 = m - 1) ∨ (jb.1 = 4 ∧ ia.1 = 5) := by
        rcases hjbB with h0 | h2 | h4
        · left
          refine ⟨h0, ?_⟩
          rcases hadj with h | h
          · by_cases hial : ia.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hial] at h; omega
            · omega
          · rw [h0, Nat.mod_eq_of_lt (by omega)] at h; omega
        · exfalso
          rcases hadj with h | h
          · by_cases hial : ia.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hial] at h; omega
            · have : ia.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [h2, Nat.mod_eq_of_lt (by omega)] at h; omega
        · right
          refine ⟨h4, ?_⟩
          rcases hadj with h | h
          · by_cases hial : ia.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hial] at h; omega
            · have : ia.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [h4, Nat.mod_eq_of_lt (by omega)] at h; omega
      rcases hcases with ⟨hj0, him1⟩ | ⟨hj4, hi5⟩
      · have hia_eq : ia = ⟨m - 1, by omega⟩ := Fin.ext him1
        rw [hia_eq]
        have hne0 : m - 1 ≠ 0 := by omega
        have hne4 : m - 1 ≠ 4 := by omega
        simp [mycielskianCycleCol, hj0, hne0, hne4]
      · have hia_eq : ia = ⟨5, by omega⟩ := Fin.ext hi5
        rw [hia_eq]
        simp [mycielskianCycleCol, hj4]
    · have hjaA : ¬ (ja.1 = 0 ∨ ja.1 = 2 ∨ ja.1 = 4) := by simpa [mycielskianCycleIsB] using ha
      have hibB : ib.1 = 1 ∨ ib.1 = 2 ∨ ib.1 = 3 := by simpa [mycielskianCycleIsB] using hb
      change (SimpleGraph.cycleGraph m).Adj ja ib at hadj
      rw [cycleGraph_adj_nat (by omega)] at hadj
      have hja := ja.2; have hib := ib.2
      have hib2 : ib.1 = 2 := by
        rcases hibB with h1 | h2 | h3
        · exfalso
          rcases hadj with h | h
          · by_cases hjal : ja.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hjal] at h; omega
            · have : ja.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [h1, Nat.mod_eq_of_lt (by omega)] at h; omega
        · exact h2
        · exfalso
          rcases hadj with h | h
          · by_cases hjal : ja.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hjal] at h; omega
            · have : ja.1 = m - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h; omega
          · rw [h3, Nat.mod_eq_of_lt (by omega)] at h; omega
      simp [mycielskianCycleCol, hib2]
    · simp [mycielskianCycleCol]
    · simp [mycielskianCycleIsB] at ha

/-- Every cycle Mycielskian `μ(C_m)` for `m ≥ 6` is triangle-free (`CliqueFree 3`). -/
theorem mycielskian_cycleGraph_cliqueFree_three (m : ℕ) (hm : 6 ≤ m) :
    (mycielskian (SimpleGraph.cycleGraph m)).CliqueFree 3 := by
  let e := mycielskianCycleSplitEquiv m
  let φ : mycielskian (SimpleGraph.cycleGraph m) →g
      (mycielskian (SimpleGraph.cycleGraph m)).comap e.symm :=
    { toFun := e
      map_rel' := by
        intro u v h
        simpa using h }
  exact cliqueFree_three_of_hom φ (mycielskianCycleMonoCrossSplitCert m hm).cliqueFree_three

/-- **Exact Auxiliary-Factor Shannon Capacity of All Cycle Mycielskians `μ(C_m)` (`m ≥ 6`)**:
For every `m ≥ 6` (in particular every `4`-chromatic odd-cycle Mycielskian `μ(C_{2k+1})` for
`2k + 1 ≥ 7`), `Λ(μ(C_m)) = (2m + 1) / 2`. -/
theorem mycielskian_cycleGraph_auxiliaryFactor_eq (m : ℕ) (hm : 6 ≤ m) :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph m)) = (2 * (m : ℝ) + 1) / 2 := by
  have : Nonempty (Fin m ⊕ Fin m ⊕ Unit) := ⟨Sum.inr (Sum.inr ())⟩
  let e := mycielskianCycleSplitEquiv m
  let φ : mycielskian (SimpleGraph.cycleGraph m) →g
      (mycielskian (SimpleGraph.cycleGraph m)).comap e.symm :=
    { toFun := e
      map_rel' := by
        intro u v h
        simpa using h }
  have h := auxiliaryFactor_eq_half_of_hom_monoCrossSplit_fractionalPerfectMatching φ
    (mycielskianCycleMonoCrossSplitCert m hm)
    (mycielskianCycleWeights_isFractionalPerfectMatching m (by omega))
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, Nat.cast_add, Nat.cast_one]
  ring

/-- **Exact Auxiliary-Factor Multiplicativity on All Cycle Mycielskians `μ(C_m)` (`m ≥ 6`)**:
`Λ(μ(C_m)) = α_f(μ(C_m))`. -/
theorem mycielskian_cycleGraph_auxiliaryFactor_eq_fractionalIndependenceNumber
    (m : ℕ) (hm : 6 ≤ m) :
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph m)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph m)) := by
  have : Nonempty (Fin m ⊕ Fin m ⊕ Unit) := ⟨Sum.inr (Sum.inr ())⟩
  let e := mycielskianCycleSplitEquiv m
  let φ : mycielskian (SimpleGraph.cycleGraph m) →g
      (mycielskian (SimpleGraph.cycleGraph m)).comap e.symm :=
    { toFun := e
      map_rel' := by
        intro u v h
        simpa using h }
  exact auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_fractionalPerfectMatching
    φ (mycielskianCycleMonoCrossSplitCert m hm)
    (mycielskianCycleWeights_isFractionalPerfectMatching m (by omega))

end MycielskianCycles

/-! ## Section 3: All Triangle-Free `4`-Chromatic Schrijver Graphs `SG(2k + 2, k)` (`k ≥ 3`) -/

section SchrijverGraphs

/-- A cyclically stable `k`-subset of `ℤ/nℤ`: a `k`-element subset of `Fin n` containing no two
cyclically adjacent elements `(x + 1) % n = y`. -/
def IsCyclicStableSubset (n k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, (x.1 + 1) % n ≠ y.1

instance (n k : ℕ) (S : Finset (Fin n)) : Decidable (IsCyclicStableSubset n k S) :=
  inferInstanceAs (Decidable (S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, (x.1 + 1) % n ≠ y.1))

/-- Vertex type of the Schrijver graph `SG(n, k)` (Schrijver, *Nieuw Arch. Wiskd.* **26** (1978),
454–461). -/
abbrev SchrijverVert (n k : ℕ) := { S : Finset (Fin n) // IsCyclicStableSubset n k S }

/-- The Schrijver graph `SG(n, k)` on cyclically stable `k`-subsets of `Fin n`, adjacent iff
disjoint. -/
def schrijverGraph (n k : ℕ) : SimpleGraph (SchrijverVert n k) where
  Adj S T := S ≠ T ∧ Disjoint S.1 T.1
  symm := ⟨fun _ _ ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma schrijverGraph_adj_iff_disjoint {n k : ℕ} (hk : 1 ≤ k) (S T : SchrijverVert n k) :
    (schrijverGraph n k).Adj S T ↔ Disjoint S.1 T.1 := by
  constructor
  · exact fun h => h.2
  · intro hd
    refine ⟨?_, hd⟩
    rintro rfl
    have hempty : S.1 = ∅ := disjoint_self.mp hd
    have hcard := S.2.1
    rw [hempty, Finset.card_empty] at hcard
    omega

/-- Cyclic shift `+1 mod n` as a permutation of `Fin n` (`n ≥ 2`). -/
def finRotate1 {n : ℕ} (hn : 2 ≤ n) : Fin n ≃ Fin n where
  toFun x := ⟨(x.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun y := ⟨(y.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    have hx := x.2
    calc ((x.1 + 1) % n + (n - 1)) % n = (x.1 + 1 + (n - 1)) % n := Nat.mod_add_mod _ _ _
      _ = (x.1 + n) % n := by congr 1; omega
      _ = x.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv y := by
    apply Fin.ext
    dsimp only
    have hy := y.2
    calc ((y.1 + (n - 1)) % n + 1) % n = (y.1 + (n - 1) + 1) % n := Nat.mod_add_mod _ _ _
      _ = (y.1 + n) % n := by congr 1; omega
      _ = y.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Cyclic shift `S ↦ S + 1 (mod n)` as a permutation of `V(SG(n, k))`. -/
def schrijverShiftEquiv {n k : ℕ} (hn : 2 ≤ n) : SchrijverVert n k ≃ SchrijverVert n k where
  toFun S :=
    ⟨S.1.map (finRotate1 hn).toEmbedding, by
      refine ⟨by rw [Finset.card_map, S.2.1], ?_⟩
      intro x' hx' y' hy' heq
      rcases Finset.mem_map.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hy' with ⟨y, hy, rfl⟩
      have hrot : finRotate1 hn (finRotate1 hn x) = finRotate1 hn y := Fin.ext heq
      have hxy : finRotate1 hn x = y := (finRotate1 hn).injective hrot
      exact S.2.2 x hx y hy (congrArg Fin.val hxy)⟩
  invFun T :=
    ⟨T.1.map (finRotate1 hn).symm.toEmbedding, by
      refine ⟨by rw [Finset.card_map, T.2.1], ?_⟩
      intro x' hx' y' hy' heq
      rcases Finset.mem_map.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hy' with ⟨y, hy, rfl⟩
      have hrot : finRotate1 hn ((finRotate1 hn).symm x) = (finRotate1 hn).symm y := Fin.ext heq
      rw [(finRotate1 hn).apply_symm_apply] at hrot
      have hxy : finRotate1 hn x = y := by
        rw [hrot, (finRotate1 hn).apply_symm_apply]
      exact T.2.2 x hx y hy (congrArg Fin.val hxy)⟩
  left_inv S := by
    apply Subtype.ext; ext z; simp
  right_inv T := by
    apply Subtype.ext; ext z; simp

/-- Every cyclically stable `k`-subset `S` (`k ≥ 1`, `n ≥ 2`) is disjoint from `S + 1 (mod n)`. -/
lemma schrijverShiftEquiv_adj {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (S : SchrijverVert n k) :
    (schrijverGraph n k).Adj S (schrijverShiftEquiv hn S) := by
  rw [schrijverGraph_adj_iff_disjoint hk]
  dsimp only [schrijverShiftEquiv]
  rw [Finset.disjoint_left]
  intro y hyS hyMap
  rcases Finset.mem_map.mp hyMap with ⟨x, hxS, hxy⟩
  exact S.2.2 x hxS y hyS (congrArg Fin.val hxy)

/-- Every cyclically stable `k`-subset of `Fin (2k + 2)` (`k ≥ 1`) contains at least one of
`{0, 1, 2, 3}`, yielding Kneser's proper `4`-coloring of `SG(2k + 2, k)`. -/
theorem schrijverGraph_colorable_four (k : ℕ) (hk : 1 ≤ k) :
    (schrijverGraph (2 * k + 2) k).Colorable 4 := by
  have hinter : ∀ S : SchrijverVert (2 * k + 2) k,
      (⟨0, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 ∨
      (⟨1, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 ∨
      (⟨2, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 ∨
      (⟨3, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 := by
    intro S
    by_contra hnot
    have hall4 : ∀ z ∈ S.1, 4 ≤ z.1 := by
      intro z hz
      by_contra hlt4
      have : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3 := by omega
      rcases this with h0 | h1 | h2 | h3
      · have hze : z = ⟨0, by omega⟩ := Fin.ext h0
        exact hnot (Or.inl (by rwa [← hze]))
      · have hze : z = ⟨1, by omega⟩ := Fin.ext h1
        exact hnot (Or.inr (Or.inl (by rwa [← hze])))
      · have hze : z = ⟨2, by omega⟩ := Fin.ext h2
        exact hnot (Or.inr (Or.inr (Or.inl (by rwa [← hze]))))
      · have hze : z = ⟨3, by omega⟩ := Fin.ext h3
        exact hnot (Or.inr (Or.inr (Or.inr (by rwa [← hze]))))
    by_cases hk1 : k = 1
    · have hne : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2.1]; omega)
      rcases hne with ⟨z, hz⟩
      have h4 := hall4 z hz
      have hlt := z.2
      omega
    · have hk2 : 2 ≤ k := by omega
      let pairIdx : Fin (2 * k + 2) → Fin (k - 1) := fun z =>
        if h : 4 ≤ z.1 then ⟨(z.1 - 4) / 2, by have := z.2; omega⟩ else ⟨0, by omega⟩
      have hinj : Set.InjOn pairIdx (S.1 : Set (Fin (2 * k + 2))) := by
        intro z₁ hz₁ z₂ hz₂ heq
        have h41 := hall4 z₁ hz₁
        have h42 := hall4 z₂ hz₂
        have hval := congrArg Fin.val heq
        simp only [pairIdx, h41, h42, ↓reduceDIte] at hval
        by_contra hne
        have hne_val : z₁.1 ≠ z₂.1 := fun h => hne (Fin.ext h)
        have hlt1 := z₁.2; have hlt2 := z₂.2
        have hadj12 : z₁.1 + 1 = z₂.1 ∨ z₂.1 + 1 = z₁.1 := by omega
        rcases hadj12 with h12 | h21
        · exact S.2.2 z₁ hz₁ z₂ hz₂ (by rw [h12, Nat.mod_eq_of_lt hlt2])
        · exact S.2.2 z₂ hz₂ z₁ hz₁ (by rw [h21, Nat.mod_eq_of_lt hlt1])
      have hcard_le : S.1.card ≤ k - 1 := by
        calc S.1.card = (S.1.image pairIdx).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin (k - 1)) := Finset.card_le_univ _
          _ = k - 1 := Fintype.card_fin _
      have hcard_eq := S.2.1
      omega
  let col : SchrijverVert (2 * k + 2) k → Fin 4 := fun S =>
    if (⟨0, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 then 0
    else if (⟨1, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 then 1
    else if (⟨2, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 then 2
    else 3
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro S T hadj heq
  have hdisj := (schrijverGraph_adj_iff_disjoint hk S T).mp hadj
  have hS := hinter S
  have hT := hinter T
  dsimp only [col] at heq
  by_cases hS0 : (⟨0, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 <;>
    by_cases hT0 : (⟨0, by omega⟩ : Fin (2 * k + 2)) ∈ T.1
  · exact Finset.disjoint_left.mp hdisj hS0 hT0
  · simp only [hS0, hT0, ↓reduceIte] at heq
    split_ifs at heq <;> exact absurd (congrArg Fin.val heq) (by decide)
  · simp only [hS0, hT0, ↓reduceIte] at heq
    split_ifs at heq <;> exact absurd (congrArg Fin.val heq) (by decide)
  · simp only [hS0, hT0, ↓reduceIte] at heq
    by_cases hS1 : (⟨1, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 <;>
      by_cases hT1 : (⟨1, by omega⟩ : Fin (2 * k + 2)) ∈ T.1
    · exact Finset.disjoint_left.mp hdisj hS1 hT1
    · simp only [hS1, hT1, ↓reduceIte] at heq
      split_ifs at heq <;> exact absurd (congrArg Fin.val heq) (by decide)
    · simp only [hS1, hT1, ↓reduceIte] at heq
      split_ifs at heq <;> exact absurd (congrArg Fin.val heq) (by decide)
    · simp only [hS1, hT1, ↓reduceIte] at heq
      by_cases hS2 : (⟨2, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 <;>
        by_cases hT2 : (⟨2, by omega⟩ : Fin (2 * k + 2)) ∈ T.1
      · exact Finset.disjoint_left.mp hdisj hS2 hT2
      · simp only [hS2, hT2, ↓reduceIte] at heq
        exact absurd (congrArg Fin.val heq) (by decide)
      · simp only [hS2, hT2, ↓reduceIte] at heq
        exact absurd (congrArg Fin.val heq) (by decide)
      · have hS3 : (⟨3, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 := by tauto
        have hT3 : (⟨3, by omega⟩ : Fin (2 * k + 2)) ∈ T.1 := by tauto
        exact Finset.disjoint_left.mp hdisj hS3 hT3

/-- Even-count parameter `r = (x - y) mod (k + 1) ∈ {0, ..., k}` of a grid pair `(x, y)`. -/
def gridR (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : ℕ :=
  (p.1.1 + (k + 1) - p.2.1) % (k + 1)

lemma gridR_le (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : gridR k p ≤ k := by
  have h := Nat.mod_lt (p.1.1 + (k + 1) - p.2.1) (by omega : 0 < k + 1)
  unfold gridR; omega

lemma add_gridR_mod (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) :
    (p.2.1 + gridR k p) % (k + 1) = p.1.1 := by
  unfold gridR
  have hx := p.1.2; have hy := p.2.2
  calc (p.2.1 + (p.1.1 + (k + 1) - p.2.1) % (k + 1)) % (k + 1)
      = (p.2.1 + (p.1.1 + (k + 1) - p.2.1)) % (k + 1) := Nat.add_mod_mod _ _ _
    _ = (p.1.1 + (k + 1)) % (k + 1) := by congr 1; omega
    _ = p.1.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- `j`-th element (`j : Fin k`, offset `j + 1` past `y`) of the stable `k`-subset indexed by
`(y, r)`. -/
def gridElem (k : ℕ) (y : Fin (k + 1)) (r : ℕ) (j : Fin k) : Fin (2 * k + 2) :=
  let u := (y.1 + j.1 + 1) % (k + 1)
  if j.1 < r then
    ⟨2 * u, by have := Nat.mod_lt (y.1 + j.1 + 1) (by omega : 0 < k + 1); omega⟩
  else
    ⟨2 * u + 1, by have := Nat.mod_lt (y.1 + j.1 + 1) (by omega : 0 < k + 1); omega⟩

lemma gridElem_div_two (k : ℕ) (y : Fin (k + 1)) (r : ℕ) (j : Fin k) :
    (gridElem k y r j).1 / 2 = (y.1 + j.1 + 1) % (k + 1) := by
  unfold gridElem; dsimp only; by_cases h : j.1 < r <;> simp only [h, ↓reduceIte] <;> omega

lemma gridElem_mod_two (k : ℕ) (y : Fin (k + 1)) (r : ℕ) (j : Fin k) :
    (gridElem k y r j).1 % 2 = if j.1 < r then 0 else 1 := by
  unfold gridElem; dsimp only; by_cases h : j.1 < r <;> simp only [h, ↓reduceIte] <;> omega

lemma add_offset_mod_inj {k : ℕ} (y : Fin (k + 1)) {a b : ℕ} (ha : a < k) (hb : b < k)
    (heq : (y.1 + a + 1) % (k + 1) = (y.1 + b + 1) % (k + 1)) : a = b := by
  have hy := y.2
  by_cases h1 : y.1 + a + 1 < k + 1 <;> by_cases h2 : y.1 + b + 1 < k + 1
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · have hm2 : (y.1 + b + 1) % (k + 1) = y.1 + b + 1 - (k + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, hm2] at heq; omega
  · have hm1 : (y.1 + a + 1) % (k + 1) = y.1 + a + 1 - (k + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, Nat.mod_eq_of_lt h2] at heq; omega
  · have hm1 : (y.1 + a + 1) % (k + 1) = y.1 + a + 1 - (k + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hm2 : (y.1 + b + 1) % (k + 1) = y.1 + b + 1 - (k + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2] at heq; omega

lemma add_offset_mod_ne_y {k : ℕ} (y : Fin (k + 1)) {a : ℕ} (ha : a < k) :
    (y.1 + a + 1) % (k + 1) ≠ y.1 := by
  have hy := y.2
  by_cases h1 : y.1 + a + 1 < k + 1
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

lemma gridElem_injective (k : ℕ) (y : Fin (k + 1)) (r : ℕ) :
    Function.Injective (gridElem k y r) := by
  intro j₁ j₂ heq
  have hdiv : (gridElem k y r j₁).1 / 2 = (gridElem k y r j₂).1 / 2 := by rw [heq]
  rw [gridElem_div_two, gridElem_div_two] at hdiv
  exact Fin.ext (add_offset_mod_inj y j₁.2 j₂.2 hdiv)

private lemma odd_succ_mod_two_mul_add_two (k a : ℕ) :
    (2 * (a % (k + 1)) + 2) % (2 * k + 2) = 2 * ((a + 1) % (k + 1)) := by
  have hlt_u := Nat.mod_lt a (by omega : 0 < k + 1)
  by_cases hlast_u : a % (k + 1) = k
  · have hmod_zero : (a + 1) % (k + 1) = 0 := by
      calc (a + 1) % (k + 1) = (a % (k + 1) + 1) % (k + 1) := (Nat.mod_add_mod a (k + 1) 1).symm
        _ = (k + 1) % (k + 1) := by rw [hlast_u]
        _ = 0 := Nat.mod_self _
    rw [hlast_u, hmod_zero]
    simp
  · have hnext_u : (a + 1) % (k + 1) = a % (k + 1) + 1 := by
      calc (a + 1) % (k + 1) = (a % (k + 1) + 1) % (k + 1) := (Nat.mod_add_mod a (k + 1) 1).symm
        _ = a % (k + 1) + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hnext_u, Nat.mod_eq_of_lt (by omega)]
    ring

/-- The stable `k`-subset of `Fin (2k + 2)` associated to `(x, y) ∈ Fin (k + 1) × Fin (k + 1)`. -/
def gridSet (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : Finset (Fin (2 * k + 2)) :=
  Finset.univ.image (gridElem k p.2 (gridR k p))

lemma gridSet_isCyclicStable (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) :
    IsCyclicStableSubset (2 * k + 2) k (gridSet k p) := by
  refine ⟨?_, ?_⟩
  · unfold gridSet
    rw [Finset.card_image_of_injective _ (gridElem_injective k p.2 (gridR k p)),
      Finset.card_univ, Fintype.card_fin]
  · intro z₁ hz₁ z₂ hz₂ heq
    unfold gridSet at hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨j₂, _, rfl⟩
    set r := gridR k p
    set y := p.2
    have hm2 := gridElem_mod_two k y r j₂
    by_cases h1 : j₁.1 < r
    · have hz1_eq : (gridElem k y r j₁).1 = 2 * ((y.1 + j₁.1 + 1) % (k + 1)) := by
        unfold gridElem; simp [h1]
      have hmod1 : ((gridElem k y r j₁).1 + 1) % (2 * k + 2) =
          2 * ((y.1 + j₁.1 + 1) % (k + 1)) + 1 := by
        rw [hz1_eq]
        have := Nat.mod_lt (y.1 + j₁.1 + 1) (by omega : 0 < k + 1)
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at heq
      by_cases h2 : j₂.1 < r
      · simp [h2] at hm2; omega
      · have hz2_eq : (gridElem k y r j₂).1 = 2 * ((y.1 + j₂.1 + 1) % (k + 1)) + 1 := by
          unfold gridElem; simp [h2]
        rw [hz2_eq] at heq
        have hu_eq : (y.1 + j₁.1 + 1) % (k + 1) = (y.1 + j₂.1 + 1) % (k + 1) := by omega
        have hj_eq := add_offset_mod_inj y j₁.2 j₂.2 hu_eq
        omega
    · have hz1_eq : (gridElem k y r j₁).1 = 2 * ((y.1 + j₁.1 + 1) % (k + 1)) + 1 := by
        unfold gridElem; simp [h1]
      have heq' : 2 * ((y.1 + j₁.1 + 2) % (k + 1)) = (gridElem k y r j₂).1 := by
        calc 2 * ((y.1 + j₁.1 + 2) % (k + 1))
            = (2 * ((y.1 + j₁.1 + 1) % (k + 1)) + 2) % (2 * k + 2) :=
                (odd_succ_mod_two_mul_add_two k (y.1 + j₁.1 + 1)).symm
          _ = ((gridElem k y r j₁).1 + 1) % (2 * k + 2) := by rw [hz1_eq]
          _ = (gridElem k y r j₂).1 := heq
      by_cases h2 : j₂.1 < r
      · have hz2_eq : (gridElem k y r j₂).1 = 2 * ((y.1 + j₂.1 + 1) % (k + 1)) := by
          unfold gridElem; simp [h2]
        rw [hz2_eq] at heq'
        have hu_eq : (y.1 + j₁.1 + 2) % (k + 1) = (y.1 + j₂.1 + 1) % (k + 1) := by omega
        by_cases hj1_last : j₁.1 + 1 = k
        · have hy_mod : (y.1 + j₁.1 + 2) % (k + 1) = y.1 := by
            have : y.1 + j₁.1 + 2 = y.1 + (k + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
          rw [hy_mod] at hu_eq
          exact add_offset_mod_ne_y y j₂.2 hu_eq.symm
        · have hj1_next_lt : j₁.1 + 1 < k := by have := j₁.2; omega
          have heq_idx := add_offset_mod_inj y hj1_next_lt j₂.2
            (by simpa [Nat.add_assoc] using hu_eq)
          omega
      · simp [h2] at hm2; omega

/-- Map from the `(k + 1) × (k + 1)` grid into `SchrijverVert (2k + 2) k`. -/
def gridToVert (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : SchrijverVert (2 * k + 2) k :=
  ⟨gridSet k p, gridSet_isCyclicStable k p⟩

private lemma card_filter_fin_lt {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter (fun j : Fin k => j.1 < r)).card = r := by
  let emb : Fin r ↪ Fin k :=
    ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩,
     fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hset : Finset.univ.filter (fun j : Fin k => j.1 < r) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.2⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma gridSet_even_card (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) :
    ((gridSet k p).filter (fun z => z.1 % 2 = 0)).card = gridR k p := by
  unfold gridSet
  have hfilt : (Finset.univ.image (gridElem k p.2 (gridR k p))).filter (fun z => z.1 % 2 = 0) =
      (Finset.univ.filter (fun j : Fin k => j.1 < gridR k p)).image
        (gridElem k p.2 (gridR k p)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, heven⟩
      rw [gridElem_mod_two] at heven
      have hj : j.1 < gridR k p := by
        by_cases h : j.1 < gridR k p
        · exact h
        · simp [h] at heven
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, rfl⟩, ?_⟩
      rw [gridElem_mod_two]
      simp [hj]
  rw [hfilt, Finset.card_image_of_injective _ (gridElem_injective k p.2 (gridR k p)),
    card_filter_fin_lt (gridR_le k p)]

lemma exists_mem_gridSet_div_two {k : ℕ} (p : Fin (k + 1) × Fin (k + 1)) {u : Fin (k + 1)}
    (hu : u ≠ p.2) : ∃ z ∈ gridSet k p, z.1 / 2 = u.1 := by
  let d := (u.1 + (k + 1) - p.2.1) % (k + 1)
  have hd_lt : d < k + 1 := Nat.mod_lt _ (by omega)
  have hd_mod : (p.2.1 + d) % (k + 1) = u.1 := by
    dsimp only [d]
    have hu_lt := u.2; have hy_lt := p.2.2
    calc (p.2.1 + (u.1 + (k + 1) - p.2.1) % (k + 1)) % (k + 1)
        = (p.2.1 + (u.1 + (k + 1) - p.2.1)) % (k + 1) := Nat.add_mod_mod _ _ _
      _ = (u.1 + (k + 1)) % (k + 1) := by congr 1; omega
      _ = u.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, add_zero, Nat.mod_eq_of_lt p.2.2] at hd_mod
    exact hu (Fin.ext hd_mod.symm)
  let j : Fin k := ⟨d - 1, by omega⟩
  refine ⟨gridElem k p.2 (gridR k p) j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  rw [gridElem_div_two]
  have : p.2.1 + j.1 + 1 = p.2.1 + d := by dsimp only [j]; omega
  rw [this, hd_mod]

lemma gridToVert_injective (k : ℕ) : Function.Injective (gridToVert k) := by
  intro p₁ p₂ heq
  have hset : gridSet k p₁ = gridSet k p₂ := congrArg Subtype.val heq
  have hy_eq : p₁.2 = p₂.2 := by
    by_contra hne
    obtain ⟨z, hz1, hz_div⟩ := exists_mem_gridSet_div_two p₁ (Ne.symm hne)
    rw [hset] at hz1
    rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
    rw [gridElem_div_two] at hz_div
    exact add_offset_mod_ne_y p₂.2 j.2 hz_div
  have hr_eq : gridR k p₁ = gridR k p₂ := by
    rw [← gridSet_even_card k p₁, ← gridSet_even_card k p₂, hset]
  have hx_eq : p₁.1 = p₂.1 := by
    apply Fin.ext
    rw [← add_gridR_mod k p₁, ← add_gridR_mod k p₂, hy_eq, hr_eq]
  exact Prod.ext hx_eq hy_eq

lemma gridToVert_surjective (k : ℕ) : Function.Surjective (gridToVert k) := by
  intro S
  classical
  let half : Fin (2 * k + 2) → Fin (k + 1) := fun z => ⟨z.1 / 2, by omega⟩
  have hhalf_inj : Set.InjOn half (S.1 : Set (Fin (2 * k + 2))) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hdiv : z₁.1 / 2 = z₂.1 / 2 := congrArg Fin.val heq
    by_contra hne
    have hne_val : z₁.1 ≠ z₂.1 := fun h => hne (Fin.ext h)
    have hlt1 := z₁.2; have hlt2 := z₂.2
    have hadj : z₁.1 + 1 = z₂.1 ∨ z₂.1 + 1 = z₁.1 := by omega
    rcases hadj with h12 | h21
    · exact S.2.2 z₁ hz₁ z₂ hz₂ (by rw [h12, Nat.mod_eq_of_lt hlt2])
    · exact S.2.2 z₂ hz₂ z₁ hz₁ (by rw [h21, Nat.mod_eq_of_lt hlt1])
  have himg_card : (S.1.image half).card = k := by
    rw [Finset.card_image_of_injOn hhalf_inj, S.2.1]
  have hsdiff_pos : 0 < (Finset.univ \ S.1.image half).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card]
    omega
  obtain ⟨y, hy_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
  have hy_not_mem : y ∉ S.1.image half := (Finset.mem_sdiff.mp hy_sdiff).2
  have himg_eq : S.1.image half = Finset.univ.erase y := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hy_not_mem (h ▸ hu), Finset.mem_univ u⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin,
        himg_card]
      omega
  have hpair_mem : ∀ u : Fin (k + 1), u ≠ y →
      (⟨2 * u.1, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 ∨
      (⟨2 * u.1 + 1, by omega⟩ : Fin (2 * k + 2)) ∈ S.1 := by
    intro u hu
    have hmem : u ∈ S.1.image half := by
      rw [himg_eq]; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
    rcases Finset.mem_image.mp hmem with ⟨z, hzS, hzu⟩
    have hdiv : z.1 / 2 = u.1 := congrArg Fin.val hzu
    have hcases : z.1 = 2 * u.1 ∨ z.1 = 2 * u.1 + 1 := by omega
    rcases hcases with h0 | h1
    · have hze : z = ⟨2 * u.1, by omega⟩ := Fin.ext h0
      exact Or.inl (by rwa [← hze])
    · have hze : z = ⟨2 * u.1 + 1, by omega⟩ := Fin.ext h1
      exact Or.inr (by rwa [← hze])
  have hy_even_not : (⟨2 * y.1, by omega⟩ : Fin (2 * k + 2)) ∉ S.1 := by
    intro h
    apply hy_not_mem
    refine Finset.mem_image.mpr ⟨⟨2 * y.1, by omega⟩, h, ?_⟩
    apply Fin.ext; dsimp only [half]; omega
  let Seven := S.1.filter (fun z => z.1 % 2 = 0)
  let r : ℕ := Seven.card
  have hr_le : r ≤ k := by
    calc r ≤ S.1.card := Finset.card_filter_le _ _
      _ = k := S.2.1
  let x : Fin (k + 1) := ⟨(y.1 + r) % (k + 1), Nat.mod_lt _ (by omega)⟩
  have hgridR_eq : gridR k (x, y) = r := by
    unfold gridR
    dsimp only [x]
    have hy_lt := y.2
    by_cases hlt : y.1 + r < k + 1
    · rw [Nat.mod_eq_of_lt hlt]
      have : y.1 + r + (k + 1) - y.1 = r + (k + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (y.1 + r) % (k + 1) = y.1 + r - (k + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : y.1 + r - (k + 1) + (k + 1) - y.1 = r := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  let evOf : Fin k → Fin (2 * k + 2) := fun j =>
    ⟨2 * ((y.1 + j.1 + 1) % (k + 1)),
      by have := Nat.mod_lt (y.1 + j.1 + 1) (by omega : 0 < k + 1); omega⟩
  have hevOf_inj : Function.Injective evOf := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [evOf] at hval
    have hu_eq : (y.1 + j₁.1 + 1) % (k + 1) = (y.1 + j₂.1 + 1) % (k + 1) := by omega
    exact Fin.ext (add_offset_mod_inj y j₁.2 j₂.2 hu_eq)
  let E_idx : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => evOf j ∈ S.1)
  have hE_img : E_idx.image evOf = Seven := by
    ext z
    simp only [Finset.mem_image, E_idx, Finset.mem_filter, Finset.mem_univ, true_and, Seven]
    constructor
    · rintro ⟨j, hjS, rfl⟩
      exact ⟨hjS, by dsimp only [evOf]; omega⟩
    · rintro ⟨hzS, hzeven⟩
      let u : Fin (k + 1) := ⟨z.1 / 2, by omega⟩
      have hzu_val : 2 * (z.1 / 2) = z.1 := by omega
      have huy : u ≠ y := by
        intro heq
        have hzy : z = ⟨2 * y.1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          have hu_val : u.1 = y.1 := congrArg Fin.val heq
          dsimp only [u] at hu_val
          omega
        rw [hzy] at hzS
        exact hy_even_not hzS
      let d := (u.1 + (k + 1) - y.1) % (k + 1)
      have hd_lt : d < k + 1 := Nat.mod_lt _ (by omega)
      have hd_mod : (y.1 + d) % (k + 1) = u.1 := by
        dsimp only [d]
        have hu_lt := u.2; have hy_lt := y.2
        calc (y.1 + (u.1 + (k + 1) - y.1) % (k + 1)) % (k + 1)
            = (y.1 + (u.1 + (k + 1) - y.1)) % (k + 1) := Nat.add_mod_mod _ _ _
          _ = (u.1 + (k + 1)) % (k + 1) := by congr 1; omega
          _ = u.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0, add_zero, Nat.mod_eq_of_lt y.2] at hd_mod
        exact huy (Fin.ext hd_mod.symm)
      let j : Fin k := ⟨d - 1, by omega⟩
      have hev_j : evOf j = z := by
        apply Fin.ext
        dsimp only [evOf, j, u] at hd_mod ⊢
        have : y.1 + (d - 1) + 1 = y.1 + d := by omega
        rw [this, hd_mod]
        exact hzu_val
      exact ⟨j, by rwa [hev_j], hev_j⟩
  have hE_card : E_idx.card = r := by
    dsimp only [r]
    rw [← hE_img, Finset.card_image_of_injective _ hevOf_inj]
  have hstep_not : ∀ (t : ℕ) (ht : t + 1 < k),
      (⟨t, by omega⟩ : Fin k) ∉ E_idx → (⟨t + 1, ht⟩ : Fin k) ∉ E_idx := by
    intro t ht hnot_t hmem_t1
    have hnot_ev : evOf ⟨t, by omega⟩ ∉ S.1 := by simpa [E_idx] using hnot_t
    have hev_t1 : evOf ⟨t + 1, ht⟩ ∈ S.1 := by simpa [E_idx] using hmem_t1
    let ut : Fin (k + 1) := ⟨(y.1 + t + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
    have hut_ne : ut ≠ y := fun h =>
      add_offset_mod_ne_y y (by omega : t < k) (congrArg Fin.val h)
    have hodd_t : (⟨2 * ut.1 + 1, by have := ut.2; omega⟩ : Fin (2 * k + 2)) ∈ S.1 := by
      rcases hpair_mem ut hut_ne with hev | hodd
      · exact absurd hev hnot_ev
      · exact hodd
    have hmod_step : ((2 * ut.1 + 1) + 1) % (2 * k + 2) = (evOf ⟨t + 1, ht⟩).1 := by
      dsimp only [ut, evOf]
      have h1 := odd_succ_mod_two_mul_add_two k (y.1 + t + 1)
      simpa [Nat.add_assoc] using h1
    exact S.2.2 ⟨2 * ut.1 + 1, by have := ut.2; omega⟩ hodd_t (evOf ⟨t + 1, ht⟩) hev_t1 hmod_step
  have hdown : ∀ (b a : ℕ) (hb : b < k) (hab : a ≤ b),
      (⟨b, hb⟩ : Fin k) ∈ E_idx → (⟨a, Nat.lt_of_le_of_lt hab hb⟩ : Fin k) ∈ E_idx := by
    intro b
    induction b with
    | zero =>
        intro a hb hab hmem
        have ha0 : a = 0 := by omega
        subst ha0; exact hmem
    | succ b ih =>
        intro a hb hab hmem
        by_cases heq : a = b + 1
        · subst heq; exact hmem
        · have hab' : a ≤ b := by omega
          have hmem_b : (⟨b, by omega⟩ : Fin k) ∈ E_idx := by
            by_contra hnot_b
            exact hstep_not b hb hnot_b hmem
          exact ih a (by omega) hab' hmem_b
  have hE_eq : E_idx = Finset.univ.filter (fun j : Fin k => j.1 < r) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hsub : Finset.univ.filter (fun i : Fin k => i.1 < j.1 + 1) ⊆ E_idx := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hdown j.1 i.1 j.2 (by omega) hj
      have hcard_le := Finset.card_le_card hsub
      rw [card_filter_fin_lt (by have := j.2; omega), hE_card] at hcard_le
      omega
    · rw [card_filter_fin_lt hr_le, hE_card]
  refine ⟨(x, y), ?_⟩
  apply Subtype.ext
  dsimp only [gridToVert]
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    unfold gridSet at hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [hgridR_eq]
    by_cases hj : j.1 < r
    · have hjE : j ∈ E_idx := by rw [hE_eq]; simp [hj]
      have hev_mem : evOf j ∈ S.1 := (Finset.mem_filter.mp hjE).2
      convert hev_mem using 1
      unfold gridElem; simp [hj, evOf]
    · have hjnotE : j ∉ E_idx := by rw [hE_eq]; simp [hj]
      have hev_not : evOf j ∉ S.1 := by simpa [E_idx] using hjnotE
      let uj : Fin (k + 1) := ⟨(y.1 + j.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have huj_ne : uj ≠ y := fun h => add_offset_mod_ne_y y j.2 (congrArg Fin.val h)
      rcases hpair_mem uj huj_ne with hev | hodd
      · exact absurd hev hev_not
      · convert hodd using 1
        unfold gridElem; simp [hj, uj]
  · rw [S.2.1, (gridSet_isCyclicStable k (x, y)).1]

/-- Explicit bijection `(Fin (k + 1) × Fin (k + 1)) ≃ V(SG(2k + 2, k))`. -/
noncomputable def schrijverGridEquiv (k : ℕ) :
    Fin (k + 1) × Fin (k + 1) ≃ SchrijverVert (2 * k + 2) k :=
  Equiv.ofBijective (gridToVert k) ⟨gridToVert_injective k, gridToVert_surjective k⟩

/-- **Exact Vertex Count of `4`-Chromatic Schrijver Graphs**:
`|V(SG(2k + 2, k))| = (k + 1)^2`. -/
theorem card_schrijverVert_two_mul_add_two (k : ℕ) :
    Fintype.card (SchrijverVert (2 * k + 2) k) = (k + 1) ^ 2 := by
  rw [← Fintype.card_congr (schrijverGridEquiv k), Fintype.card_prod, Fintype.card_fin, sq]

/-- `SG(8, 3)` (`16` vertices) is not `3`-colorable (`χ(SG(8, 3)) = 4`). -/
theorem schrijverGraph_8_3_not_colorable_three :
    ¬ (schrijverGraph 8 3).Colorable 3 := by
  let v16 : Fin 16 → SchrijverVert 8 3 := fun i =>
    gridToVert 3 (⟨i.1 / 4, by omega⟩, ⟨i.1 % 4, by omega⟩)
  let adj16 : Fin 16 → Fin 16 → Bool := fun i j =>
    decide (i ≠ j ∧ Disjoint (v16 i).1 (v16 j).1)
  let G16 : SimpleGraph (Fin 16) := (schrijverGraph 8 3).comap v16
  have hadj_iff : ∀ u v : Fin 16, adj16 u v = true → G16.Adj u v := by
    intro u v h
    rcases of_decide_eq_true h with ⟨_, hdisj⟩
    exact (schrijverGraph_adj_iff_disjoint (by omega) (v16 u) (v16 v)).mpr hdisj
  have hnot16 : ¬ G16.Colorable 3 := by
    apply not_colorable_three_of_can3ColorSeq_false adj16 hadj_iff
      2 8 (hadj_iff 2 8 (by decide)) (by decide)
      [3, 9, 4, 13, 7, 14, 0, 1, 5, 6, 10, 11, 12, 15]
    decide
  rintro ⟨col⟩
  exact hnot16 ⟨SimpleGraph.Coloring.mk (fun i => col (v16 i)) (fun h => col.valid h)⟩

/-- Mixed-parity block predicate `B_k` on `Fin (k + 1) × Fin (k + 1)`:
`y ≠ x` and `y ≠ (x + 1) mod (k + 1)`. -/
def schrijverIsB (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : Bool :=
  decide (p.2 ≠ p.1 ∧ p.2.1 ≠ (p.1.1 + 1) % (k + 1))

def schrijverGridSplitEquiv (k : ℕ) :
    (Fin (k + 1) × Fin (k + 1)) ≃
      { p : Fin (k + 1) × Fin (k + 1) // schrijverIsB k p = false } ⊕
      { p : Fin (k + 1) × Fin (k + 1) // schrijverIsB k p = true } where
  toFun p :=
    if h : schrijverIsB k p = true then Sum.inr ⟨p, h⟩
    else Sum.inl ⟨p, Bool.eq_false_iff.mpr h⟩
  invFun s := match s with
    | Sum.inl p => p.1
    | Sum.inr p => p.1
  left_inv p := by
    by_cases h : schrijverIsB k p = true <;> simp [h]
  right_inv s := by
    rcases s with ⟨p, hp⟩ | ⟨p, hp⟩
    · have hnot : ¬ (schrijverIsB k p = true) := by simp [hp]
      simp [hnot]
    · simp [hp]

private lemma mod_pred_eq_ite {k : ℕ} (a : Fin (k + 1)) :
    (a.1 + k) % (k + 1) = if a.1 = 0 then k else a.1 - 1 := by
  have ha := a.2
  by_cases h0 : a.1 = 0
  · simp [h0, Nat.mod_eq_of_lt (by omega : k < k + 1)]
  · simp only [h0, ↓reduceIte]
    have : a.1 + k = (a.1 - 1) + (k + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_succ_eq_ite {k : ℕ} (a : Fin (k + 1)) :
    (a.1 + 1) % (k + 1) = if a.1 = k then 0 else a.1 + 1 := by
  have ha := a.2
  by_cases hk : a.1 = k
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

/-- Grid model graph of `SG(2k + 2, k)` on `A_k ⊕ B_k`. -/
def schrijverModelGraph (k : ℕ) :
    SimpleGraph
      ({ p : Fin (k + 1) × Fin (k + 1) // schrijverIsB k p = false } ⊕
       { p : Fin (k + 1) × Fin (k + 1) // schrijverIsB k p = true }) where
  Adj u v := match u, v with
    | Sum.inl a₁, Sum.inl a₂ =>
        (a₁.1.2 = a₁.1.1 ∧ a₂.1.2 ≠ a₂.1.1) ∨ (a₁.1.2 ≠ a₁.1.1 ∧ a₂.1.2 = a₂.1.1)
    | Sum.inr b₁, Sum.inr b₂ =>
        b₁ ≠ b₂ ∧
        (b₂.1.1.1 = (b₁.1.2.1 + k) % (k + 1) ∨ b₂.1.1 = b₁.1.2) ∧
        (b₂.1.2 = b₁.1.1 ∨ b₂.1.2.1 = (b₁.1.1.1 + 1) % (k + 1))
    | Sum.inl a, Sum.inr b =>
        (a.1.2 = a.1.1 ∧ b.1.1.1 = (a.1.1.1 + k) % (k + 1) ∧ b.1.2.1 = (a.1.1.1 + 1) % (k + 1)) ∨
        (a.1.2 ≠ a.1.1 ∧ b.1.1 = a.1.2 ∧ b.1.2 = a.1.1)
    | Sum.inr b, Sum.inl a =>
        (a.1.2 = a.1.1 ∧ b.1.1.1 = (a.1.1.1 + k) % (k + 1) ∧ b.1.2.1 = (a.1.1.1 + 1) % (k + 1)) ∨
        (a.1.2 ≠ a.1.1 ∧ b.1.1 = a.1.2 ∧ b.1.2 = a.1.1)
  symm := ⟨by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · exact h
    · exact h
    · rcases h with ⟨hne, hx, hy⟩
      refine ⟨hne.symm, ?_, ?_⟩
      · rcases hy with hy0 | hy1
        · exact Or.inr hy0.symm
        · left
          rw [mod_succ_eq_ite] at hy1
          rw [mod_pred_eq_ite]
          have h1 := b₁.1.1.2; have h2 := b₂.1.2.2
          split_ifs at hy1 ⊢ <;> omega
      · rcases hx with hx1 | hx0
        · right
          rw [mod_pred_eq_ite] at hx1
          rw [mod_succ_eq_ite]
          have h1 := b₁.1.2.2; have h2 := b₂.1.1.2
          split_ifs at hx1 ⊢ <;> omega
        · exact Or.inl hx0.symm⟩
  loopless := ⟨by
    rintro (a | b) h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    · exact h.1 rfl⟩

/-- `3`-coloring `{0, 1, 2}` of the mixed-parity block `B_k`. -/
def schrijverColB (k : ℕ) (x y : Fin (k + 1)) : ℚ :=
  if x.1 < y.1 then 0 else if x.1 = k then 1 else 2

/-- `8`-layer `Fin 8` ordering (`bound = 7`) of the mixed-parity block `B_k` for all `k ≥ 3`. -/
def schrijverLayerB (k : ℕ) (x y : Fin (k + 1)) : Fin 8 :=
  if x.1 < y.1 then
    if y.1 = k then
      if x.1 = 0 then ⟨2, by omega⟩ else ⟨4, by omega⟩
    else ⟨7, by omega⟩
  else if x.1 = k then
    if y.1 = 1 then ⟨3, by omega⟩ else ⟨0, by omega⟩
  else if y.1 = 0 then
    if x.1 = k - 1 then ⟨1, by omega⟩ else ⟨6, by omega⟩
  else ⟨5, by omega⟩

private def colorOfSchrijverLayer (ℓ : Fin 8) : ℚ :=
  if ℓ.1 = 2 ∨ ℓ.1 = 4 ∨ ℓ.1 = 7 then 0
  else if ℓ.1 = 0 ∨ ℓ.1 = 3 then 1
  else 2

private lemma colorOfSchrijverLayer_eq (k : ℕ) (x y : Fin (k + 1)) :
    colorOfSchrijverLayer (schrijverLayerB k x y) = schrijverColB k x y := by
  unfold schrijverLayerB schrijverColB colorOfSchrijverLayer
  split_ifs <;> simp_all

private lemma schrijverIsB_nat {k : ℕ} {p : Fin (k + 1) × Fin (k + 1)}
    (hp : schrijverIsB k p = true) :
    p.2.1 ≠ p.1.1 ∧ p.2.1 ≠ (if p.1.1 = k then 0 else p.1.1 + 1) := by
  have h : p.2 ≠ p.1 ∧ p.2.1 ≠ (p.1.1 + 1) % (k + 1) := of_decide_eq_true hp
  rw [mod_succ_eq_ite] at h
  exact ⟨fun heq => h.1 (Fin.ext heq), h.2⟩

private lemma schrijverColB_proper {k : ℕ} (hk : 3 ≤ k)
    (b₁ b₂ : { p : Fin (k + 1) × Fin (k + 1) // schrijverIsB k p = true })
    (hadj : (schrijverModelGraph k).Adj (Sum.inr b₁) (Sum.inr b₂)) :
    schrijverColB k b₁.1.1 b₁.1.2 ≠ schrijverColB k b₂.1.1 b₂.1.2 := by
  rcases hadj with ⟨_, hx, hy⟩
  rw [mod_pred_eq_ite] at hx
  rw [mod_succ_eq_ite] at hy
  obtain ⟨hne1, hnsucc1⟩ := schrijverIsB_nat b₁.2
  obtain ⟨hne2, hnsucc2⟩ := schrijverIsB_nat b₂.2
  have hx1_lt := b₁.1.1.2; have hy1_lt := b₁.1.2.2
  have hx2_lt := b₂.1.1.2; have hy2_lt := b₂.1.2.2
  have hx' : b₂.1.1.1 = (if b₁.1.2.1 = 0 then k else b₁.1.2.1 - 1) ∨ b₂.1.1.1 = b₁.1.2.1 :=
    hx.imp id (congrArg Fin.val)
  have hy' : b₂.1.2.1 = b₁.1.1.1 ∨ b₂.1.2.1 = (if b₁.1.1.1 = k then 0 else b₁.1.1.1 + 1) :=
    hy.imp (congrArg Fin.val) id
  intro heq
  unfold schrijverColB at heq
  split_ifs at heq hnsucc1 hnsucc2 hx' hy' <;> norm_num at heq <;> omega

/-- Expected unique earlier-neighbor color for each layer of `B_k`. -/
private def expectedEarlierColB (k : ℕ) (x₀ y₀ : Fin (k + 1)) : ℚ :=
  if x₀.1 < y₀.1 then
    if y₀.1 = k then
      if x₀.1 = 0 then 2 else 1
    else 2
  else if x₀.1 = k then 0
  else if y₀.1 = 0 then 1
  else 0

private lemma schrijverLayerB_earlier_col {k : ℕ} (hk : 3 ≤ k)
    (b₀ u : { p : Fin (k + 1) × Fin (k + 1) // schrijverIsB k p = true })
    (hadj : (schrijverModelGraph k).Adj (Sum.inr b₀) (Sum.inr u))
    (hlt : (schrijverLayerB k u.1.1 u.1.2).1 < (schrijverLayerB k b₀.1.1 b₀.1.2).1) :
    schrijverColB k u.1.1 u.1.2 = expectedEarlierColB k b₀.1.1 b₀.1.2 := by
  rcases hadj with ⟨_, hx, hy⟩
  rw [mod_pred_eq_ite] at hx
  rw [mod_succ_eq_ite] at hy
  obtain ⟨hne0, hnsucc0⟩ := schrijverIsB_nat b₀.2
  obtain ⟨hneu, hnsuccu⟩ := schrijverIsB_nat u.2
  have hx0_lt := b₀.1.1.2; have hy0_lt := b₀.1.2.2
  have hxu_lt := u.1.1.2; have hyu_lt := u.1.2.2
  have hx' : u.1.1.1 = (if b₀.1.2.1 = 0 then k else b₀.1.2.1 - 1) ∨ u.1.1.1 = b₀.1.2.1 :=
    hx.imp id (congrArg Fin.val)
  have hy' : u.1.2.1 = b₀.1.1.1 ∨ u.1.2.1 = (if b₀.1.1.1 = k then 0 else b₀.1.1.1 + 1) :=
    hy.imp (congrArg Fin.val) id
  -- Eliminate `if` inside `hnsuccu` up front so `omega` sees pure linear constraints on `u`.
  unfold expectedEarlierColB
  rw [show (schrijverLayerB k b₀.1.1 b₀.1.2).1 =
      (if b₀.1.1.1 < b₀.1.2.1 then
        if b₀.1.2.1 = k then if b₀.1.1.1 = 0 then (⟨2, by omega⟩ : Fin 8) else ⟨4, by omega⟩
        else ⟨7, by omega⟩
      else if b₀.1.1.1 = k then if b₀.1.2.1 = 1 then ⟨3, by omega⟩ else ⟨0, by omega⟩
      else if b₀.1.2.1 = 0 then if b₀.1.1.1 = k - 1 then ⟨1, by omega⟩ else ⟨6, by omega⟩
      else ⟨5, by omega⟩).1 from rfl] at hlt
  by_cases huxk : u.1.1.1 = k <;> simp only [huxk, ↓reduceIte] at hnsuccu <;>
  (by_cases hc1 : b₀.1.1.1 < b₀.1.2.1 <;> simp only [hc1, ↓reduceIte] at hlt ⊢
   · have hnk0 : b₀.1.1.1 ≠ k := by omega
     have hny0 : b₀.1.2.1 ≠ 0 := by omega
     simp only [hnk0, hny0, ↓reduceIte] at hnsucc0 hx' hy'
     by_cases hc2 : b₀.1.2.1 = k <;> simp only [hc2, ↓reduceIte] at hlt ⊢
     · by_cases hc3 : b₀.1.1.1 = 0 <;> simp only [hc3, ↓reduceIte] at hlt ⊢
       · -- Layer 2: `(0, k)` -> `expected = 2`
         unfold schrijverLayerB at hlt; unfold schrijverColB
         split_ifs at hlt ⊢ <;> first | rfl | (dsimp only at hlt; omega)
       · -- Layer 4: `(t, k)` (`1 ≤ t ≤ k - 2`) -> `expected = 1`
         unfold schrijverLayerB at hlt; unfold schrijverColB
         split_ifs at hlt ⊢ <;> first | rfl | (dsimp only at hlt; omega)
     · -- Layer 7: `x₀ < y₀ < k` -> `expected = 2`
       unfold schrijverColB
       split_ifs <;> first | rfl | omega
   · by_cases hc2 : b₀.1.1.1 = k <;> simp only [hc2, ↓reduceIte] at hnsucc0 hy' hlt ⊢
     · have hny0 : b₀.1.2.1 ≠ 0 := hnsucc0
       simp only [hny0, ↓reduceIte] at hx'
       by_cases hc3 : b₀.1.2.1 = 1 <;> simp only [hc3, ↓reduceIte] at hlt
       · -- Layer 3: `(k, 1)` -> `expected = 0`
         unfold schrijverLayerB at hlt; unfold schrijverColB
         split_ifs at hlt ⊢ <;> first | rfl | (dsimp only at hlt; omega)
       · -- Layer 0: `(k, s)` (`s ≥ 2`) -> `hlt : _ < 0` impossible!
         omega
     · by_cases hc3 : b₀.1.2.1 = 0 <;> simp only [hc3, ↓reduceIte] at hx' hlt ⊢
       · by_cases hc4 : b₀.1.1.1 = k - 1 <;> simp only [hc4, ↓reduceIte] at hlt
         · -- Layer 1: `(k - 1, 0)` -> only layer `0` (`col = 1`) is `< 1`!
           unfold schrijverLayerB at hlt; unfold schrijverColB
           split_ifs at hlt ⊢ <;> first | rfl | (dsimp only at hlt; omega)
         · -- Layer 6: `(x₀, 0)` (`1 ≤ x₀ ≤ k - 2`) -> `expected = 1`
           unfold schrijverLayerB at hlt; unfold schrijverColB
           split_ifs at hlt ⊢ <;> first | rfl | (dsimp only at hlt; omega)
       · -- Layer 5: `1 ≤ y₀ < x₀ ≤ k - 1` -> `expected = 0`
         unfold schrijverColB
         split_ifs <;> first | rfl | omega)

/-- Closed-form `MatchingSplitCert` on `schrijverModelGraph k` for all `k ≥ 3`. -/
noncomputable def schrijverModelMatchingSplitCert (k : ℕ) (hk : 3 ≤ k) :
    MatchingSplitCert (schrijverModelGraph k) where
  slopeA :=
    { bound := 1
      ord := fun a => if a.1.2 = a.1.1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      slope := fun a => if a.1.2 = a.1.1 then 0 else 1
      ord_ne := by
        intro a₁ a₂ hadj heq
        have hval := congrArg Fin.val heq
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hval
      proper := by
        intro a₁ a₂ hadj heq
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at heq
      merge := by
        intro a₀ u w hu hw _ _
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · simp [h2, h4]
        · exact absurd h1 h3
        · exact absurd h3 h1
        · simp [h2, h4] }
  slopeB :=
    { bound := 7
      ord := fun b => schrijverLayerB k b.1.1 b.1.2
      slope := fun b => schrijverColB k b.1.1 b.1.2
      ord_ne := by
        intro b₁ b₂ hadj heq
        apply schrijverColB_proper hk b₁ b₂ hadj
        rw [← colorOfSchrijverLayer_eq k b₁.1.1 b₁.1.2,
            ← colorOfSchrijverLayer_eq k b₂.1.1 b₂.1.2]
        exact congrArg colorOfSchrijverLayer heq
      proper := fun b₁ b₂ hadj => schrijverColB_proper hk b₁ b₂ hadj
      merge := fun b₀ u w hu hw hord_u hord_w =>
        (schrijverLayerB_earlier_col hk b₀ u hu hord_u).trans
          (schrijverLayerB_earlier_col hk b₀ w hw hord_w).symm }
  cross_right_unique := by
    intro a b₁ b₂ h1 h2
    apply Subtype.ext
    rcases h1 with ⟨ha, hx1, hy1⟩ | ⟨ha, hx1, hy1⟩ <;>
      rcases h2 with ⟨ha', hx2, hy2⟩ | ⟨ha', hx2, hy2⟩
    · exact Prod.ext (Fin.ext (hx1.trans hx2.symm)) (Fin.ext (hy1.trans hy2.symm))
    · exact absurd ha ha'
    · exact absurd ha' ha
    · exact Prod.ext (hx1.trans hx2.symm) (hy1.trans hy2.symm)
  cross_left_unique := by
    intro a₁ a₂ b h1 h2
    have hA1 : a₁.1.2 = a₁.1.1 ∨ a₁.1.2.1 = (a₁.1.1.1 + 1) % (k + 1) := by
      have h : ¬ (a₁.1.2 ≠ a₁.1.1 ∧ a₁.1.2.1 ≠ (a₁.1.1.1 + 1) % (k + 1)) := by
        simpa [schrijverIsB] using a₁.2
      tauto
    have hA2 : a₂.1.2 = a₂.1.1 ∨ a₂.1.2.1 = (a₂.1.1.1 + 1) % (k + 1) := by
      have h : ¬ (a₂.1.2 ≠ a₂.1.1 ∧ a₂.1.2.1 ≠ (a₂.1.1.1 + 1) % (k + 1)) := by
        simpa [schrijverIsB] using a₂.2
      tauto
    obtain ⟨hneb, hnsuccb⟩ := schrijverIsB_nat b.2
    have hxb_lt := b.1.1.2; have hyb_lt := b.1.2.2
    have hx1_lt := a₁.1.1.2; have hy1_lt := a₁.1.2.2
    have hx2_lt := a₂.1.1.2; have hy2_lt := a₂.1.2.2
    rw [mod_succ_eq_ite] at hA1 hA2
    apply Subtype.ext
    rcases h1 with ⟨ha1, hbx1, hby1⟩ | ⟨ha1, hbx1, hby1⟩ <;>
      rcases h2 with ⟨ha2, hbx2, hby2⟩ | ⟨ha2, hbx2, hby2⟩
    · rw [mod_pred_eq_ite] at hbx1 hbx2
      rw [mod_succ_eq_ite] at hby1 hby2
      have hxeq : a₁.1.1.1 = a₂.1.1.1 := by split_ifs at hbx1 hbx2 hby1 hby2 <;> omega
      have hx_fin : a₁.1.1 = a₂.1.1 := Fin.ext hxeq
      exact Prod.ext hx_fin (ha1.trans (hx_fin.trans ha2.symm))
    · exfalso
      rw [mod_pred_eq_ite] at hbx1
      rw [mod_succ_eq_ite] at hby1
      have hA2' : a₂.1.2.1 = if a₂.1.1.1 = k then 0 else a₂.1.1.1 + 1 := hA2.resolve_left ha2
      have hbx2' : b.1.1.1 = a₂.1.2.1 := congrArg Fin.val hbx2
      have hby2' : b.1.2.1 = a₂.1.1.1 := congrArg Fin.val hby2
      split_ifs at hbx1 hby1 hA2' <;> omega
    · exfalso
      rw [mod_pred_eq_ite] at hbx2
      rw [mod_succ_eq_ite] at hby2
      have hA1' : a₁.1.2.1 = if a₁.1.1.1 = k then 0 else a₁.1.1.1 + 1 := hA1.resolve_left ha1
      have hbx1' : b.1.1.1 = a₁.1.2.1 := congrArg Fin.val hbx1
      have hby1' : b.1.2.1 = a₁.1.1.1 := congrArg Fin.val hby1
      split_ifs at hbx2 hby2 hA1' <;> omega
    · exact Prod.ext (hby1.symm.trans hby2) (hbx1.symm.trans hbx2)

private lemma mem_gridSet_even_of_lt_gridR {k : ℕ} (p : Fin (k + 1) × Fin (k + 1))
    {j : ℕ} (hj_lt : j < gridR k p) :
    (⟨2 * ((p.2.1 + j + 1) % (k + 1)),
      by have := Nat.mod_lt (p.2.1 + j + 1) (by omega : 0 < k + 1); omega⟩ : Fin (2 * k + 2)) ∈
      gridSet k p := by
  have hr_le := gridR_le k p
  let jf : Fin k := ⟨j, by omega⟩
  have hmem := Finset.mem_image_of_mem (gridElem k p.2 (gridR k p)) (Finset.mem_univ jf)
  have hge : gridElem k p.2 (gridR k p) jf =
      ⟨2 * ((p.2.1 + j + 1) % (k + 1)),
        by have := Nat.mod_lt (p.2.1 + j + 1) (by omega : 0 < k + 1); omega⟩ := by
    unfold gridElem
    have hjf : jf.1 < gridR k p := hj_lt
    simp [hjf, jf]
  rwa [← hge]

private lemma mem_gridSet_odd_of_ge_gridR {k : ℕ} (p : Fin (k + 1) × Fin (k + 1))
    {j : ℕ} (hj_ge : gridR k p ≤ j) (hj_lt : j < k) :
    (⟨2 * ((p.2.1 + j + 1) % (k + 1)) + 1,
      by have := Nat.mod_lt (p.2.1 + j + 1) (by omega : 0 < k + 1); omega⟩ : Fin (2 * k + 2)) ∈
      gridSet k p := by
  let jf : Fin k := ⟨j, hj_lt⟩
  have hnot : ¬ (jf.1 < gridR k p) := by dsimp only [jf]; omega
  have hmem := Finset.mem_image_of_mem (gridElem k p.2 (gridR k p)) (Finset.mem_univ jf)
  have hge : gridElem k p.2 (gridR k p) jf =
      ⟨2 * ((p.2.1 + j + 1) % (k + 1)) + 1,
        by have := Nat.mod_lt (p.2.1 + j + 1) (by omega : 0 < k + 1); omega⟩ := by
    unfold gridElem
    simp [hnot, jf]
  rwa [← hge]

private lemma mem_gridSet_even_or_odd_of_ne {k : ℕ} (p : Fin (k + 1) × Fin (k + 1))
    {u : Fin (k + 1)} (hu : u ≠ p.2) :
    (⟨2 * u.1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p ∨
    (⟨2 * u.1 + 1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p := by
  obtain ⟨z, hz, hdiv⟩ := exists_mem_gridSet_div_two p hu
  have hcases : z.1 = 2 * u.1 ∨ z.1 = 2 * u.1 + 1 := by omega
  rcases hcases with h0 | h1
  · have hze : z = ⟨2 * u.1, by have := u.2; omega⟩ := Fin.ext h0
    exact Or.inl (by rwa [← hze])
  · have hze : z = ⟨2 * u.1 + 1, by have := u.2; omega⟩ := Fin.ext h1
    exact Or.inr (by rwa [← hze])

private lemma gridR_cases_of_isB {k : ℕ} (p : Fin (k + 1) × Fin (k + 1)) :
    (schrijverIsB k p = true ↔ 1 ≤ gridR k p ∧ gridR k p ≤ k - 1) ∧
    (p.2 = p.1 ↔ gridR k p = 0) ∧
    (p.2.1 = (p.1.1 + 1) % (k + 1) ↔ gridR k p = k) := by
  have hx := p.1.2; have hy := p.2.2
  have hr_le := gridR_le k p
  have h0 : p.2 = p.1 ↔ gridR k p = 0 := by
    constructor
    · intro h
      unfold gridR
      rw [h]
      have : p.1.1 + (k + 1) - p.1.1 = k + 1 := by omega
      rw [this, Nat.mod_self]
    · intro hr
      have hmod := add_gridR_mod k p
      rw [hr, add_zero, Nat.mod_eq_of_lt hy] at hmod
      exact Fin.ext hmod
  have hk_eq : p.2.1 = (p.1.1 + 1) % (k + 1) ↔ gridR k p = k := by
    rw [mod_succ_eq_ite]
    unfold gridR
    by_cases hxk : p.1.1 = k
    · simp only [hxk, ↓reduceIte]
      constructor
      · intro hy0
        rw [hy0]; simp [Nat.mod_eq_of_lt (by omega : k < k + 1)]
      · intro hr
        by_cases hy0 : p.2.1 = 0
        · exact hy0
        · have : k + (k + 1) - p.2.1 = (k - p.2.1) + (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr
          omega
    · simp only [hxk, ↓reduceIte]
      constructor
      · intro hy1
        rw [hy1]
        have : p.1.1 + (k + 1) - (p.1.1 + 1) = k := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · intro hr
        by_cases hle : p.2.1 ≤ p.1.1
        · have : p.1.1 + (k + 1) - p.2.1 = (p.1.1 - p.2.1) + (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hr
          omega
  refine ⟨?_, h0, hk_eq⟩
  simp only [schrijverIsB, decide_eq_true_eq, ne_eq, h0, hk_eq]
  omega

private lemma disjoint_gridSet_box_side {k : ℕ} (p₁ p₂ : Fin (k + 1) × Fin (k + 1))
    (hb₁ : schrijverIsB k p₁ = true) (hdisj : Disjoint (gridSet k p₁) (gridSet k p₂)) :
    p₂.2 = p₁.1 ∨ p₂.2.1 = (p₁.1.1 + 1) % (k + 1) := by
  obtain ⟨hr₁, _, _⟩ := gridR_cases_of_isB p₁
  have hr₁_bounds := hr₁.mp hb₁
  have h2x1 : (⟨2 * p₁.1.1, by have := p₁.1.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₁ := by
    have hm := mem_gridSet_even_of_lt_gridR p₁ (j := gridR k p₁ - 1) (by omega)
    have hmod : (p₁.2.1 + (gridR k p₁ - 1) + 1) % (k + 1) = p₁.1.1 := by
      have : p₁.2.1 + (gridR k p₁ - 1) + 1 = p₁.2.1 + gridR k p₁ := by omega
      rw [this, add_gridR_mod]
    convert hm using 1
    apply Fin.ext; dsimp only; rw [hmod]
  let x1_succ : Fin (k + 1) := ⟨(p₁.1.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
  have h2x1s_odd :
      (⟨2 * x1_succ.1 + 1, by have := x1_succ.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₁ := by
    have hm := mem_gridSet_odd_of_ge_gridR p₁ (j := gridR k p₁) le_rfl (by omega)
    have hmod : (p₁.2.1 + gridR k p₁ + 1) % (k + 1) = x1_succ.1 := by
      dsimp only [x1_succ]
      rw [← Nat.mod_add_mod, add_gridR_mod]
    convert hm using 1
    apply Fin.ext; dsimp only; rw [hmod]
  by_contra hnot
  push Not at hnot
  have hne1 : p₁.1 ≠ p₂.2 := Ne.symm hnot.1
  have hne2 : x1_succ ≠ p₂.2 := fun h => hnot.2 (congrArg Fin.val h).symm
  have hodd_in_S2 : (⟨2 * p₁.1.1 + 1, by have := p₁.1.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₂ := by
    rcases mem_gridSet_even_or_odd_of_ne p₂ hne1 with hev | hodd
    · exact False.elim (Finset.disjoint_left.mp hdisj h2x1 hev)
    · exact hodd
  have hev_in_S2 : (⟨2 * x1_succ.1, by have := x1_succ.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₂ := by
    rcases mem_gridSet_even_or_odd_of_ne p₂ hne2 with hev | hodd
    · exact hev
    · exact False.elim (Finset.disjoint_left.mp hdisj h2x1s_odd hodd)
  have hadj_cyc : ((2 * p₁.1.1 + 1) + 1) % (2 * k + 2) = 2 * x1_succ.1 := by
    dsimp only [x1_succ]
    have h1 := odd_succ_mod_two_mul_add_two k p₁.1.1
    rw [Nat.mod_eq_of_lt p₁.1.2] at h1
    simpa [Nat.add_assoc] using h1
  exact (gridSet_isCyclicStable k p₂).2 _ hodd_in_S2 _ hev_in_S2 hadj_cyc

lemma schrijverModelGraph_adj_of_disjoint {k : ℕ} (hk : 3 ≤ k)
    (p₁ p₂ : Fin (k + 1) × Fin (k + 1)) (hdisj : Disjoint (gridSet k p₁) (gridSet k p₂)) :
    (schrijverModelGraph k).Adj (schrijverGridSplitEquiv k p₁) (schrijverGridSplitEquiv k p₂) := by
  have hpne : p₁ ≠ p₂ := by
    rintro rfl
    have hempty : gridSet k p₁ = ∅ := disjoint_self.mp hdisj
    have hcard := (gridSet_isCyclicStable k p₁).1
    rw [hempty, Finset.card_empty] at hcard
    omega
  unfold schrijverGridSplitEquiv
  by_cases hb1 : schrijverIsB k p₁ = true <;> by_cases hb2 : schrijverIsB k p₂ = true <;>
    simp only [Equiv.coe_fn_mk, hb1, hb2, ↓reduceDIte, schrijverModelGraph]
  · have hy2 := disjoint_gridSet_box_side p₁ p₂ hb1 hdisj
    have hy1 := disjoint_gridSet_box_side p₂ p₁ hb2 hdisj.symm
    refine ⟨fun h => hpne (congrArg Subtype.val h), ?_, hy2⟩
    rcases hy1 with h | h
    · exact Or.inr h.symm
    · left
      rw [mod_succ_eq_ite] at h
      rw [mod_pred_eq_ite]
      have := p₁.2.2; have := p₂.1.2
      split_ifs at h ⊢ <;> omega
  · obtain ⟨hr1_iff, _, _⟩ := gridR_cases_of_isB p₁
    obtain ⟨hr2_iff, h2_0, h2_k⟩ := gridR_cases_of_isB p₂
    have hr1 := hr1_iff.mp hb1
    have hr2_0_or_k : gridR k p₂ = 0 ∨ gridR k p₂ = k := by
      have hnot : ¬ (1 ≤ gridR k p₂ ∧ gridR k p₂ ≤ k - 1) := by rw [← hr2_iff]; simp [hb2]
      have hle := gridR_le k p₂; omega
    rcases hr2_0_or_k with hr2_0 | hr2_k
    · left
      have ha2 : p₂.2 = p₂.1 := h2_0.mpr hr2_0
      have hodd_must_eq : ∀ u : Fin (k + 1),
          (⟨2 * u.1 + 1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₁ → u = p₂.2 := by
        intro u hu1
        by_contra hne
        obtain ⟨z, hz2, hdiv⟩ := exists_mem_gridSet_div_two p₂ hne
        rcases Finset.mem_image.mp hz2 with ⟨j, _, rfl⟩
        have hmod2 : (gridElem k p₂.2 (gridR k p₂) j).1 % 2 = 1 := by
          rw [gridElem_mod_two, hr2_0]
          have hnot_lt : ¬ (j.1 < 0) := by omega
          simp [hnot_lt]
        have hzeq : gridElem k p₂.2 (gridR k p₂) j = ⟨2 * u.1 + 1, by have := u.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hz2' : (⟨2 * u.1 + 1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₂ := by
          rw [← hzeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        exact Finset.disjoint_left.mp hdisj hu1 hz2'
      let u_start : Fin (k + 1) := ⟨(p₁.1.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hu_start : (⟨2 * u_start.1 + 1, by have := u_start.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₁ := by
        have hm := mem_gridSet_odd_of_ge_gridR p₁ (j := gridR k p₁) le_rfl (by omega)
        have hmod : (p₁.2.1 + gridR k p₁ + 1) % (k + 1) = u_start.1 := by
          dsimp only [u_start]; rw [← Nat.mod_add_mod, add_gridR_mod]
        convert hm using 1; apply Fin.ext; dsimp only; rw [hmod]
      let u_end : Fin (k + 1) := ⟨(p₁.2.1 + k) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hu_end : (⟨2 * u_end.1 + 1, by have := u_end.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₁ := by
        have hm := mem_gridSet_odd_of_ge_gridR p₁ (j := k - 1) (by omega) (by omega)
        have hmod : (p₁.2.1 + (k - 1) + 1) % (k + 1) = u_end.1 := by
          dsimp only [u_end]; congr 1; omega
        convert hm using 1; apply Fin.ext; dsimp only; rw [hmod]
      have he1 := congrArg Fin.val (hodd_must_eq u_start hu_start)
      have he2 := congrArg Fin.val (hodd_must_eq u_end hu_end)
      dsimp only [u_start, u_end] at he1 he2
      rw [ha2] at he1 he2
      rw [mod_succ_eq_ite] at he1
      rw [mod_pred_eq_ite] at he2
      refine ⟨ha2, ?_, ?_⟩
      · change p₁.1.1 = (p₂.1.1 + k) % (k + 1)
        rw [mod_pred_eq_ite]; have := p₁.1.2; have := p₂.1.2; split_ifs at he1 ⊢ <;> omega
      · change p₁.2.1 = (p₂.1.1 + 1) % (k + 1)
        rw [mod_succ_eq_ite]; have := p₁.2.2; have := p₂.1.2; split_ifs at he2 ⊢ <;> omega
    · right
      have ha2_ne : p₂.2 ≠ p₂.1 := by rw [ne_eq, h2_0, hr2_k]; omega
      have ha2_succ : p₂.2.1 = (p₂.1.1 + 1) % (k + 1) := h2_k.mpr hr2_k
      have heven_must_eq : ∀ u : Fin (k + 1),
          (⟨2 * u.1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₁ → u = p₂.2 := by
        intro u hu1
        by_contra hne
        obtain ⟨z, hz2, hdiv⟩ := exists_mem_gridSet_div_two p₂ hne
        rcases Finset.mem_image.mp hz2 with ⟨j, _, rfl⟩
        have hmod2 : (gridElem k p₂.2 (gridR k p₂) j).1 % 2 = 0 := by
          rw [gridElem_mod_two, hr2_k]; simp [j.2]
        have hzeq : gridElem k p₂.2 (gridR k p₂) j = ⟨2 * u.1, by have := u.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hz2' : (⟨2 * u.1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₂ := by
          rw [← hzeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        exact Finset.disjoint_left.mp hdisj hu1 hz2'
      let u_first : Fin (k + 1) := ⟨(p₁.2.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hu_first : (⟨2 * u_first.1, by have := u_first.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₁ := by
        have hm := mem_gridSet_even_of_lt_gridR p₁ (j := 0) (by omega)
        convert hm using 1
      have hu_last : (⟨2 * p₁.1.1, by have := p₁.1.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₁ := by
        have hm := mem_gridSet_even_of_lt_gridR p₁ (j := gridR k p₁ - 1) (by omega)
        have hmod : (p₁.2.1 + (gridR k p₁ - 1) + 1) % (k + 1) = p₁.1.1 := by
          have : p₁.2.1 + (gridR k p₁ - 1) + 1 = p₁.2.1 + gridR k p₁ := by omega
          rw [this, add_gridR_mod]
        convert hm using 1; apply Fin.ext; dsimp only; rw [hmod]
      have hx_eq : p₁.1 = p₂.2 := heven_must_eq p₁.1 hu_last
      have hy_succ : (p₁.2.1 + 1) % (k + 1) = p₂.2.1 :=
        congrArg Fin.val (heven_must_eq u_first hu_first)
      rw [ha2_succ, mod_succ_eq_ite, mod_succ_eq_ite] at hy_succ
      have hy_eq : p₁.2 = p₂.1 := by
        apply Fin.ext; have := p₁.2.2; have := p₂.1.2; split_ifs at hy_succ <;> omega
      exact ⟨ha2_ne, hx_eq, hy_eq⟩
  · obtain ⟨hr2_iff, _, _⟩ := gridR_cases_of_isB p₂
    obtain ⟨hr1_iff, h1_0, h1_k⟩ := gridR_cases_of_isB p₁
    have hr2 := hr2_iff.mp hb2
    have hr1_0_or_k : gridR k p₁ = 0 ∨ gridR k p₁ = k := by
      have hnot : ¬ (1 ≤ gridR k p₁ ∧ gridR k p₁ ≤ k - 1) := by rw [← hr1_iff]; simp [hb1]
      have hle := gridR_le k p₁; omega
    rcases hr1_0_or_k with hr1_0 | hr1_k
    · left
      have ha1 : p₁.2 = p₁.1 := h1_0.mpr hr1_0
      have hodd_must_eq : ∀ u : Fin (k + 1),
          (⟨2 * u.1 + 1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₂ → u = p₁.2 := by
        intro u hu2
        by_contra hne
        obtain ⟨z, hz1, hdiv⟩ := exists_mem_gridSet_div_two p₁ hne
        rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
        have hmod1 : (gridElem k p₁.2 (gridR k p₁) j).1 % 2 = 1 := by
          rw [gridElem_mod_two, hr1_0]
          have hnot_lt : ¬ (j.1 < 0) := by omega
          simp [hnot_lt]
        have hzeq : gridElem k p₁.2 (gridR k p₁) j = ⟨2 * u.1 + 1, by have := u.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hz1' : (⟨2 * u.1 + 1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₁ := by
          rw [← hzeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        exact Finset.disjoint_left.mp hdisj hz1' hu2
      let u_start : Fin (k + 1) := ⟨(p₂.1.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hu_start : (⟨2 * u_start.1 + 1, by have := u_start.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₂ := by
        have hm := mem_gridSet_odd_of_ge_gridR p₂ (j := gridR k p₂) le_rfl (by omega)
        have hmod : (p₂.2.1 + gridR k p₂ + 1) % (k + 1) = u_start.1 := by
          dsimp only [u_start]; rw [← Nat.mod_add_mod, add_gridR_mod]
        convert hm using 1; apply Fin.ext; dsimp only; rw [hmod]
      let u_end : Fin (k + 1) := ⟨(p₂.2.1 + k) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hu_end : (⟨2 * u_end.1 + 1, by have := u_end.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₂ := by
        have hm := mem_gridSet_odd_of_ge_gridR p₂ (j := k - 1) (by omega) (by omega)
        have hmod : (p₂.2.1 + (k - 1) + 1) % (k + 1) = u_end.1 := by
          dsimp only [u_end]; congr 1; omega
        convert hm using 1; apply Fin.ext; dsimp only; rw [hmod]
      have he1 := congrArg Fin.val (hodd_must_eq u_start hu_start)
      have he2 := congrArg Fin.val (hodd_must_eq u_end hu_end)
      dsimp only [u_start, u_end] at he1 he2
      rw [ha1] at he1 he2
      rw [mod_succ_eq_ite] at he1
      rw [mod_pred_eq_ite] at he2
      refine ⟨ha1, ?_, ?_⟩
      · change p₂.1.1 = (p₁.1.1 + k) % (k + 1)
        rw [mod_pred_eq_ite]; have := p₁.1.2; have := p₂.1.2; split_ifs at he1 ⊢ <;> omega
      · change p₂.2.1 = (p₁.1.1 + 1) % (k + 1)
        rw [mod_succ_eq_ite]; have := p₁.1.2; have := p₂.2.2; split_ifs at he2 ⊢ <;> omega
    · right
      have ha1_ne : p₁.2 ≠ p₁.1 := by rw [ne_eq, h1_0, hr1_k]; omega
      have ha1_succ : p₁.2.1 = (p₁.1.1 + 1) % (k + 1) := h1_k.mpr hr1_k
      have heven_must_eq : ∀ u : Fin (k + 1),
          (⟨2 * u.1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₂ → u = p₁.2 := by
        intro u hu2
        by_contra hne
        obtain ⟨z, hz1, hdiv⟩ := exists_mem_gridSet_div_two p₁ hne
        rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
        have hmod1 : (gridElem k p₁.2 (gridR k p₁) j).1 % 2 = 0 := by
          rw [gridElem_mod_two, hr1_k]; simp [j.2]
        have hzeq : gridElem k p₁.2 (gridR k p₁) j = ⟨2 * u.1, by have := u.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hz1' : (⟨2 * u.1, by have := u.2; omega⟩ : Fin (2 * k + 2)) ∈ gridSet k p₁ := by
          rw [← hzeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        exact Finset.disjoint_left.mp hdisj hz1' hu2
      let u_first : Fin (k + 1) := ⟨(p₂.2.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hu_first : (⟨2 * u_first.1, by have := u_first.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₂ := by
        have hm := mem_gridSet_even_of_lt_gridR p₂ (j := 0) (by omega)
        convert hm using 1
      have hu_last : (⟨2 * p₂.1.1, by have := p₂.1.2; omega⟩ : Fin (2 * k + 2)) ∈
          gridSet k p₂ := by
        have hm := mem_gridSet_even_of_lt_gridR p₂ (j := gridR k p₂ - 1) (by omega)
        have hmod : (p₂.2.1 + (gridR k p₂ - 1) + 1) % (k + 1) = p₂.1.1 := by
          have : p₂.2.1 + (gridR k p₂ - 1) + 1 = p₂.2.1 + gridR k p₂ := by omega
          rw [this, add_gridR_mod]
        convert hm using 1; apply Fin.ext; dsimp only; rw [hmod]
      have hx_eq : p₂.1 = p₁.2 := heven_must_eq p₂.1 hu_last
      have hy_succ : (p₂.2.1 + 1) % (k + 1) = p₁.2.1 :=
        congrArg Fin.val (heven_must_eq u_first hu_first)
      rw [ha1_succ, mod_succ_eq_ite, mod_succ_eq_ite] at hy_succ
      have hy_eq : p₂.2 = p₁.1 := by
        apply Fin.ext; have := p₁.1.2; have := p₂.2.2; split_ifs at hy_succ <;> omega
      exact ⟨ha1_ne, hx_eq, hy_eq⟩
  · obtain ⟨hr1_iff, h1_0, _⟩ := gridR_cases_of_isB p₁
    obtain ⟨hr2_iff, h2_0, _⟩ := gridR_cases_of_isB p₂
    have hr1_0_or_k : gridR k p₁ = 0 ∨ gridR k p₁ = k := by
      have hnot : ¬ (1 ≤ gridR k p₁ ∧ gridR k p₁ ≤ k - 1) := by rw [← hr1_iff]; simp [hb1]
      have := gridR_le k p₁; omega
    have hr2_0_or_k : gridR k p₂ = 0 ∨ gridR k p₂ = k := by
      have hnot : ¬ (1 ≤ gridR k p₂ ∧ gridR k p₂ ≤ k - 1) := by rw [← hr2_iff]; simp [hb2]
      have := gridR_le k p₂; omega
    have hex_u : ∃ u : Fin (k + 1), u ≠ p₁.2 ∧ u ≠ p₂.2 := by
      have hcard_lt : ({p₁.2, p₂.2} : Finset (Fin (k + 1))).card <
          (Finset.univ : Finset (Fin (k + 1))).card := by
        have hle : ({p₁.2, p₂.2} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact ⟨u, hu.1, hu.2⟩
    rcases hex_u with ⟨u, hu1, hu2⟩
    rcases hr1_0_or_k with hr1_0 | hr1_k <;> rcases hr2_0_or_k with hr2_0 | hr2_k
    · exfalso
      obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_gridSet_div_two p₁ hu1
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_gridSet_div_two p₂ hu2
      rcases Finset.mem_image.mp hz₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨j₂, _, rfl⟩
      have hm1 := gridElem_mod_two k p₁.2 (gridR k p₁) j₁
      have hm2 := gridElem_mod_two k p₂.2 (gridR k p₂) j₂
      rw [hr1_0] at hm1 hd₁; rw [hr2_0] at hm2 hd₂
      simp only [show ¬ (j₁.1 < 0) by omega, show ¬ (j₂.1 < 0) by omega, ↓reduceIte] at hm1 hm2
      have hzeq : gridElem k p₁.2 0 j₁ = gridElem k p₂.2 0 j₂ := Fin.ext (by omega)
      have hz₁' : gridElem k p₁.2 (gridR k p₁) j₁ ∈ gridSet k p₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
      have hz₂' : gridElem k p₂.2 (gridR k p₂) j₂ ∈ gridSet k p₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j₂)
      rw [hr1_0] at hz₁'; rw [hr2_0, ← hzeq] at hz₂'
      exact Finset.disjoint_left.mp hdisj hz₁' hz₂'
    · exact Or.inl ⟨h1_0.mpr hr1_0, fun h => by rw [h2_0.mp h] at hr2_k; omega⟩
    · exact Or.inr ⟨fun h => by rw [h1_0.mp h] at hr1_k; omega, h2_0.mpr hr2_0⟩
    · exfalso
      obtain ⟨z₁, hz₁, hd₁⟩ := exists_mem_gridSet_div_two p₁ hu1
      obtain ⟨z₂, hz₂, hd₂⟩ := exists_mem_gridSet_div_two p₂ hu2
      rcases Finset.mem_image.mp hz₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨j₂, _, rfl⟩
      have hm1 := gridElem_mod_two k p₁.2 (gridR k p₁) j₁
      have hm2 := gridElem_mod_two k p₂.2 (gridR k p₂) j₂
      have hj1_lt : j₁.1 < k := j₁.2; have hj2_lt : j₂.1 < k := j₂.2
      rw [hr1_k] at hm1 hd₁; rw [hr2_k] at hm2 hd₂
      simp only [hj1_lt, hj2_lt, ↓reduceIte] at hm1 hm2
      have hzeq : gridElem k p₁.2 k j₁ = gridElem k p₂.2 k j₂ := Fin.ext (by omega)
      have hz₁' : gridElem k p₁.2 (gridR k p₁) j₁ ∈ gridSet k p₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
      have hz₂' : gridElem k p₂.2 (gridR k p₂) j₂ ∈ gridSet k p₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j₂)
      rw [hr1_k] at hz₁'; rw [hr2_k, ← hzeq] at hz₂'
      exact Finset.disjoint_left.mp hdisj hz₁' hz₂'

/-- Graph homomorphism `SG(2k + 2, k) →g schrijverModelGraph k` (`k ≥ 3`). -/
noncomputable def schrijverHomToModel (k : ℕ) (hk : 3 ≤ k) :
    schrijverGraph (2 * k + 2) k →g schrijverModelGraph k where
  toFun S := schrijverGridSplitEquiv k ((schrijverGridEquiv k).symm S)
  map_rel' := by
    intro S T hadj
    have hdisj : Disjoint (gridSet k ((schrijverGridEquiv k).symm S))
        (gridSet k ((schrijverGridEquiv k).symm T)) := by
      have hS : gridSet k ((schrijverGridEquiv k).symm S) = S.1 :=
        congrArg Subtype.val ((schrijverGridEquiv k).apply_symm_apply S)
      have hT : gridSet k ((schrijverGridEquiv k).symm T) = T.1 :=
        congrArg Subtype.val ((schrijverGridEquiv k).apply_symm_apply T)
      rw [hS, hT]
      exact hadj.2
    exact schrijverModelGraph_adj_of_disjoint hk _ _ hdisj

/-- Every Schrijver graph `SG(2k + 2, k)` for `k ≥ 3` is triangle-free (`CliqueFree 3`). -/
theorem schrijverGraph_cliqueFree_three (k : ℕ) (hk : 3 ≤ k) :
    (schrijverGraph (2 * k + 2) k).CliqueFree 3 :=
  cliqueFree_three_of_hom (schrijverHomToModel k hk)
    (schrijverModelMatchingSplitCert k hk).toMonoCrossSplitCert.cliqueFree_three

/-- **Exact Auxiliary-Factor Shannon Capacity of All Triangle-Free Schrijver Graphs
`SG(2k + 2, k)` (`k ≥ 3`)** (classically `4`-chromatic by Schrijver 1978; `Colorable 4` for all
`k ≥ 1` and `¬ (SG(8, 3)).Colorable 3` are machine-checked above):
`Λ(SG(2k + 2, k)) = (k + 1)^2 / 2`. -/
theorem schrijverGraph_auxiliaryFactor_eq (k : ℕ) (hk : 3 ≤ k) :
    auxiliaryFactor (schrijverGraph (2 * k + 2) k) = ((k + 1 : ℝ) ^ 2) / 2 := by
  have : Nonempty (SchrijverVert (2 * k + 2) k) := ⟨gridToVert k (0, 0)⟩
  have h := auxiliaryFactor_eq_half_of_hom_monoCrossSplit_adjEquiv
    (schrijverHomToModel k hk)
    (schrijverModelMatchingSplitCert k hk).toMonoCrossSplitCert
    (schrijverShiftEquiv (by omega : 2 ≤ 2 * k + 2))
    (schrijverShiftEquiv_adj (by omega) (by omega))
  rw [h, card_schrijverVert_two_mul_add_two]
  push_cast
  ring

/-- **Exact Auxiliary-Factor Multiplicativity on All Triangle-Free Schrijver Graphs
`SG(2k + 2, k)` (`k ≥ 3`)** (classically `4`-chromatic by Schrijver 1978):
`Λ(SG(2k + 2, k)) = α_f(SG(2k + 2, k))`. -/
theorem schrijverGraph_auxiliaryFactor_eq_fractionalIndependenceNumber (k : ℕ) (hk : 3 ≤ k) :
    auxiliaryFactor (schrijverGraph (2 * k + 2) k) =
      fractionalIndependenceNumber (schrijverGraph (2 * k + 2) k) := by
  have : Nonempty (SchrijverVert (2 * k + 2) k) := ⟨gridToVert k (0, 0)⟩
  exact auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_adjEquiv
    (schrijverHomToModel k hk)
    (schrijverModelMatchingSplitCert k hk).toMonoCrossSplitCert
    (schrijverShiftEquiv (by omega : 2 ≤ 2 * k + 2))
    (schrijverShiftEquiv_adj (by omega) (by omega))

end SchrijverGraphs

end TruthMines.ShannonCapacityComputability
