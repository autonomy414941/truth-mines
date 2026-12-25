module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Results.TotalColoringIndependentBlowups.Defs
public import TruthMines.Results.TotalColoringIndependentBlowups.BalancedDetachment
public import TruthMines.Results.TotalColoringIndependentBlowups.OrientationsAndRegularArcs

/-!
# Sharp Regular Blowup Threshold, Truszczyński's Questions (1983), and Irregular Extension

Proves Theorem 2 and all corollaries for uniform independent blowups `uniformBlowup G t`:
* `regular_blowup_positive_hasBlockListEdgeColoring` / `_hasOneFactorization`:
  every connected, even-order, `r`-regular finite simple graph (`r, t ≥ 1`) satisfies
  `HasBlockListEdgeColoring G (fun _ => t) (r * t)`,
  `HasPrescribedBaseTotalExtension G (fun _ => t) (r * t + 2)`, and
  `HasOneFactorization (uniformBlowup G t)` whenever `Even t ∨ r ≤ t * Nat.gcd r 2`.
* `twoLobeGraph`: explicit connected, even-order, `r`-regular simple graph on `Bool × Fin L`
  (`L = r + 1` for even `r ≥ 4`, `L = r + 2` for odd `r ≥ 3`) possessing a base perfect matching
  whose `t`-blowup has a perfect matching yet no `1`-factorization whenever
  `Odd t ∧ t * Nat.gcd r 2 < r`.
* `regular_blowup_threshold_iff`: exact TFAE characterization (Theorem 2).
* `cubic_uniformBlowup_hasOneFactorization` & `truszczynski_five_regular_three_blowup_counterexample`:
  complete solutions to both open questions of Truszczyński (*Demonstratio Math.* 16 (1983), p. 759).
* `irregular_connected_blowup_hasBlockListEdgeColoring` &
  `irregular_connected_blowup_hasPrescribedBaseTotalExtension`: extension to all connected irregular
  graphs of maximum degree `r` via iterative twin-deficiency doubling.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TotalColoringIndependentBlowups

open SimpleGraph Finset

section MonotonicityAndPositiveRegime

lemma hasBlockListEdgeColoring_mono {V : Type*} (G : SimpleGraph V) (b : V → ℕ)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : HasBlockListEdgeColoring G b k₁) :
    HasBlockListEdgeColoring G b k₂ := by
  intro C L hcard
  exact h C L (fun e he => le_trans hle (hcard e he))

lemma maxWeightedDeg_le_of_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) (t : ℕ) :
    maxWeightedDeg G (fun _ => t) ≤ r * t := by
  unfold maxWeightedDeg
  refine Finset.sup_le fun v _ => ?_
  unfold weightedDeg
  rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree v]
  exact Nat.mul_le_mul_right t (hdeg v)

lemma hasOneFactorization_of_hasBlockListEdgeColoring_regular
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (ht_pos : 0 < t)
    (hreg : G.IsRegularOfDegree r)
    (hlist : HasBlockListEdgeColoring G (fun _ => t) (r * t)) :
    HasOneFactorization (uniformBlowup G t) := by
  have v₀ : V := Classical.arbitrary V
  have hNE : Nonempty (BlowupVert (fun _ : V => t)) := ⟨⟨v₀, ⟨0, ht_pos⟩⟩⟩
  have hreg_b : (uniformBlowup G t).IsRegularOfDegree (r * t) :=
    uniformBlowup_isRegularOfDegree G hreg t
  rw [hasOneFactorization_iff_exists_properEdgeColoring (uniformBlowup G t) hreg_b]
  obtain ⟨c, _, hc_prop⟩ := hlist (Fin (r * t))
    (fun _ : Sym2 V => (Finset.univ : Finset (Fin (r * t))))
    (fun _ _ => by rw [Finset.card_univ, Fintype.card_fin])
  exact ⟨c, hc_prop⟩

/-- **Positive Regime of Theorem 2**: for any connected, even-order, `r`-regular finite simple
graph `G` (`r, t ≥ 1`), `Even t ∨ r ≤ t * Nat.gcd r 2` implies `r * t`-block-list edge
colorability of `uniformBlowup G t`. -/
theorem regular_blowup_positive_hasBlockListEdgeColoring
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hevenV : Even (Fintype.card V))
    {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t)
    (hreg : G.IsRegularOfDegree r)
    (hthresh : Even t ∨ r ≤ t * Nat.gcd r 2) :
    HasBlockListEdgeColoring G (fun _ => t) (r * t) := by
  by_cases ht_ev : Even t
  · have hev := even_multiplicities_hasBlockListEdgeColoring G (fun _ => t)
      (fun _ => ht_pos) (fun _ => ht_ev)
    exact hasBlockListEdgeColoring_mono G (fun _ => t)
      (maxWeightedDeg_le_of_degree_le G (fun v => le_of_eq (hreg v)) t) hev
  · have ht_odd : Odd t := Nat.not_even_iff_odd.mp ht_ev
    rcases hthresh with h | h
    · exact (ht_ev h).elim
    · exact odd_multiplicity_regular_hasBlockListEdgeColoring G hconn hevenV
        hr_pos ht_pos ht_odd hreg h

theorem regular_blowup_positive_hasPrescribedBaseTotalExtension
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hevenV : Even (Fintype.card V))
    {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t)
    (hreg : G.IsRegularOfDegree r)
    (hthresh : Even t ∨ r ≤ t * Nat.gcd r 2) :
    HasPrescribedBaseTotalExtension G (fun _ => t) (r * t + 2) :=
  hasPrescribedBaseTotalExtension_of_hasBlockListEdgeColoring G (fun _ => t) (r * t)
    (regular_blowup_positive_hasBlockListEdgeColoring G hconn hevenV hr_pos ht_pos hreg hthresh)

theorem regular_blowup_positive_hasOneFactorization
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hevenV : Even (Fintype.card V))
    {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t)
    (hreg : G.IsRegularOfDegree r)
    (hthresh : Even t ∨ r ≤ t * Nat.gcd r 2) :
    HasOneFactorization (uniformBlowup G t) := by
  have : Nonempty V := hconn.nonempty
  exact hasOneFactorization_of_hasBlockListEdgeColoring_regular G ht_pos hreg
    (regular_blowup_positive_hasBlockListEdgeColoring G hconn hevenV hr_pos ht_pos hreg hthresh)

end MonotonicityAndPositiveRegime

section TwoLobeCounterexampleAndTheorem2

/-- Odd lobe size `L = r + 1 + r % 2` (`r + 1` for even `r`, `r + 2` for odd `r`). -/
def lobeSize (r : ℕ) : ℕ := r + 1 + r % 2

lemma lobeSize_ge_five {r : ℕ} (hr : 3 ≤ r) : 5 ≤ lobeSize r := by
  dsimp only [lobeSize]; omega

lemma lobeSize_odd (r : ℕ) : Odd (lobeSize r) := by
  refine ⟨(r + r % 2) / 2, ?_⟩
  dsimp only [lobeSize]; omega

/-- Missing internal pairs inside each lobe of `twoLobeGraph r`. -/
def lobeMissing (r : ℕ) (u v : Fin (lobeSize r)) : Prop :=
  if r % 2 = 0 then
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)
  else
    (u.1 < lobeSize r - 1 ∧ v.1 < lobeSize r - 1 ∧ u.1 / 2 = v.1 / 2) ∨
    (u.1 = 0 ∧ v.1 = lobeSize r - 1) ∨
    (u.1 = lobeSize r - 1 ∧ v.1 = 0)

instance instDecidableLobeMissing (r : ℕ) (u v : Fin (lobeSize r)) :
    Decidable (lobeMissing r u v) := by
  unfold lobeMissing; infer_instance

/-- Cross-lobe bridge pairs between `false` and `true` in `twoLobeGraph r` (`2` bridges when `r`
is even, `1` bridge when `r` is odd — always equal to `Nat.gcd r 2`). -/
def crossBridge (r : ℕ) (u v : Fin (lobeSize r)) : Prop :=
  if r % 2 = 0 then
    (u.1 = 0 ∧ v.1 = 0) ∨ (u.1 = 1 ∧ v.1 = 1)
  else
    u.1 = 0 ∧ v.1 = 0

instance instDecidableCrossBridge (r : ℕ) (u v : Fin (lobeSize r)) :
    Decidable (crossBridge r u v) := by
  unfold crossBridge; infer_instance

/-- Explicit two-lobe `r`-regular base graph on `Bool × Fin (lobeSize r)`. -/
def twoLobeGraph (r : ℕ) : SimpleGraph (Bool × Fin (lobeSize r)) where
  Adj p q :=
    if p.1 = q.1 then
      p.2 ≠ q.2 ∧ ¬ lobeMissing r p.2 q.2
    else
      crossBridge r p.2 q.2
  symm := ⟨by
    intro ⟨b₁, u⟩ ⟨b₂, v⟩ h
    dsimp only at h ⊢
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte] at h ⊢
      refine ⟨h.1.symm, ?_⟩
      intro hm
      apply h.2
      unfold lobeMissing at hm ⊢
      split_ifs at hm ⊢ <;> omega
    · have hb' : b₂ ≠ b₁ := Ne.symm hb
      simp only [hb, hb', ↓reduceIte] at h ⊢
      unfold crossBridge at h ⊢
      split_ifs at h ⊢ <;> omega⟩
  loopless := ⟨fun ⟨b, u⟩ h => by simp at h⟩

lemma twoLobeGraph_adj_same (r : ℕ) (b : Bool) (u v : Fin (lobeSize r)) :
    (twoLobeGraph r).Adj (b, u) (b, v) ↔ (u ≠ v ∧ ¬ lobeMissing r u v) := by
  simp [twoLobeGraph]

lemma twoLobeGraph_adj_diff (r : ℕ) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) (u v : Fin (lobeSize r)) :
    (twoLobeGraph r).Adj (b₁, u) (b₂, v) ↔ crossBridge r u v := by
  simp [twoLobeGraph, hne]

instance instDecidableRelTwoLobeAdj (r : ℕ) : DecidableRel (twoLobeGraph r).Adj := by
  intro p q
  change Decidable (if p.1 = q.1 then p.2 ≠ q.2 ∧ ¬ lobeMissing r p.2 q.2 else crossBridge r p.2 q.2)
  infer_instance

lemma twoLobeGraph_even_card (r : ℕ) :
    Even (Fintype.card (Bool × Fin (lobeSize r))) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact ⟨lobeSize r, by ring⟩

lemma twoLobeGraph_connected {r : ℕ} (hr : 3 ≤ r) :
    (twoLobeGraph r).Connected := by
  have hL5 : 5 ≤ lobeSize r := lobeSize_ge_five hr
  let z0 : Fin (lobeSize r) := ⟨0, by omega⟩
  let z1 : Fin (lobeSize r) := ⟨1, by omega⟩
  let z2 : Fin (lobeSize r) := ⟨2, by omega⟩
  have : Nonempty (Bool × Fin (lobeSize r)) := ⟨(false, z0)⟩
  have hreach_z0 : ∀ (b : Bool) (u : Fin (lobeSize r)),
      (twoLobeGraph r).Reachable (b, u) (b, z0) := by
    intro b u
    by_cases hu0 : u.1 = 0
    · have : u = z0 := Fin.ext hu0
      subst this; exact SimpleGraph.Reachable.refl _
    · by_cases hev : r % 2 = 0
      · have hadj_20 : (twoLobeGraph r).Adj (b, z2) (b, z0) := by
          rw [twoLobeGraph_adj_same]
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp [z2, z0] at this; omega, ?_⟩
          unfold lobeMissing; simp [hev, z2, z0]
        by_cases hu2 : u.1 = 2
        · have : u = z2 := Fin.ext hu2
          subst this; exact hadj_20.reachable
        · have hadj_u2 : (twoLobeGraph r).Adj (b, u) (b, z2) := by
            rw [twoLobeGraph_adj_same]
            refine ⟨fun h => hu2 (congrArg Fin.val h), ?_⟩
            unfold lobeMissing; simp [hev, z2]
          exact hadj_u2.reachable.trans hadj_20.reachable
      · have hadj_20 : (twoLobeGraph r).Adj (b, z2) (b, z0) := by
          rw [twoLobeGraph_adj_same]
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp [z2, z0] at this; omega, ?_⟩
          unfold lobeMissing; simp only [hev, ↓reduceIte]; dsimp [z2, z0]; omega
        have hadj_12 : (twoLobeGraph r).Adj (b, z1) (b, z2) := by
          rw [twoLobeGraph_adj_same]
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp [z1, z2] at this; omega, ?_⟩
          unfold lobeMissing; simp only [hev, ↓reduceIte]; dsimp [z1, z2]; omega
        by_cases hu1 : u.1 = 1
        · have : u = z1 := Fin.ext hu1
          subst this; exact hadj_12.reachable.trans hadj_20.reachable
        · have hu_ge2 : 2 ≤ u.1 := by omega
          have hadj_u1 : (twoLobeGraph r).Adj (b, u) (b, z1) := by
            rw [twoLobeGraph_adj_same]
            refine ⟨fun h => hu1 (congrArg Fin.val h), ?_⟩
            unfold lobeMissing; simp only [hev, ↓reduceIte]; dsimp [z1]; omega
          exact hadj_u1.reachable.trans (hadj_12.reachable.trans hadj_20.reachable)
  have hbridge : (twoLobeGraph r).Adj (false, z0) (true, z0) := by
    rw [twoLobeGraph_adj_diff r Bool.false_ne_true]
    unfold crossBridge; dsimp [z0]; split_ifs <;> omega
  refine ⟨fun ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ => ?_⟩
  have h1 := hreach_z0 b₁ u₁
  have h2 := (hreach_z0 b₂ u₂).symm
  cases b₁ <;> cases b₂
  · exact h1.trans h2
  · exact h1.trans (hbridge.reachable.trans h2)
  · exact h1.trans (hbridge.symm.reachable.trans h2)
  · exact h1.trans h2

lemma twoLobeGraph_isRegularOfDegree {r : ℕ} (hr : 3 ≤ r) :
    (twoLobeGraph r).IsRegularOfDegree r := by
  have hL5 : 5 ≤ lobeSize r := lobeSize_ge_five hr
  intro ⟨b, u⟩
  have hu_lt_L : u.1 < lobeSize r := u.2
  rw [← (twoLobeGraph r).card_neighborFinset_eq_degree]
  let sameS : Finset (Fin (lobeSize r)) :=
    Finset.univ.filter (fun v => v ≠ u ∧ ¬ lobeMissing r u v)
  let crossS : Finset (Fin (lobeSize r)) :=
    Finset.univ.filter (fun v => crossBridge r u v)
  have hcard_split : ((twoLobeGraph r).neighborFinset (b, u)).card =
      sameS.card + crossS.card := by
    let embSame : Fin (lobeSize r) ↪ Bool × Fin (lobeSize r) :=
      ⟨fun v => (b, v), fun _ _ h => (Prod.mk.inj h).2⟩
    let embCross : Fin (lobeSize r) ↪ Bool × Fin (lobeSize r) :=
      ⟨fun v => (!b, v), fun _ _ h => (Prod.mk.inj h).2⟩
    have hdisj : Disjoint (sameS.map embSame) (crossS.map embCross) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨v2, _, hEq⟩
      have : (!b) = b := (Prod.mk.inj hEq).1
      cases b <;> simp at this
    have hunion : (twoLobeGraph r).neighborFinset (b, u) =
        sameS.map embSame ∪ crossS.map embCross := by
      ext ⟨b', v⟩
      by_cases hb : b = b'
      · subst hb
        simp only [SimpleGraph.mem_neighborFinset, twoLobeGraph_adj_same, Finset.mem_union,
          Finset.mem_map]
        constructor
        · intro h
          exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h.1, h.2⟩, rfl⟩
        · rintro (⟨x, hx, hEq⟩ | ⟨x, _, hEq⟩)
          · have hxv : x = v := (Prod.mk.inj hEq).2
            subst hxv
            rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
            exact ⟨Ne.symm h1, h2⟩
          · have : (!b) = b := (Prod.mk.inj hEq).1
            cases b <;> simp at this
      · have hb' : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
        subst hb'
        simp only [SimpleGraph.mem_neighborFinset, twoLobeGraph_adj_diff r hb, Finset.mem_union,
          Finset.mem_map]
        constructor
        · intro h
          exact Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
        · rintro (⟨x, _, hEq⟩ | ⟨x, hx, hEq⟩)
          · exact (hb (Prod.mk.inj hEq).1).elim
          · have hxv : x = v := (Prod.mk.inj hEq).2
            subst hxv
            exact (Finset.mem_filter.mp hx).2
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [hcard_split]
  let badS : Finset (Fin (lobeSize r)) :=
    Finset.univ.filter (fun v => v = u ∨ lobeMissing r u v)
  have hsame_compl : sameS = badSᶜ := by
    ext v
    simp only [sameS, badS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
  have hsame_card : sameS.card = lobeSize r - badS.card := by
    rw [hsame_compl, Finset.card_compl, Fintype.card_fin]
  rw [hsame_card]
  let z0 : Fin (lobeSize r) := ⟨0, by omega⟩
  let z1 : Fin (lobeSize r) := ⟨1, by omega⟩
  let zlast : Fin (lobeSize r) := ⟨lobeSize r - 1, by omega⟩
  by_cases hev : r % 2 = 0
  · have hL_eq : lobeSize r = r + 1 := by dsimp [lobeSize]; omega
    by_cases hu0 : u.1 = 0
    · have hbad_eq : badS = {z0, z1} := by
        ext v; simp only [badS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, lobeMissing, hev, ↓reduceIte, Fin.ext_iff, z0, z1]
        omega
      have hcross_eq : crossS = {z0} := by
        ext v; simp only [crossS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, crossBridge, hev, ↓reduceIte, Fin.ext_iff, z0]
        omega
      have h01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
      rw [hbad_eq, hcross_eq, Finset.card_pair h01, Finset.card_singleton]; omega
    · by_cases hu1 : u.1 = 1
      · have hbad_eq : badS = {z0, z1} := by
          ext v; simp only [badS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, lobeMissing, hev, ↓reduceIte, Fin.ext_iff, z0, z1]
          omega
        have hcross_eq : crossS = {z1} := by
          ext v; simp only [crossS, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, crossBridge, hev, ↓reduceIte, Fin.ext_iff, z1]
          omega
        have h01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
        rw [hbad_eq, hcross_eq, Finset.card_pair h01, Finset.card_singleton]; omega
      · have hbad_eq : badS = {u} := by
          ext v; simp only [badS, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, lobeMissing, hev, ↓reduceIte, Fin.ext_iff]
          omega
        have hcross_eq : crossS = ∅ := by
          ext v; simp only [crossS, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, crossBridge, hev, ↓reduceIte]
          omega
        have hbad_c : badS.card = 1 := by rw [hbad_eq, Finset.card_singleton]
        have hcross_c : crossS.card = 0 := by rw [hcross_eq, Finset.card_empty]
        rw [hbad_c, hcross_c, hL_eq]; omega
  · have hrmod : r % 2 = 1 := by omega
    have hL_eq : lobeSize r = r + 2 := by dsimp [lobeSize]; omega
    by_cases hu0 : u.1 = 0
    · have hbad_eq : badS = insert z0 {z1, zlast} := by
        ext v; simp only [badS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, lobeMissing, hev, ↓reduceIte, Fin.ext_iff, z0, z1, zlast]
        omega
      have hcross_eq : crossS = {z0} := by
        ext v; simp only [crossS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, crossBridge, hev, ↓reduceIte, Fin.ext_iff, z0]
        omega
      have h0_not : z0 ∉ ({z1, zlast} : Finset (Fin (lobeSize r))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, z1, zlast]; omega
      have h1last : z1 ≠ zlast := fun h => by
        have := congrArg Fin.val h; dsimp [z1, zlast] at this; omega
      rw [hbad_eq, hcross_eq, Finset.card_insert_of_notMem h0_not, Finset.card_pair h1last,
        Finset.card_singleton, hL_eq]
      omega
    · have hcross_eq : crossS = ∅ := by
        ext v; simp only [crossS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, crossBridge, hev, ↓reduceIte]
        omega
      have hcross_c : crossS.card = 0 := by rw [hcross_eq, Finset.card_empty]
      by_cases hulast : u.1 = lobeSize r - 1
      · have hbad_eq : badS = {u, z0} := by
          ext v; simp only [badS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, lobeMissing, hev, ↓reduceIte, Fin.ext_iff, z0]
          omega
        have hu_ne0 : u ≠ z0 := fun h => hu0 (congrArg Fin.val h)
        have hbad_c : badS.card = 2 := by rw [hbad_eq, Finset.card_pair hu_ne0]
        rw [hbad_c, hcross_c, hL_eq]; omega
      · have hu_lt : u.1 < lobeSize r - 1 := by omega
        have hpartner_lt : (if u.1 % 2 = 0 then u.1 + 1 else u.1 - 1) < lobeSize r := by
          split_ifs <;> omega
        let partner : Fin (lobeSize r) :=
          ⟨if u.1 % 2 = 0 then u.1 + 1 else u.1 - 1, hpartner_lt⟩
        have hbad_eq : badS = {u, partner} := by
          ext v; simp only [badS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, lobeMissing, hev, ↓reduceIte, Fin.ext_iff, partner]
          have hv_lt := v.2
          split_ifs <;> omega
        have hu_nep : u ≠ partner := by
          intro h; have := congrArg Fin.val h; dsimp [partner] at this; split_ifs at this <;> omega
        have hbad_c : badS.card = 2 := by rw [hbad_eq, Finset.card_pair hu_nep]
        rw [hbad_c, hcross_c, hL_eq]; omega

lemma twoLobeMate_succ_lt {r : ℕ} (u : Fin (lobeSize r)) (hodd : u.1 % 2 = 1) :
    u.1 + 1 < lobeSize r := by
  have hu := u.2
  rcases lobeSize_odd r with ⟨k, hk⟩
  omega

/-- Fixed-point-free involution `mate` defining an explicit perfect matching of `twoLobeGraph r`
for every `r ≥ 3`: `(false, 0) ↔ (true, 0)` across the bridge, and `(b, 2k + 1) ↔ (b, 2k + 2)`
inside each lobe. -/
def twoLobeMate (r : ℕ) (p : Bool × Fin (lobeSize r)) : Bool × Fin (lobeSize r) :=
  if p.2.1 = 0 then
    (!p.1, p.2)
  else if hodd : p.2.1 % 2 = 1 then
    (p.1, ⟨p.2.1 + 1, twoLobeMate_succ_lt p.2 hodd⟩)
  else
    (p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩)

lemma twoLobeMate_involutive (r : ℕ) :
    Function.Involutive (twoLobeMate r) := by
  intro ⟨b, u⟩
  unfold twoLobeMate
  dsimp only
  by_cases hu0 : u.1 = 0
  · simp [hu0]
  · by_cases hodd : u.1 % 2 = 1
    · have h1 : u.1 + 1 ≠ 0 := by omega
      have h2 : ¬ ((u.1 + 1) % 2 = 1) := by omega
      simp only [hu0, ↓reduceIte, hodd, ↓reduceDIte, h1, h2]
      exact Prod.ext rfl (Fin.ext (by dsimp only; rfl))
    · have hu_ge2 : 2 ≤ u.1 := by omega
      have h1 : u.1 - 1 ≠ 0 := by omega
      have h2 : (u.1 - 1) % 2 = 1 := by omega
      simp only [hu0, ↓reduceIte, hodd, ↓reduceDIte, h1, h2]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

lemma twoLobeMate_adj {r : ℕ} (hr : 3 ≤ r) (p : Bool × Fin (lobeSize r)) :
    (twoLobeGraph r).Adj p (twoLobeMate r p) := by
  have hL5 : 5 ≤ lobeSize r := lobeSize_ge_five hr
  rcases p with ⟨b, u⟩
  have hu_lt : u.1 < lobeSize r := u.2
  unfold twoLobeMate
  dsimp only
  by_cases hu0 : u.1 = 0
  · simp only [hu0, ↓reduceIte]
    have hbb : b ≠ !b := by cases b <;> decide
    rw [twoLobeGraph_adj_diff r hbb]
    unfold crossBridge
    split_ifs
    · exact Or.inl ⟨hu0, hu0⟩
    · exact ⟨hu0, hu0⟩
  · by_cases hodd : u.1 % 2 = 1
    · have hsucc_lt : u.1 + 1 < lobeSize r := twoLobeMate_succ_lt u hodd
      have hmate : (if u.1 = 0 then (!b, u) else if h : u.1 % 2 = 1 then
          (b, ⟨u.1 + 1, twoLobeMate_succ_lt u h⟩) else
          (b, ⟨u.1 - 1, by have := u.2; omega⟩)) = (b, ⟨u.1 + 1, hsucc_lt⟩) := by
        simp [hu0, hodd]
      rw [hmate, twoLobeGraph_adj_same]
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      intro hm
      unfold lobeMissing at hm
      dsimp only at hm
      split_ifs at hm
      · rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu0 h1
        · exact h2
      · rcases hm with hm | ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact hu0 h1
        · exact h2
    · have hpred_lt : u.1 - 1 < lobeSize r := Nat.lt_of_le_of_lt (Nat.sub_le u.1 1) u.2
      have hmate : (if u.1 = 0 then (!b, u) else if h : u.1 % 2 = 1 then
          (b, ⟨u.1 + 1, twoLobeMate_succ_lt u h⟩) else
          (b, ⟨u.1 - 1, by have := u.2; omega⟩)) = (b, ⟨u.1 - 1, hpred_lt⟩) := by
        simp [hu0, hodd]
      rw [hmate, twoLobeGraph_adj_same]
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      intro hm
      unfold lobeMissing at hm
      dsimp only at hm
      split_ifs at hm <;> omega

lemma twoLobeGraph_exists_perfectMatching {r : ℕ} (hr : 3 ≤ r) :
    ∃ M : Set (Sym2 (Bool × Fin (lobeSize r))),
      IsPerfectMatching (twoLobeGraph r) M := by
  let M : Set (Sym2 (Bool × Fin (lobeSize r))) :=
    { e | ∃ p, e = s(p, twoLobeMate r p) }
  refine ⟨M, ?_, ?_⟩
  · rintro e ⟨p, rfl⟩
    exact (SimpleGraph.mem_edgeSet _).mpr (twoLobeMate_adj hr p)
  · intro p
    refine ⟨s(p, twoLobeMate r p), ⟨⟨p, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨⟨q, rfl⟩, hp_mem⟩
    rcases Sym2.mem_iff.mp hp_mem with rfl | hEq
    · rfl
    · rw [hEq, twoLobeMate_involutive r q, Sym2.eq_swap]

lemma twoLobeGraph_not_hasOneFactorization_blowup
    {r t : ℕ} (hr : 3 ≤ r) (ht_odd : Odd t) (hbelow : t * Nat.gcd r 2 < r)
    (hfac : HasOneFactorization (uniformBlowup (twoLobeGraph r) t)) : False := by
  have ht_pos : 0 < t := ht_odd.pos
  have hL5 : 5 ≤ lobeSize r := lobeSize_ge_five hr
  let V := Bool × Fin (lobeSize r)
  let W := BlowupVert (fun _ : V => t)
  let H := uniformBlowup (twoLobeGraph r) t
  have hreg_H : H.IsRegularOfDegree (r * t) :=
    uniformBlowup_isRegularOfDegree (twoLobeGraph r) (twoLobeGraph_isRegularOfDegree hr) t
  let S : Finset W := Finset.univ.filter (fun p : W => p.1.1 = false)
  have hS_card : S.card = lobeSize r * t := by
    let idx : Fin (lobeSize r) × Fin t ↪ W :=
      ⟨fun ui => ⟨(false, ui.1), ui.2⟩, fun ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h => by
        cases h; rfl⟩
    have heq : S = (Finset.univ : Finset (Fin (lobeSize r) × Fin t)).map idx := by
      ext ⟨⟨b, u⟩, i⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, idx]
      constructor
      · intro hb; subst hb; exact ⟨(u, i), rfl⟩
      · rintro ⟨⟨u', i'⟩, hEq⟩; exact congrArg (fun w : W => w.1.1) hEq.symm
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hS_odd : Odd S.card := by
    rw [hS_card]
    exact (lobeSize_odd r).mul ht_odd
  have hle_cut := le_cut_of_hasOneFactorization_odd_shore H hreg_H hfac S hS_odd
  -- Compute exact cut cardinality `Nat.gcd r 2 * (t * t)`
  let crossPairs : Finset (Fin (lobeSize r) × Fin (lobeSize r)) :=
    Finset.univ.filter (fun uv => crossBridge r uv.1 uv.2)
  have hcross_card : crossPairs.card = Nat.gcd r 2 := by
    let z0 : Fin (lobeSize r) := ⟨0, by omega⟩
    let z1 : Fin (lobeSize r) := ⟨1, by omega⟩
    by_cases hev : r % 2 = 0
    · have hgcd : Nat.gcd r 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hev)
      have heq : crossPairs = {(z0, z0), (z1, z1)} := by
        ext ⟨u, v⟩
        simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, crossBridge, hev, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff, z0, z1]
      have hne : (z0, z0) ≠ (z1, z1) := fun h => by
        have := congrArg (fun p : Fin (lobeSize r) × Fin (lobeSize r) => p.1.1) h
        dsimp [z0, z1] at this; omega
      rw [heq, Finset.card_pair hne, hgcd]
    · have hodd_r : Odd r := Nat.odd_iff.mpr (by omega)
      have hgcd : Nat.gcd r 2 = 1 := by
        rcases hodd_r with ⟨kr, rfl⟩
        rw [Nat.gcd_rec]; simp
      have heq : crossPairs = {(z0, z0)} := by
        ext ⟨u, v⟩
        simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, crossBridge, hev, ↓reduceIte, Prod.mk.injEq, Fin.ext_iff, z0]
      rw [heq, Finset.card_singleton, hgcd]
  let cut := H.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∉ S, e = s(u, v))
  have hcut_eq : cut.card = Nat.gcd r 2 * (t * t) := by
    let prodSet : Finset ((Fin (lobeSize r) × Fin (lobeSize r)) × (Fin t × Fin t)) :=
      crossPairs ×ˢ Finset.univ
    have hbij : cut.card = prodSet.card := by
      symm
      refine Finset.card_bij
        (fun x _ => s((⟨(false, x.1.1), x.2.1⟩ : W), ⟨(true, x.1.2), x.2.2⟩))
        (fun ⟨⟨u, v⟩, ⟨i, j⟩⟩ hx => by
          have hcb : crossBridge r u v :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
          have hadj_base : (twoLobeGraph r).Adj (false, u) (true, v) := hcb
          have hadj_H : H.Adj ⟨(false, u), i⟩ ⟨(true, v), j⟩ := hadj_base
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj_H, ?_⟩
          exact ⟨⟨(false, u), i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            ⟨(true, v), j⟩, fun hm => Bool.false_ne_true (Finset.mem_filter.mp hm).2.symm, rfl⟩)
        (fun ⟨⟨u₁, v₁⟩, ⟨i₁, j₁⟩⟩ _ ⟨⟨u₂, v₂⟩, ⟨i₂, j₂⟩⟩ _ hEq => by
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · cases h1; cases h2; rfl
          · exact (Bool.false_ne_true (congrArg (fun w : W => w.1.1) h1)).elim)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨heE, ⟨p, hpS, q, hqNotS, rfl⟩⟩
          have hadj : H.Adj p q := SimpleGraph.mem_edgeFinset.mp heE
          rcases p with ⟨⟨bp, up⟩, ip⟩
          rcases q with ⟨⟨bq, uq⟩, iq⟩
          have hbp : bp = false := (Finset.mem_filter.mp hpS).2
          subst hbp
          have hbq : bq = true := by
            cases bq
            · exact (hqNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
            · rfl
          subst hbq
          have hcb : crossBridge r up uq := hadj
          exact ⟨((up, uq), (ip, iq)),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩, Finset.mem_univ _⟩,
            rfl⟩)
    rw [hbij, Finset.card_product, hcross_card, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  change r * t ≤ cut.card at hle_cut
  rw [hcut_eq] at hle_cut
  have hstrict : Nat.gcd r 2 * (t * t) < r * t := by
    calc Nat.gcd r 2 * (t * t) = (t * Nat.gcd r 2) * t := by ring
      _ < r * t := Nat.mul_lt_mul_of_pos_right hbelow ht_pos
  omega

/-- **Negative Regime Witness of Theorem 2**: whenever `r, t ≥ 1`, `Odd t`, and
`t * Nat.gcd r 2 < r`, there exists a finite connected, even-order, `r`-regular simple graph `G`
possessing a base perfect matching such that `uniformBlowup G t` has a perfect matching yet admits
neither a `1`-factorization nor an `(r * t)`-block-list edge coloring. -/
theorem regular_blowup_negative_counterexample
    {r t : ℕ} (ht_odd : Odd t) (hbelow : t * Nat.gcd r 2 < r) :
    ∃ (L : ℕ) (_ : 0 < L),
      let G := twoLobeGraph r
      Fintype.card (Bool × Fin (lobeSize r)) = 2 * L ∧
      G.Connected ∧
      Even (Fintype.card (Bool × Fin (lobeSize r))) ∧
      G.IsRegularOfDegree r ∧
      (∃ M, IsPerfectMatching G M) ∧
      (∃ M', IsPerfectMatching (uniformBlowup G t) M') ∧
      ¬ HasOneFactorization (uniformBlowup G t) ∧
      ¬ HasBlockListEdgeColoring G (fun _ => t) (r * t) := by
  have ht_pos : 0 < t := ht_odd.pos
  have hr3 : 3 ≤ r := by
    rcases Nat.even_or_odd r with hev | hodd
    · have hgcd : Nat.gcd r 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp hev)
      rw [hgcd] at hbelow; omega
    · rcases hodd with ⟨kr, rfl⟩
      have hgcd : Nat.gcd (2 * kr + 1) 2 = 1 := by rw [Nat.gcd_rec]; simp
      rw [hgcd] at hbelow; omega
  have hL_pos : 0 < lobeSize r := by have := lobeSize_ge_five hr3; omega
  obtain ⟨M, hM⟩ := twoLobeGraph_exists_perfectMatching hr3
  obtain ⟨M', hM'⟩ := isPerfectMatching_uniformBlowup_of_base hM t
  have hconn := twoLobeGraph_connected hr3
  have hev := twoLobeGraph_even_card r
  have hreg := twoLobeGraph_isRegularOfDegree hr3
  have hno_fac : ¬ HasOneFactorization (uniformBlowup (twoLobeGraph r) t) :=
    twoLobeGraph_not_hasOneFactorization_blowup hr3 ht_odd hbelow
  have hno_list : ¬ HasBlockListEdgeColoring (twoLobeGraph r) (fun _ => t) (r * t) := by
    intro hlist
    have : Nonempty (Bool × Fin (lobeSize r)) := hconn.nonempty
    exact hno_fac (hasOneFactorization_of_hasBlockListEdgeColoring_regular (twoLobeGraph r) ht_pos hreg hlist)
  refine ⟨lobeSize r, hL_pos, ?_, hconn, hev, hreg, ⟨M, hM⟩, ⟨M', hM'⟩, hno_fac, hno_list⟩
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- **Theorem 2 (Sharp Threshold Equivalence for Uniform Blowups of Regular Graphs)**:
for all `r, t ≥ 1`, the following three properties are pairwise equivalent:
1. Every finite connected, even-order, `r`-regular simple graph `G` satisfies
   `HasBlockListEdgeColoring G (fun _ => t) (r * t)`.
2. Every finite connected, even-order, `r`-regular simple graph `G` satisfies
   `HasOneFactorization (uniformBlowup G t)`.
3. `Even t ∨ r ≤ t * Nat.gcd r 2`. -/
theorem regular_blowup_threshold_iff {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t) :
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasBlockListEdgeColoring G (fun _ => t) (r * t)) ↔
      (Even t ∨ r ≤ t * Nat.gcd r 2)) ∧
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasOneFactorization (uniformBlowup G t)) ↔
      (Even t ∨ r ≤ t * Nat.gcd r 2)) := by
  have h3_to_1 : (Even t ∨ r ≤ t * Nat.gcd r 2) →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasBlockListEdgeColoring G (fun _ => t) (r * t) := by
    intro hthresh V _ _ G _ hconn hev hreg
    exact regular_blowup_positive_hasBlockListEdgeColoring G hconn hev hr_pos ht_pos hreg hthresh
  have h1_to_2 :
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasBlockListEdgeColoring G (fun _ => t) (r * t)) →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasOneFactorization (uniformBlowup G t)) := by
    intro h1 V _ _ G _ hconn hev hreg
    have : Nonempty V := hconn.nonempty
    exact hasOneFactorization_of_hasBlockListEdgeColoring_regular G ht_pos hreg
      (h1 V G hconn hev hreg)
  have h2_to_3 :
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasOneFactorization (uniformBlowup G t)) →
      (Even t ∨ r ≤ t * Nat.gcd r 2) := by
    intro h2
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ht_not_ev, hbelow⟩
    have ht_odd : Odd t := Nat.not_even_iff_odd.mp ht_not_ev
    obtain ⟨_, _, _, hconn, hev, hreg, _, _, hno_fac, _⟩ :=
      regular_blowup_negative_counterexample ht_odd hbelow
    exact hno_fac (h2 (Bool × Fin (lobeSize r)) (twoLobeGraph r) hconn hev hreg)
  exact ⟨⟨fun h1 => h2_to_3 (h1_to_2 h1), h3_to_1⟩,
    ⟨h2_to_3, fun h3 => h1_to_2 (h3_to_1 h3)⟩⟩

end TwoLobeCounterexampleAndTheorem2

section TruszczynskiQuestions

/-- Every finite odd-regular simple graph has even vertex cardinality (by the handshaking lemma
`∑ v, G.degree v = 2 * |E(G)|`). -/
lemma even_card_of_odd_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr_odd : Odd r)
    (hreg : G.IsRegularOfDegree r) :
    Even (Fintype.card V) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * r := by
    calc ∑ v : V, G.degree v = ∑ _v : V, r := Finset.sum_congr rfl fun v _ => hreg v
      _ = Fintype.card V * r := by simp
  rw [hconst] at hsum
  rcases hr_odd with ⟨kr, rfl⟩
  rcases Nat.even_or_odd (Fintype.card V) with hev | ⟨kv, hkv⟩
  · exact hev
  · exfalso
    rw [hkv] at hsum
    have hodd_prod : (2 * kv + 1) * (2 * kr + 1) = 2 * (2 * kv * kr + kv + kr) + 1 := by ring
    omega

/-- **Affirmative Answer to Truszczyński's First Question (1983)**: for *every* finite `3`-regular
(cubic) simple graph `G` (connected or disconnected) and every `t ≥ 2` (`t > 1`),
`uniformBlowup G t` admits a `1`-factorization. -/
theorem cubic_uniformBlowup_hasOneFactorization.{u}
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {t : ℕ} (ht : 2 ≤ t) :
    HasOneFactorization (uniformBlowup G t) := by
  classical
  have ht_pos : 0 < t := by omega
  have hthresh : Even t ∨ 3 ≤ t * Nat.gcd 3 2 := by
    by_cases hev : Even t
    · exact Or.inl hev
    · have hodd : Odd t := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨kt, rfl⟩
      have hgcd : Nat.gcd 3 2 = 1 := by decide
      right; rw [hgcd]; omega
  -- Strong induction on `Fintype.card W` across all finite cubic graphs `H : SimpleGraph W` in `Type u`
  have go : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W ≤ n → H.IsRegularOfDegree 3 →
      HasOneFactorization (uniformBlowup H t) := by
    intro n
    induction n with
    | zero =>
      intro W _ _ H _ hcard _
      have h0 : Fintype.card W = 0 := Nat.eq_zero_of_le_zero hcard
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp h0
      refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      ext e
      simp only [Set.iUnion_of_empty, Set.mem_empty_iff_false, false_iff]
      induction e using Sym2.ind with
      | _ p _ => exact IsEmpty.elim inferInstance p.1
    | succ k ih =>
      intro W _ _ H _ hcard hreg
      by_cases hemp : Fintype.card W = 0
      · exact ih H (by omega) hreg
      have hw_pos : 0 < Fintype.card W := Nat.pos_of_ne_zero hemp
      have : Nonempty W := Fintype.card_pos_iff.mp hw_pos
      by_cases hconn : H.Connected
      · have hevW : Even (Fintype.card W) :=
          even_card_of_odd_regular H ⟨1, by ring⟩ hreg
        exact regular_blowup_positive_hasOneFactorization H hconn hevW
          (by decide : 0 < 3) ht_pos hreg hthresh
      · -- Split `W` into a connected component `A` of some `w₀` and its nonempty complement `B`
        let w₀ : W := Classical.arbitrary W
        let A : Finset W := Finset.univ.filter (fun u => H.Reachable w₀ u)
        let B : Finset W := Finset.univ.filter (fun u => ¬ H.Reachable w₀ u)
        have hw₀A : w₀ ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, SimpleGraph.Reachable.refl w₀⟩
        have hB_ne : B.Nonempty := by
          by_contra hB_emp
          rw [Finset.not_nonempty_iff_eq_empty] at hB_emp
          apply hconn
          refine ⟨fun u v => ?_⟩
          have hu : H.Reachable w₀ u := by
            by_contra hnu
            have : u ∈ (∅ : Finset W) := hB_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩
            exact Finset.notMem_empty u this
          have hv : H.Reachable w₀ v := by
            by_contra hnv
            have : v ∈ (∅ : Finset W) := hB_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnv⟩
            exact Finset.notMem_empty v this
          exact hu.symm.trans hv
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro u huA huB
          exact (Finset.mem_filter.mp huB).2 (Finset.mem_filter.mp huA).2
        have hAB_union : A ∪ B = Finset.univ := by
          ext u
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        have hAB_card : A.card + B.card = Fintype.card W := by
          rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ]
        have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨w₀, hw₀A⟩
        have hB_pos : 0 < B.card := Finset.card_pos.mpr hB_ne
        have hA_closed : ∀ ⦃u v : W⦄, H.Adj u v → (u ∈ A ↔ v ∈ A) := by
          intro u v hadj
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        have hB_closed : ∀ ⦃u v : W⦄, H.Adj u v → (u ∈ B ↔ v ∈ B) := by
          intro u v hadj
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact not_congr (by simpa [A, Finset.mem_filter] using hA_closed hadj)
        let HA : SimpleGraph {u : W // u ∈ A} :=
          { Adj := fun x y => H.Adj x.1 y.1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun x h => H.loopless.irrefl x.1 h⟩ }
        let HB : SimpleGraph {u : W // u ∈ B} :=
          { Adj := fun x y => H.Adj x.1 y.1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun x h => H.loopless.irrefl x.1 h⟩ }
        have hregA : HA.IsRegularOfDegree 3 := by
          intro x
          rw [← HA.card_neighborFinset_eq_degree, ← hreg x.1, ← H.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (y : {u // u ∈ A}) _ => y.1)
            (fun y hy => (SimpleGraph.mem_neighborFinset H x.1 y.1).mpr
              ((SimpleGraph.mem_neighborFinset HA x y).mp hy))
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => by
              have hadj : H.Adj x.1 v := (SimpleGraph.mem_neighborFinset H x.1 v).mp hv
              have hvA : v ∈ A := (hA_closed hadj).mp x.2
              exact ⟨⟨v, hvA⟩, (SimpleGraph.mem_neighborFinset HA x ⟨v, hvA⟩).mpr hadj, rfl⟩)
        have hregB : HB.IsRegularOfDegree 3 := by
          intro x
          rw [← HB.card_neighborFinset_eq_degree, ← hreg x.1, ← H.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (y : {u // u ∈ B}) _ => y.1)
            (fun y hy => (SimpleGraph.mem_neighborFinset H x.1 y.1).mpr
              ((SimpleGraph.mem_neighborFinset HB x y).mp hy))
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => by
              have hadj : H.Adj x.1 v := (SimpleGraph.mem_neighborFinset H x.1 v).mp hv
              have hvB : v ∈ B := (hB_closed hadj).mp x.2
              exact ⟨⟨v, hvB⟩, (SimpleGraph.mem_neighborFinset HB x ⟨v, hvB⟩).mpr hadj, rfl⟩)
        have hcardA : Fintype.card {u : W // u ∈ A} ≤ k := by
          rw [Fintype.card_coe]; omega
        have hcardB : Fintype.card {u : W // u ∈ B} ≤ k := by
          rw [Fintype.card_coe]; omega
        have hfacA : HasOneFactorization (uniformBlowup HA t) := ih HA hcardA hregA
        have hfacB : HasOneFactorization (uniformBlowup HB t) := ih HB hcardB hregB
        have : Nonempty (BlowupVert (fun _ : {u // u ∈ A} => t)) :=
          ⟨⟨⟨w₀, hw₀A⟩, ⟨0, ht_pos⟩⟩⟩
        obtain ⟨b₀, hb₀B⟩ := hB_ne
        have : Nonempty (BlowupVert (fun _ : {u // u ∈ B} => t)) :=
          ⟨⟨⟨b₀, hb₀B⟩, ⟨0, ht_pos⟩⟩⟩
        have : Nonempty (BlowupVert (fun _ : W => t)) := ⟨⟨w₀, ⟨0, ht_pos⟩⟩⟩
        obtain ⟨cA, hcA⟩ := (hasOneFactorization_iff_exists_properEdgeColoring
          (uniformBlowup HA t) (uniformBlowup_isRegularOfDegree HA hregA t)).mp hfacA
        obtain ⟨cB, hcB⟩ := (hasOneFactorization_iff_exists_properEdgeColoring
          (uniformBlowup HB t) (uniformBlowup_isRegularOfDegree HB hregB t)).mp hfacB
        -- Lift edges from `uniformBlowup HA t` and `uniformBlowup HB t` into `uniformBlowup H t`
        let liftVA : BlowupVert (fun _ : {u // u ∈ A} => t) → BlowupVert (fun _ : W => t) :=
          fun p => ⟨p.1.1, p.2⟩
        let liftVB : BlowupVert (fun _ : {u // u ∈ B} => t) → BlowupVert (fun _ : W => t) :=
          fun p => ⟨p.1.1, p.2⟩
        have hliftVA_inj : Function.Injective liftVA := fun ⟨⟨u₁, _⟩, i₁⟩ ⟨⟨u₂, _⟩, i₂⟩ h => by
          cases h; rfl
        have hliftVB_inj : Function.Injective liftVB := fun ⟨⟨u₁, _⟩, i₁⟩ ⟨⟨u₂, _⟩, i₂⟩ h => by
          cases h; rfl
        let liftEA : (uniformBlowup HA t).edgeSet → (uniformBlowup H t).edgeSet := fun e =>
          ⟨Sym2.map liftVA e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ p q => exact he⟩
        let liftEB : (uniformBlowup HB t).edgeSet → (uniformBlowup H t).edgeSet := fun e =>
          ⟨Sym2.map liftVB e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ p q => exact he⟩
        have hliftEA_inj : Function.Injective liftEA := fun e₁ e₂ h =>
          Subtype.ext (Sym2.map.injective hliftVA_inj (congrArg Subtype.val h))
        have hliftEB_inj : Function.Injective liftEB := fun e₁ e₂ h =>
          Subtype.ext (Sym2.map.injective hliftVB_inj (congrArg Subtype.val h))
        have hcover_or : ∀ e : (uniformBlowup H t).edgeSet,
            (∃ eA, liftEA eA = e) ∨ (∃ eB, liftEB eB = e) := by
          rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ p q =>
            have hadj : H.Adj p.1 q.1 := he
            by_cases hpA : p.1 ∈ A
            · have hqA : q.1 ∈ A := (hA_closed hadj).mp hpA
              left
              exact ⟨⟨s(⟨⟨p.1, hpA⟩, p.2⟩, ⟨⟨q.1, hqA⟩, q.2⟩), hadj⟩, rfl⟩
            · have hpB : p.1 ∈ B := by
                have := Finset.mem_univ p.1
                rw [← hAB_union] at this
                exact (Finset.mem_union.mp this).resolve_left hpA
              have hqB : q.1 ∈ B := (hB_closed hadj).mp hpB
              right
              exact ⟨⟨s(⟨⟨p.1, hpB⟩, p.2⟩, ⟨⟨q.1, hqB⟩, q.2⟩), hadj⟩, rfl⟩
        have hexB : ∀ (e : (uniformBlowup H t).edgeSet),
            ¬ (∃ eA, liftEA eA = e) → ∃ eB, liftEB eB = e :=
          fun e hnot => (hcover_or e).resolve_left hnot
        let c : (uniformBlowup H t).edgeSet → Fin (3 * t) := fun e =>
          if hA : ∃ eA, liftEA eA = e then cA (Classical.choose hA)
          else cB (Classical.choose (hexB e hA))
        rw [hasOneFactorization_iff_exists_properEdgeColoring (uniformBlowup H t)
          (uniformBlowup_isRegularOfDegree H hreg t)]
        refine ⟨c, ?_⟩
        intro e₁ e₂ hne w hw₁ hw₂ hEq
        -- Check whether `w.1 ∈ A` or `w.1 ∈ B`: incident edges must come from the same side!
        have hnotB_of_wA : ∀ {e : (uniformBlowup H t).edgeSet},
            w ∈ (e : Sym2 _) → w.1 ∈ A → ∀ eB, liftEB eB ≠ e := by
          intro ⟨e, he⟩ hwe hwA ⟨eB, heB⟩ hEqB
          have hmap : Sym2.map liftVB eB = e := congrArg Subtype.val hEqB
          subst hmap
          induction eB using Sym2.ind with
          | _ p q =>
            rcases Sym2.mem_iff.mp hwe with h1 | h2
            · have hpB : w.1 ∈ B := (congrArg Sigma.fst h1) ▸ p.1.2
              exact Finset.disjoint_left.mp hAB_disj hwA hpB
            · have hqB : w.1 ∈ B := (congrArg Sigma.fst h2) ▸ q.1.2
              exact Finset.disjoint_left.mp hAB_disj hwA hqB
        have hnotA_of_wB : ∀ {e : (uniformBlowup H t).edgeSet},
            w ∈ (e : Sym2 _) → w.1 ∈ B → ∀ eA, liftEA eA ≠ e := by
          intro ⟨e, he⟩ hwe hwB ⟨eA, heA⟩ hEqA
          have hmap : Sym2.map liftVA eA = e := congrArg Subtype.val hEqA
          subst hmap
          induction eA using Sym2.ind with
          | _ p q =>
            rcases Sym2.mem_iff.mp hwe with h1 | h2
            · have hpA : w.1 ∈ A := (congrArg Sigma.fst h1) ▸ p.1.2
              exact Finset.disjoint_left.mp hAB_disj hpA hwB
            · have hqA : w.1 ∈ A := (congrArg Sigma.fst h2) ▸ q.1.2
              exact Finset.disjoint_left.mp hAB_disj hqA hwB
        by_cases hwA : w.1 ∈ A
        · have hex1 : ∃ eA, liftEA eA = e₁ :=
            (hcover_or e₁).resolve_right (fun ⟨eB, hB⟩ => hnotB_of_wA hw₁ hwA eB hB)
          have hex2 : ∃ eA, liftEA eA = e₂ :=
            (hcover_or e₂).resolve_right (fun ⟨eB, hB⟩ => hnotB_of_wA hw₂ hwA eB hB)
          dsimp only [c] at hEq
          simp only [hex1, hex2, ↓reduceDIte] at hEq
          let a₁ := Classical.choose hex1
          let a₂ := Classical.choose hex2
          have ha₁ : liftEA a₁ = e₁ := Classical.choose_spec hex1
          have ha₂ : liftEA a₂ = e₂ := Classical.choose_spec hex2
          have hneA : a₁ ≠ a₂ := fun h => hne (ha₁.symm.trans ((congrArg liftEA h).trans ha₂))
          let wA : BlowupVert (fun _ : {u // u ∈ A} => t) := ⟨⟨w.1, hwA⟩, w.2⟩
          have hmemA₁ : wA ∈ (a₁ : Sym2 _) := by
            have : liftVA wA ∈ Sym2.map liftVA (a₁ : Sym2 _) := by
              have heq_val : Sym2.map liftVA (a₁ : Sym2 _) = (e₁ : Sym2 _) :=
                congrArg Subtype.val ha₁
              rw [heq_val]; exact hw₁
            rcases Sym2.mem_map.mp this with ⟨z, hz, hzw⟩
            exact (hliftVA_inj hzw) ▸ hz
          have hmemA₂ : wA ∈ (a₂ : Sym2 _) := by
            have : liftVA wA ∈ Sym2.map liftVA (a₂ : Sym2 _) := by
              have heq_val : Sym2.map liftVA (a₂ : Sym2 _) = (e₂ : Sym2 _) :=
                congrArg Subtype.val ha₂
              rw [heq_val]; exact hw₂
            rcases Sym2.mem_map.mp this with ⟨z, hz, hzw⟩
            exact (hliftVA_inj hzw) ▸ hz
          exact hcA hneA wA hmemA₁ hmemA₂ hEq
        · have hwB : w.1 ∈ B := by
            have := Finset.mem_univ w.1
            rw [← hAB_union] at this
            exact (Finset.mem_union.mp this).resolve_left hwA
          have hnot1 : ¬ ∃ eA, liftEA eA = e₁ := fun ⟨eA, hA⟩ => hnotA_of_wB hw₁ hwB eA hA
          have hnot2 : ¬ ∃ eA, liftEA eA = e₂ := fun ⟨eA, hA⟩ => hnotA_of_wB hw₂ hwB eA hA
          dsimp only [c] at hEq
          simp only [hnot1, hnot2, ↓reduceDIte] at hEq
          let b₁ := Classical.choose (hexB e₁ hnot1)
          let b₂ := Classical.choose (hexB e₂ hnot2)
          have hb₁ : liftEB b₁ = e₁ := Classical.choose_spec (hexB e₁ hnot1)
          have hb₂ : liftEB b₂ = e₂ := Classical.choose_spec (hexB e₂ hnot2)
          have hneB : b₁ ≠ b₂ := fun h => hne (hb₁.symm.trans ((congrArg liftEB h).trans hb₂))
          let wB : BlowupVert (fun _ : {u // u ∈ B} => t) := ⟨⟨w.1, hwB⟩, w.2⟩
          have hmemB₁ : wB ∈ (b₁ : Sym2 _) := by
            have : liftVB wB ∈ Sym2.map liftVB (b₁ : Sym2 _) := by
              have heq_val : Sym2.map liftVB (b₁ : Sym2 _) = (e₁ : Sym2 _) :=
                congrArg Subtype.val hb₁
              rw [heq_val]; exact hw₁
            rcases Sym2.mem_map.mp this with ⟨z, hz, hzw⟩
            exact (hliftVB_inj hzw) ▸ hz
          have hmemB₂ : wB ∈ (b₂ : Sym2 _) := by
            have : liftVB wB ∈ Sym2.map liftVB (b₂ : Sym2 _) := by
              have heq_val : Sym2.map liftVB (b₂ : Sym2 _) = (e₂ : Sym2 _) :=
                congrArg Subtype.val hb₂
              rw [heq_val]; exact hw₂
            rcases Sym2.mem_map.mp this with ⟨z, hz, hzw⟩
            exact (hliftVB_inj hzw) ▸ hz
          exact hcB hneB wB hmemB₁ hmemB₂ hEq
  exact go (Fintype.card V) G le_rfl hreg

/-- **Negative Answer to Truszczyński's Second Question (1983)**: at `(r, t) = (5, 3)`, the explicit
connected `14`-vertex `5`-regular graph `twoLobeGraph 5` possesses a base perfect matching and its
`t = 3` uniform blowup (`42` vertices, `15`-regular) possesses a perfect matching, yet
`uniformBlowup (twoLobeGraph 5) 3` admits NO `1`-factorization. -/
theorem truszczynski_five_regular_three_blowup_counterexample :
    let G := twoLobeGraph 5
    Fintype.card (Bool × Fin (lobeSize 5)) = 14 ∧
    Fintype.card (BlowupVert (fun _ : Bool × Fin (lobeSize 5) => 3)) = 42 ∧
    G.Connected ∧
    G.IsRegularOfDegree 5 ∧
    (∃ M, IsPerfectMatching G M) ∧
    (∃ M', IsPerfectMatching (uniformBlowup G 3) M') ∧
    ¬ HasOneFactorization (uniformBlowup G 3) := by
  have hr3 : 3 ≤ 5 := by decide
  have ht_odd : Odd 3 := ⟨1, by ring⟩
  have hbelow : 3 * Nat.gcd 5 2 < 5 := by decide
  obtain ⟨M, hM⟩ := twoLobeGraph_exists_perfectMatching hr3
  obtain ⟨M', hM'⟩ := isPerfectMatching_uniformBlowup_of_base hM 3
  refine ⟨?_, ?_, twoLobeGraph_connected hr3, twoLobeGraph_isRegularOfDegree hr3,
    ⟨M, hM⟩, ⟨M', hM'⟩, twoLobeGraph_not_hasOneFactorization_blowup hr3 ht_odd hbelow⟩
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; decide
  · rw [card_blowupVert_const, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; decide

end TruszczynskiQuestions

section IrregularConnectedExtension

/-- Single-step deficiency-reducing double cover on `Bool × V`: two disjoint copies of `G` linked by
twin edges `(false, v) -- (true, v)` precisely at vertices `v` of degree `< r`. -/
def doubleDeficit {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : SimpleGraph (Bool × V) where
  Adj p q :=
    if p.1 = q.1 then G.Adj p.2 q.2
    else p.2 = q.2 ∧ G.degree p.2 < r
  symm := ⟨by
    intro ⟨b₁, u⟩ ⟨b₂, v⟩ h
    dsimp only at h ⊢
    by_cases hb : b₁ = b₂
    · subst hb; simp only [↓reduceIte] at h ⊢; exact h.symm
    · have hb' : b₂ ≠ b₁ := Ne.symm hb
      simp only [hb, hb', ↓reduceIte] at h ⊢
      exact ⟨h.1.symm, h.1 ▸ h.2⟩⟩
  loopless := ⟨fun ⟨_, u⟩ h => by simp only [↓reduceIte] at h; exact G.loopless.irrefl u h⟩

lemma doubleDeficit_adj_same {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (b : Bool) (u v : V) :
    (doubleDeficit G r).Adj (b, u) (b, v) ↔ G.Adj u v := by
  simp [doubleDeficit]

lemma doubleDeficit_adj_diff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) (u v : V) :
    (doubleDeficit G r).Adj (b₁, u) (b₂, v) ↔ (u = v ∧ G.degree u < r) := by
  simp [doubleDeficit, hne]

instance instDecidableRelDoubleDeficit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    DecidableRel (doubleDeficit G r).Adj := by
  intro p q
  change Decidable (if p.1 = q.1 then G.Adj p.2 q.2 else p.2 = q.2 ∧ G.degree p.2 < r)
  infer_instance

lemma doubleDeficit_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (p : Bool × V) :
    (doubleDeficit G r).degree p =
      G.degree p.2 + (if G.degree p.2 < r then 1 else 0) := by
  rcases p with ⟨b, v⟩
  dsimp only
  let embSame : V ↪ Bool × V := ⟨fun u => (b, u), fun _ _ h => (Prod.mk.inj h).2⟩
  by_cases hlt : G.degree v < r
  · simp only [hlt, ↓reduceIte]
    rw [← (doubleDeficit G r).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree v]
    have hnotMem : (!b, v) ∉ (G.neighborFinset v).map embSame := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨u, _, hEq⟩
      have : b = !b := (Prod.mk.inj hEq).1
      cases b <;> simp at this
    have heq : (doubleDeficit G r).neighborFinset (b, v) =
        insert (!b, v) ((G.neighborFinset v).map embSame) := by
      ext ⟨b', u⟩
      by_cases hb : b = b'
      · subst hb
        have hne : (b, u) ≠ (!b, v) := fun h => by
          have : b = !b := (Prod.mk.inj h).1; cases b <;> simp at this
        simp only [SimpleGraph.mem_neighborFinset, doubleDeficit_adj_same, Finset.mem_insert,
          hne, false_or, Finset.mem_map]
        exact ⟨fun h => ⟨u, h, rfl⟩,
          fun ⟨a, ha, hEq⟩ => (Prod.mk.inj hEq).2 ▸ ha⟩
      · have hb' : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
        subst hb'
        simp only [SimpleGraph.mem_neighborFinset, doubleDeficit_adj_diff G r hb,
          Finset.mem_insert, Finset.mem_map, Prod.mk.injEq, true_and]
        constructor
        · intro h; exact Or.inl h.1.symm
        · rintro (rfl | ⟨a, _, hEq⟩)
          · exact ⟨rfl, hlt⟩
          · exact (hb (Prod.mk.inj hEq).1).elim
    rw [heq, Finset.card_insert_of_notMem hnotMem, Finset.card_map]
  · simp only [hlt, ↓reduceIte, add_zero]
    rw [← (doubleDeficit G r).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree v]
    have heq : (doubleDeficit G r).neighborFinset (b, v) = (G.neighborFinset v).map embSame := by
      ext ⟨b', u⟩
      by_cases hb : b = b'
      · subst hb
        simp only [SimpleGraph.mem_neighborFinset, doubleDeficit_adj_same, Finset.mem_map]
        exact ⟨fun h => ⟨u, h, rfl⟩,
          fun ⟨a, ha, hEq⟩ => (Prod.mk.inj hEq).2 ▸ ha⟩
      · simp only [SimpleGraph.mem_neighborFinset, doubleDeficit_adj_diff G r hb, Finset.mem_map]
        exact ⟨fun h => (hlt h.2).elim, fun ⟨a, _, hEq⟩ => (hb (Prod.mk.inj hEq).1).elim⟩
    rw [heq, Finset.card_map]

lemma doubleDeficit_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hconn : G.Connected) {v₀ : V} (hv₀ : G.degree v₀ < r) :
    (doubleDeficit G r).Connected := by
  have : Nonempty (Bool × V) := ⟨(false, v₀)⟩
  have hlift : ∀ (b : Bool) {x y : V},
      G.Reachable x y → (doubleDeficit G r).Reachable (b, x) (b, y) := by
    intro b x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a m c ham _ ih =>
      have hadj : (doubleDeficit G r).Adj (b, a) (b, m) :=
        (doubleDeficit_adj_same G r b a m).mpr ham
      exact hadj.reachable.trans ih
  have hbridge : (doubleDeficit G r).Adj (false, v₀) (true, v₀) :=
    (doubleDeficit_adj_diff G r Bool.false_ne_true v₀ v₀).mpr ⟨rfl, hv₀⟩
  refine ⟨fun ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ => ?_⟩
  have h1 := hlift b₁ (hconn u₁ v₀)
  have h2 := (hlift b₂ (hconn u₂ v₀)).symm
  cases b₁ <;> cases b₂
  · exact h1.trans h2
  · exact h1.trans (hbridge.reachable.trans h2)
  · exact h1.trans (hbridge.symm.reachable.trans h2)
  · exact h1.trans h2

lemma hasBlockListEdgeColoring_of_doubleDeficit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r t k : ℕ)
    (hH : HasBlockListEdgeColoring (doubleDeficit G r) (fun _ => t) k) :
    HasBlockListEdgeColoring G (fun _ => t) k := by
  classical
  intro α L hcard
  by_cases hE_ne : ∃ e₀ : Sym2 V, e₀ ∈ G.edgeSet
  · obtain ⟨e₀, he₀⟩ := hE_ne
    let L₀ : Finset α := L e₀
    have hL₀ : k ≤ L₀.card := hcard e₀ he₀
    let LH : Sym2 (Bool × V) → Finset α := fun eh =>
      let e := Sym2.map Prod.snd eh
      if e ∈ G.edgeSet then L e else L₀
    have hLH_card : ∀ eh ∈ (doubleDeficit G r).edgeSet, k ≤ (LH eh).card := by
      intro eh _
      dsimp only [LH]
      split_ifs with he
      · exact hcard _ he
      · exact hL₀
    obtain ⟨cH, hcH_mem, hcH_prop⟩ := hH α LH hLH_card
    let embV : BlowupVert (fun _ : V => t) → BlowupVert (fun _ : Bool × V => t) :=
      fun p => ⟨(false, p.1), p.2⟩
    have hembV_inj : Function.Injective embV := fun ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h => by
      cases h; rfl
    let embE : (uniformBlowup G t).edgeSet →
        (uniformBlowup (doubleDeficit G r) t).edgeSet := fun e =>
      ⟨Sym2.map embV e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ p q => exact he⟩
    have hembE_inj : Function.Injective embE := fun e₁ e₂ h =>
      Subtype.ext (Sym2.map.injective hembV_inj (congrArg Subtype.val h))
    let c : (uniformBlowup G t).edgeSet → α := fun e => cH (embE e)
    refine ⟨c, ?_, ?_⟩
    · intro e
      have hm := hcH_mem (embE e)
      have hproj : Sym2.map Prod.snd
          (Sym2.map Sigma.fst ((embE e : (uniformBlowup (doubleDeficit G r) t).edgeSet).1)) =
          Sym2.map Sigma.fst e.1 := by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ p q => rfl
      dsimp only [LH] at hm
      rw [hproj] at hm
      have heG : Sym2.map Sigma.fst e.1 ∈ G.edgeSet :=
        @map_fst_mem_edgeSet V G (fun _ => t) e.1 e.2
      simpa [c, heG] using hm
    · intro e₁ e₂ hne w hw₁ hw₂ hEq
      have hw₁' : embV w ∈ (embE e₁).1 := Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩
      have hw₂' : embV w ∈ (embE e₂).1 := Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩
      exact hcH_prop (fun h => hne (hembE_inj h)) (embV w) hw₁' hw₂' hEq
  · have hemp_b : ∀ e : (uniformBlowup G t).edgeSet, False := by
      intro e
      exact hE_ne ⟨Sym2.map Sigma.fst e.1, @map_fst_mem_edgeSet V G (fun _ => t) e.1 e.2⟩
    exact ⟨fun e => (hemp_b e).elim, fun e => (hemp_b e).elim, fun e₁ => (hemp_b e₁).elim⟩

/-- **Connected Irregular Extension of Theorem 2**: if `G` is any connected finite simple graph with
`∀ v, G.degree v ≤ r` (`r ≥ 1`) and at least one vertex of degree `< r` (regardless of the parity
of `|V|`), then `Even t ∨ r ≤ t * Nat.gcd r 2` (`t ≥ 1`) guarantees
`HasBlockListEdgeColoring G (fun _ => t) (r * t)`. -/
theorem irregular_connected_blowup_hasBlockListEdgeColoring.{u}
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t)
    (hdeg_le : ∀ v : V, G.degree v ≤ r)
    (hirreg : ∃ v₀ : V, G.degree v₀ < r)
    (hthresh : Even t ∨ r ≤ t * Nat.gcd r 2) :
    HasBlockListEdgeColoring G (fun _ => t) (r * t) := by
  classical
  -- Induction on the maximum vertex degree deficit `defBound ≥ r - H.degree v`
  have go : ∀ (defBound : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected →
      (∀ v : W, H.degree v ≤ r) →
      (∃ v₀ : W, H.degree v₀ < r) →
      (∀ v : W, r - H.degree v ≤ defBound) →
      HasBlockListEdgeColoring H (fun _ => t) (r * t) := by
    intro defBound
    induction defBound with
    | zero =>
      intro W _ _ H _ _ _ ⟨v₀, hv₀⟩ hdef
      have := hdef v₀
      omega
    | succ d ih =>
      intro W _ _ H _ hconnH hdegH ⟨v₀, hv₀⟩ hdef
      let H' := doubleDeficit H r
      have hconn' : H'.Connected := doubleDeficit_connected H hconnH hv₀
      have heven' : Even (Fintype.card (Bool × W)) := by
        rw [Fintype.card_prod, Fintype.card_bool]
        exact ⟨Fintype.card W, by ring⟩
      have hdeg' : ∀ p : Bool × W, H'.degree p ≤ r := by
        intro p
        rw [doubleDeficit_degree]
        have := hdegH p.2
        split_ifs <;> omega
      have hdef' : ∀ p : Bool × W, r - H'.degree p ≤ d := by
        intro p
        rw [doubleDeficit_degree]
        have hd := hdef p.2
        have hle := hdegH p.2
        split_ifs with hlt <;> omega
      have hlist' : HasBlockListEdgeColoring H' (fun _ => t) (r * t) := by
        by_cases hreg' : ∀ p : Bool × W, H'.degree p = r
        · exact regular_blowup_positive_hasBlockListEdgeColoring H' hconn' heven'
            hr_pos ht_pos hreg' hthresh
        · push Not at hreg'
          obtain ⟨p₀, hp₀_ne⟩ := hreg'
          have hp₀_lt : H'.degree p₀ < r := lt_of_le_of_ne (hdeg' p₀) hp₀_ne
          exact ih H' hconn' hdeg' ⟨p₀, hp₀_lt⟩ hdef'
      exact hasBlockListEdgeColoring_of_doubleDeficit H r t (r * t) hlist'
  exact go r G hconn hdeg_le hirreg (fun v => Nat.sub_le r _)

theorem irregular_connected_blowup_hasPrescribedBaseTotalExtension.{u}
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {r t : ℕ} (hr_pos : 0 < r) (ht_pos : 0 < t)
    (hdeg_le : ∀ v : V, G.degree v ≤ r)
    (hirreg : ∃ v₀ : V, G.degree v₀ < r)
    (hthresh : Even t ∨ r ≤ t * Nat.gcd r 2) :
    HasPrescribedBaseTotalExtension G (fun _ => t) (r * t + 2) :=
  hasPrescribedBaseTotalExtension_of_hasBlockListEdgeColoring G (fun _ => t) (r * t)
    (irregular_connected_blowup_hasBlockListEdgeColoring G hconn hr_pos ht_pos
      hdeg_le hirreg hthresh)

end IrregularConnectedExtension


theorem truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved_aux :
    Claim.truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved := by
  intro h
  obtain ⟨_, _, hconn, hreg, _, hM', hno_fac⟩ :=
    truszczynski_five_regular_three_blowup_counterexample
  exact hno_fac
    (h (Bool × Fin (lobeSize 5)) (twoLobeGraph 5) 5 3 (by decide) (by decide) hconn hreg hM')

end TruthMines.Results.TotalColoringIndependentBlowups
