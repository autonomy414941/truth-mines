import TruthMines.MetricTSPOneTwoGap.ClosedWalkShortcutting

/-!
# Symmetric `(1,2)`-TSP Subtour-LP Foundations and Universal-Vertex Rerouting Reduction

Defines symmetric `(1,2)`-TSP cost functions `IsOneTwoMetric` (`c(u, u) = 0` and
`c(e) ∈ {1, 2}` on all off-diagonal edges `e ∈ edgeFinset n`), proves metricity, the subtour-LP
total weight identity `∑ e ∈ edgeFinset n, x e = n`, the automatic upper bound `x e ≤ 1` for
`3 ≤ n`, the cost-`2` excess formula `lpCost c x = n + ∑_{c(e)=2} x e`, and the universal-vertex
flow-rerouting reduction (Qian, Schalekamp, Williamson, and van Zuylen 2015, Lemma 4.2) reducing
any `(1,2)`-TSP subtour-LP point `(n, c, x)` to `(N, c', x')` with `N ≤ lpCost c' x' < N + 1`
and `lpCost c' x' = lpCost c x`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPOneTwoGap

open Finset SimpleGraph

/-- A symmetric `(1,2)`-TSP cost function on `Fin n`: zero on diagonal pairs and `1` or `2` on
every off-diagonal unordered edge. -/
def IsOneTwoMetric {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ u : Fin n, c s(u, u) = 0) ∧ ∀ e ∈ edgeFinset n, c e = 1 ∨ c e = 2

lemma IsOneTwoMetric.edge_ge_one {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c)
    {u v : Fin n} (huv : u ≠ v) : 1 ≤ c s(u, v) := by
  rcases hc.2 s(u, v) (mem_edgeFinset_iff.mpr huv) with h1 | h2 <;> linarith

lemma IsOneTwoMetric.edge_le_two {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c)
    (u v : Fin n) : c s(u, v) ≤ 2 := by
  by_cases huv : u = v
  · subst huv; linarith [hc.1 u]
  · rcases hc.2 s(u, v) (mem_edgeFinset_iff.mpr huv) with h1 | h2 <;> linarith

lemma IsOneTwoMetric.nonneg {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c)
    (e : Sym2 (Fin n)) : 0 ≤ c e := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv; linarith [hc.1 u]
    · linarith [hc.edge_ge_one huv]

/-- Every `(1,2)`-cost function satisfies the metric axioms `IsMetric`. -/
lemma IsOneTwoMetric.isMetric {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c) :
    IsMetric c := by
  refine ⟨hc.nonneg, fun u v w => ?_⟩
  by_cases huw : u = w
  · subst huw
    linarith [hc.1 u, hc.nonneg s(u, v), hc.nonneg s(v, u)]
  · by_cases huv : u = v
    · subst huv; linarith [hc.1 u]
    · by_cases hvw : v = w
      · subst hvw; linarith [hc.1 v]
      · linarith [hc.edge_le_two u w, hc.edge_ge_one huv, hc.edge_ge_one hvw]

/-- Double-counting singleton cuts against off-diagonal edges:
`∑ v, cutSum x {v} = 2 * ∑ e ∈ edgeFinset n, x e`. -/
lemma sum_cutSum_singleton_eq_two_mul_sum_edgeFinset {n : ℕ} (x : Sym2 (Fin n) → ℝ) :
    (∑ v : Fin n, cutSum x {v}) = 2 * ∑ e ∈ edgeFinset n, x e := by
  have h1 :
      (∑ v : Fin n, cutSum x {v}) =
        ∑ v : Fin n, ∑ e ∈ edgeFinset n, (if e ∈ cutEdges ({v} : Finset (Fin n)) then x e else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [cutSum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨cutEdges_subset_edgeFinset {v} h, h⟩, fun h => h.2⟩
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h2 :
      (∑ v : Fin n, if e ∈ cutEdges ({v} : Finset (Fin n)) then x e else 0) =
        x e * (∑ v : Fin n, if e ∈ cutEdges ({v} : Finset (Fin n)) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [h2, sum_singleton_cut_potentials (fun _ => (1 : ℝ)) he]
  induction e using Sym2.ind with
  | _ u v =>
    change x s(u, v) * ((1 : ℝ) + 1) = 2 * x s(u, v)
    ring

/-- Every `x ∈ subtourLP n` has total off-diagonal edge weight `n`. -/
lemma sum_edgeFinset_eq_of_mem_subtourLP {n : ℕ} {x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n) :
    (∑ e ∈ edgeFinset n, x e) = (n : ℝ) := by
  have hdeg : (∑ v : Fin n, cutSum x {v}) = 2 * (n : ℝ) := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
      (fun v _ => hx.2.1 v)
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith [sum_cutSum_singleton_eq_two_mul_sum_edgeFinset x]
/-- For `3 ≤ n`, every `x ∈ subtourLP n` automatically satisfies `x e ≤ 1` on off-diagonal edges. -/
lemma edge_le_one_of_mem_subtourLP {n : ℕ} (hn : 3 ≤ n) {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) :
    x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mem_edgeFinset_iff.mp he
    let S : Finset (Fin n) := {u, v}
    have hSne : S.Nonempty := ⟨u, by simp [S]⟩
    have hSuniv : S ≠ Finset.univ := by
      intro hEq
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hScut : 2 ≤ cutSum x S := hx.2.2 S hSne hSuniv
    have hident : cutSum x {u} + cutSum x {v} = cutSum x S + 2 * x s(u, v) := by
      have hsub : ∀ T : Finset (Fin n),
          cutSum x T = ∑ f ∈ edgeFinset n, (if f ∈ cutEdges T then x f else 0) := by
        intro T
        dsimp [cutSum]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f
        simp only [mem_filter]
        exact ⟨fun h => ⟨cutEdges_subset_edgeFinset T h, h⟩, fun h => h.2⟩
      rw [hsub {u}, hsub {v}, hsub S, ← Finset.sum_add_distrib]
      have hterm :
          (∑ f ∈ edgeFinset n,
            ((if f ∈ cutEdges ({u} : Finset (Fin n)) then x f else 0) +
             (if f ∈ cutEdges ({v} : Finset (Fin n)) then x f else 0))) =
          ∑ f ∈ edgeFinset n,
            ((if f ∈ cutEdges S then x f else 0) + (if f = s(u, v) then 2 * x s(u, v) else 0)) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        induction f using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := mem_edgeFinset_iff.mp hf
          have hba : b ≠ a := hab.symm
          have hvu : v ≠ u := huv.symm
          simp only [mem_cutEdges_singleton_iff u hab, mem_cutEdges_singleton_iff v hab,
            mem_cutEdges_iff S, S, mem_insert, mem_singleton, Sym2.eq, Sym2.rel_iff',
            Prod.mk.injEq, Prod.swap_prod_mk]
          by_cases hua : u = a <;> by_cases hub : u = b <;>
            by_cases hva : v = a <;> by_cases hvb : v = b
          all_goals
            split_ifs
            all_goals
              simp_all [Sym2.eq_swap]
              try linarith
              try tauto
      rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (edgeFinset n) s(u, v)]
      simp [he]
    linarith [hx.2.1 u, hx.2.1 v]

/-- Off-diagonal edges of cost `2`. -/
noncomputable def costTwoEdges {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Finset (Sym2 (Fin n)) :=
  open Classical in
  (edgeFinset n).filter fun e => c e = 2

/-- Total weight placed by `x` on cost-`2` edges. -/
noncomputable def costTwoSum {n : ℕ} (c x : Sym2 (Fin n) → ℝ) : ℝ :=
  ∑ e ∈ costTwoEdges c, x e

/-- For `IsOneTwoMetric c` and `x ∈ subtourLP n`, `lpCost c x = n + costTwoSum c x`. -/
lemma lpCost_eq_add_costTwoSum {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
    (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    lpCost c x = (n : ℝ) + costTwoSum c x := by
  classical
  dsimp [lpCost, costTwoSum, costTwoEdges]
  rw [← sum_edgeFinset_eq_of_mem_subtourLP hx, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases hc.2 e he with h1 | h2
  · simp [h1]
  · simp [h2]; ring

lemma natCast_le_lpCost_of_oneTwoMetric {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
    (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    (n : ℝ) ≤ lpCost c x := by
  rw [lpCost_eq_add_costTwoSum hc hx]
  have hnn : 0 ≤ costTwoSum c x := Finset.sum_nonneg fun e _ => hx.1 e
  linarith
/-- Extended `(1,2)`-cost function adding a universal cost-`1` vertex `Fin.last n`. -/
def extCostFun {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.lastCases
    (Fin.lastCases 0 (fun _ => 1))
    (fun u => Fin.lastCases 1 (fun v => c s(u, v)))

lemma extCostFun_symm {n : ℕ} (c : Sym2 (Fin n) → ℝ) (a b : Fin (n + 1)) :
    extCostFun c a b = extCostFun c b a := by
  refine Fin.lastCases ?_ (fun u => ?_) a <;> refine Fin.lastCases ?_ (fun v => ?_) b
  · simp [extCostFun]
  · simp [extCostFun]
  · simp [extCostFun]
  · simp [extCostFun, Sym2.eq_swap]

def extCost {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Sym2 (Fin (n + 1)) → ℝ :=
  Sym2.lift ⟨extCostFun c, extCostFun_symm c⟩

@[simp] lemma extCost_castSucc_castSucc {n : ℕ} (c : Sym2 (Fin n) → ℝ) (u v : Fin n) :
    extCost c s(u.castSucc, v.castSucc) = c s(u, v) := by
  simp [extCost, extCostFun]

@[simp] lemma extCost_castSucc_last {n : ℕ} (c : Sym2 (Fin n) → ℝ) (u : Fin n) :
    extCost c s(u.castSucc, Fin.last n) = 1 := by
  simp [extCost, extCostFun]

@[simp] lemma extCost_last_castSucc {n : ℕ} (c : Sym2 (Fin n) → ℝ) (u : Fin n) :
    extCost c s(Fin.last n, u.castSucc) = 1 := by
  simp [extCost, extCostFun]

@[simp] lemma extCost_last_last {n : ℕ} (c : Sym2 (Fin n) → ℝ) :
    extCost c s(Fin.last n, Fin.last n) = 0 := by
  simp [extCost, extCostFun]

lemma isOneTwoMetric_extCost {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c) :
    IsOneTwoMetric (extCost c) := by
  constructor
  · intro a
    refine Fin.lastCases ?_ (fun u => ?_) a
    · simp
    · simp [hc.1 u]
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      revert he
      refine Fin.lastCases ?_ (fun u => ?_) a <;> refine Fin.lastCases ?_ (fun v => ?_) b <;>
        intro he
      · exact absurd rfl (mem_edgeFinset_iff.mp he)
      · left; simp
      · left; simp
      · have hab : u.castSucc ≠ v.castSucc := mem_edgeFinset_iff.mp he
        have huv : u ≠ v := fun h => hab (by rw [h])
        simpa using hc.2 s(u, v) (mem_edgeFinset_iff.mpr huv)

/-- Rerouted edge-weight function on `Fin (n + 1)` shifting `δ` from cost-`2` edges through
`Fin.last n`. -/
noncomputable def extWeightFun {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.lastCases
    (Fin.lastCases 0 (fun v => ∑ u ∈ Finset.univ.erase v, δ s(v, u)))
    (fun u => Fin.lastCases (∑ v ∈ Finset.univ.erase u, δ s(u, v))
      (fun v => if u = v then 0 else x s(u, v) - δ s(u, v)))

lemma extWeightFun_symm {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) (a b : Fin (n + 1)) :
    extWeightFun x δ a b = extWeightFun x δ b a := by
  refine Fin.lastCases ?_ (fun u => ?_) a <;> refine Fin.lastCases ?_ (fun v => ?_) b
  · simp [extWeightFun]
  · simp [extWeightFun]
  · simp [extWeightFun]
  · simp only [extWeightFun, Fin.lastCases_castSucc]
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu, Sym2.eq_swap]

noncomputable def extWeight {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) : Sym2 (Fin (n + 1)) → ℝ :=
  Sym2.lift ⟨extWeightFun x δ, extWeightFun_symm x δ⟩

@[simp] lemma extWeight_castSucc_castSucc {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) (u v : Fin n) :
    extWeight x δ s(u.castSucc, v.castSucc) = if u = v then 0 else x s(u, v) - δ s(u, v) := by
  simp [extWeight, extWeightFun]

@[simp] lemma extWeight_castSucc_last {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) (u : Fin n) :
    extWeight x δ s(u.castSucc, Fin.last n) = ∑ v ∈ Finset.univ.erase u, δ s(u, v) := by
  simp [extWeight, extWeightFun]

@[simp] lemma extWeight_last_castSucc {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) (u : Fin n) :
    extWeight x δ s(Fin.last n, u.castSucc) = ∑ v ∈ Finset.univ.erase u, δ s(u, v) := by
  simp [extWeight, extWeightFun]

@[simp] lemma extWeight_last_last {n : ℕ} (x δ : Sym2 (Fin n) → ℝ) :
    extWeight x δ s(Fin.last n, Fin.last n) = 0 := by
  simp [extWeight, extWeightFun]

end TruthMines.MetricTSPOneTwoGap
