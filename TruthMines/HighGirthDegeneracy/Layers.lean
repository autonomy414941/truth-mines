module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Disjoint predecessor sets in an ordered graph of large girth
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.HighGirthDegeneracy

variable {V : Type*}

/-- The order need only be strict along the arcs. -/
structure OrderData (V : Type*) where
  time : V → ℕ
  pred : V → Finset V
  earlier : ∀ {x y}, y ∈ pred x → time y < time x

namespace OrderData

variable (A : OrderData V)

/-- Endpoints of decreasing walks of exactly the specified length. -/
def layer : ℕ → V → Finset V
  | 0, x => {x}
  | n+1, x => (A.pred x).biUnion (layer n)

theorem mem_step {x z : V} {n : ℕ} :
    z ∈ A.layer (n+1) x ↔ ∃ y ∈ A.pred x, z ∈ A.layer n y := by
  simp [layer]

theorem layer_card {d : ℕ} (limit : ∀ x, #(A.pred x) ≤ d) (n : ℕ) (x : V) :
    #(A.layer n x) ≤ d^n := by
  induction n generalizing x with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer, pow_succ']
    refine card_biUnion_le.trans ?_
    have t := sum_le_card_nsmul (A.pred x) (fun y => #(A.layer n y)) (d^n) (fun y _ => ih y)
    exact t.trans (by simpa using Nat.mul_le_mul_right (d^n) (limit x))

/-- Different first steps from the same vertex cannot merge within the depth bound. -/
def Branches (depth : ℕ) : Prop :=
  ∀ ⦃x y y' z : V⦄, y ∈ A.pred x → y' ∈ A.pred x →
    ∀ ⦃i j⦄, i < depth → j < depth → z ∈ A.layer i y → z ∈ A.layer j y' → y = y'

theorem Branches.common {depth : ℕ} {B : OrderData V} (sep : B.Branches depth)
    {h i j : ℕ} {x u u' z : V}
    (hu : u ∈ B.layer h x) (hu' : u' ∈ B.layer h x)
    (hi : h + i ≤ depth) (hj : h + j ≤ depth)
    (hz : z ∈ B.layer i u) (hz' : z ∈ B.layer j u') : u = u' := by
  have join : ∀ {a b : ℕ} {v w : V}, w ∈ B.layer a v → z ∈ B.layer b w →
      z ∈ B.layer (a+b) v := by
    intro a b v w hw hzw
    induction a generalizing v with
    | zero =>
      simp [layer] at hw
      subst v
      simpa using hzw
    | succ a ih =>
      obtain ⟨y, hy, hw'⟩ := B.mem_step.mp hw
      rw [Nat.succ_add]
      exact B.mem_step.mpr ⟨y, hy, ih hw'⟩
  induction h generalizing x with
  | zero =>
    simp [layer] at hu hu'
    exact hu.trans hu'.symm
  | succ h ih =>
    obtain ⟨y, hy, hu⟩ := B.mem_step.mp hu
    obtain ⟨y', hy', hu'⟩ := B.mem_step.mp hu'
    have eq := sep hy hy' (i := h+i) (j := h+j) (by omega) (by omega)
      (join hu hz) (join hu' hz')
    subst y'
    exact ih hu hu' (by omega) (by omega)

open SimpleGraph

theorem layer_path {G : SimpleGraph V} (adj : ∀ {x y}, y ∈ A.pred x → G.Adj x y)
    {x z : V} {n : ℕ} (hz : z ∈ A.layer n x) :
    ∃ p : G.Walk x z, p.IsPath ∧ p.length = n ∧ ∀ v ∈ p.support, A.time v ≤ A.time x := by
  induction n generalizing x with
  | zero =>
    simp [layer] at hz
    subst z
    exact ⟨.nil, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hz⟩ := A.mem_step.mp hz
    obtain ⟨p, hp, hn, ht⟩ := ih hz
    have low := A.earlier hy
    refine ⟨.cons (adj hy) p, hp.cons (fun h => (ht _ h).not_gt low), by simp [hn], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · exact (ht v hv).trans low.le

theorem branches_of_girth {G : SimpleGraph V} {depth : ℕ}
    (adj : ∀ {x y}, y ∈ A.pred x → G.Adj x y)
    (long : ∀ v (p : G.Walk v v), p.IsCycle → 2 * depth < p.length) :
    A.Branches depth := by
  intro x y y' z hy hy' i j hi hj hz hz'
  obtain ⟨p, hp, hlen, ht⟩ := A.layer_path adj hz
  obtain ⟨q, hq, hlen', ht'⟩ := A.layer_path adj hz'
  have p' : (Walk.cons (adj hy) p).IsPath :=
    hp.cons (fun h => (ht _ h).not_gt (A.earlier hy))
  have q' : (Walk.cons (adj hy') q).IsPath :=
    hq.cons (fun h => (ht' _ h).not_gt (A.earlier hy'))
  by_contra hne
  obtain ⟨w, _, _, c, hc, bound⟩ :=
    p'.exists_isCycle_length_le_add_of_ne q' (fun e => hne (Walk.cons.inj e).1)
  simp only [Walk.length_cons, hlen, hlen'] at bound
  have := long w c hc
  omega

end OrderData

end TruthMines.HighGirthDegeneracy
