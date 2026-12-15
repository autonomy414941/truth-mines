module

public import TruthMines.CircleFillingArea.Rectangles
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Integral fillings by short quadrangles

The only size constraint on each quadrangle is an upper bound on the four
edge lengths. The boundary equality records integral signed multiplicities.
In particular we do not divide the boundary by the degree of a cover.
-/

@[expose] public noncomputable section

open Finset

namespace TruthMines.CircleFillingArea.Rectangles

variable {X : Type*}

structure Quad (X : Type*) where
  a : X
  b : X
  c : X
  d : X

def Quad.rim (q : Quad X) : Chain X :=
  edge q.a q.b + edge q.b q.c - edge q.d q.c - edge q.a q.d

def Quad.reverse (q : Quad X) : Quad X := ⟨q.a, q.d, q.c, q.b⟩

lemma Quad.rim_reverse (q : Quad X) : q.reverse.rim = -q.rim := by
  simp only [rim, reverse]
  abel

def path (p : ℕ → X) (n : ℕ) : Chain X := ∑ i ∈ range n, edge (p i) (p (i+1))

variable [PseudoMetricSpace X]

def Quad.short (q : Quad X) (δ : ℝ) : Prop :=
  dist q.a q.b ≤ δ ∧ dist q.b q.c ≤ δ ∧ dist q.d q.c ≤ δ ∧ dist q.a q.d ≤ δ

/-- A filling by `N` quadrangles, each charged the full `δ²` even if one of
its edges is short or collapsed. -/
def Fills (δ : ℝ) (z : Chain X) (r : ℝ) : Prop :=
  ∃ (N : ℕ) (Q : Fin N → Quad X), (∀ i, (Q i).short δ) ∧ (∑ i, (Q i).rim) = z ∧ N * δ ^ 2 ≤ r

namespace Fills

variable {δ r s : ℝ} {z z' : Chain X}

theorem of_family {I : Type*} [Fintype I] (Q : I → Quad X)
    (hq : ∀ i, (Q i).short δ) (hz : (∑ i, (Q i).rim) = z)
    (hc : Fintype.card I * δ ^ 2 ≤ r) : Fills δ z r := by
  let e := (Fintype.equivFin I).symm
  exact ⟨_, Q ∘ e, fun i ↦ hq _, (Equiv.sum_comp e (fun i ↦ (Q i).rim)).trans hz, hc⟩

lemma one {q : Quad X} (h : q.short δ) : Fills δ q.rim (δ ^ 2) :=
  of_family (fun _ : Unit ↦ q) (fun _ ↦ h) (by simp) (by simp)

lemma zero : Fills δ (0 : Chain X) 0 :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, by simp⟩

lemma add (h : Fills δ z r) (k : Fills δ z' s) : Fills δ (z + z') (r + s) := by
  obtain ⟨m, P, hp, rfl, hm⟩ := h
  obtain ⟨n, Q, hq, rfl, hn⟩ := k
  refine of_family (Sum.elim P Q) ?_ ?_ ?_
  · rintro (i | j)
    · exact hp _
    · exact hq _
  · simp [Fintype.sum_sum_type]
  · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, add_mul]
    exact add_le_add hm hn

lemma neg (h : Fills δ z r) : Fills δ (-z) r := by
  obtain ⟨m, P, hp, rfl, hm⟩ := h
  refine ⟨m, fun i ↦ (P i).reverse, ?_, ?_, hm⟩
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp i
    exact ⟨h₄, h₃, h₂, h₁⟩
  · simp [Quad.rim_reverse]

lemma sub (h : Fills δ z r) (k : Fills δ z' s) : Fills δ (z - z') (r + s) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mono (h : Fills δ z r) (h' : r ≤ s) : Fills δ z s := by
  obtain ⟨m, P, hp, hz, hm⟩ := h
  exact ⟨m, P, hp, hz, hm.trans h'⟩

lemma sum {I : Type*} (S : Finset I) (f : I → Chain X) (c : I → ℝ)
    (h : ∀ i ∈ S, Fills δ (f i) (c i)) : Fills δ (∑ i ∈ S, f i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero : Fills δ (0 : Chain X) 0)
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma grid (f : ℕ → ℕ → X) (m n : ℕ)
    (hx : ∀ i < m, ∀ j ≤ n, dist (f i j) (f (i+1) j) ≤ δ)
    (hy : ∀ i ≤ m, ∀ j < n, dist (f i j) (f i (j+1)) ≤ δ) :
    Fills δ (path (fun i ↦ f i 0) m + path (f m) n -
      path (fun i ↦ f i n) m - path (f 0) n) (m * (n : ℝ) * δ ^ 2) := by
  let q (i j : ℕ) : Quad X := ⟨f i j, f (i+1) j, f (i+1) (j+1), f i (j+1)⟩
  have h (i j : ℕ) (hi : i < m) (hj : j < n) : (q i j).short δ :=
    ⟨hx i hi j hj.le, hy _ hi _ hj, hx _ hi _ hj, hy _ hi.le _ hj⟩
  have hs := sum (range m) (fun i ↦ ∑ j ∈ range n, (q i j).rim)
    (fun _ ↦ ∑ _j ∈ range n, δ ^ 2) fun i hi ↦
      sum _ _ _ fun j hj ↦ one (h i j (mem_range.mp hi) (mem_range.mp hj))
  let a (i j : ℕ) := edge (f i j) (f (i+1) j)
  let b (j i : ℕ) := edge (f i j) (f i (j+1))
  have he (i j : ℕ) :
      (q i j).rim = (b j (i+1) - b j i) - (a i (j+1) - a i j) := by
    unfold q Quad.rim a b
    abel
  simp_rw [he, sum_sub_distrib (f := fun j ↦ b j (_ + 1) - b j _)] at hs
  rw [sum_sub_distrib, sum_comm] at hs
  simp_rw [sum_range_sub] at hs
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  unfold path
  convert hs using 1
  · unfold a b
    abel
  · ring

lemma fan (p : ℕ → X) (n : ℕ)
    (ha : ∀ i ≤ n, dist (p 0) (p i) ≤ δ)
    (hb : ∀ i < n, dist (p i) (p (i+1)) ≤ δ) :
    Fills δ (path p n - edge (p 0) (p n)) (n * δ ^ 2) := by
  let q (i : ℕ) : Quad X := ⟨p 0, p i, p (i+1), p 0⟩
  have h (i : ℕ) (hi : i < n) : (q i).short δ :=
    ⟨ha i hi.le, hb _ hi, ha _ hi, ha 0 (Nat.zero_le n)⟩
  have hs := sum (range n) (fun i ↦ (q i).rim) (fun _ ↦ δ ^ 2)
    fun i hi ↦ one (h i (mem_range.mp hi))
  have he (i : ℕ) :
      (q i).rim = edge (p i) (p (i+1)) - (edge (p 0) (p (i+1)) - edge (p 0) (p i)) := by
    unfold q Quad.rim
    rw [edge_self]
    abel
  simp_rw [he] at hs
  simpa only [path, sum_sub_distrib (f := fun i ↦ edge (p i) (p (i+1))),
    sum_range_sub (fun i ↦ edge (p 0) (p i)), edge_self, sub_zero, sum_const, card_range,
    nsmul_eq_mul] using hs

end Fills

end TruthMines.CircleFillingArea.Rectangles
