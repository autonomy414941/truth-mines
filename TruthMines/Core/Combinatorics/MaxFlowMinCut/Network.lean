/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacitated Flow Networks, Cuts, Residual Graphs, and Augmenting Paths

This module lays the foundation for the Ford–Fulkerson theory of network flows on finite
directed capacitated networks, following A. Schrijver, *Combinatorial Optimization: Polyhedra
and Efficiency* (Springer, 2003, Chapter 10, §10.1–§10.3).

## Main definitions

* `FlowNetwork V`: a directed capacitated network on a vertex type `V` with nonnegative real
  capacities `cap : V → V → ℝ` and distinct `source` and `sink`.
* `Flow N`: a feasible `s`-`t` flow on `N`, satisfying `0 ≤ val u v ≤ cap u v` and flow
  conservation `∑ u, val u v = ∑ w, val v w` at every internal vertex `v ∉ {s, t}`.
* `Flow.value`: the net flow leaving the source `∑ v, val s v - ∑ u, val u s`.
* `STCut N`: an `s`-`t` cut given by a finite vertex set `S` containing `source` and excluding
  `sink`, with `STCut.capacity = ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v`.
* `resCap`, `resEdge`, `ReachIn`, `HasAugmentingPath`, `AugmentingPath`, `augment`:
  residual capacity `(cap u v - f u v) + f v u` (supporting antiparallel arcs uniformly),
  bounded-length reachability in the residual network, simple augmenting paths, and flow
  augmentation preserving feasibility and integrality.

## Main theorems

* `flowValue_eq_cut_netFlow`: for every feasible flow `f` and every `s`-`t` cut `C`,
  `f.value = ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, (f.val u v - f.val v u)`.
* `flowValue_le_cutCapacity`: weak duality (`f.value ≤ C.capacity`).
* `flowValue_eq_cutCapacity_iff`: complementary slackness characterization of tight flow-cut pairs.
* `exists_cut_eq_of_not_hasAugmentingPath`: if `f` has no residual `s`-`t` path, then the
  reachable set from `source` defines an `s`-`t` cut whose capacity equals `f.value`.
* `isMaximum_iff_not_hasAugmentingPath` and `isMaximum_iff_exists_cut_eq`: the Ford–Fulkerson
  augmenting-path optimality characterization (Schrijver 2003, Chapter 10, §10.2).

## References

* L. R. Ford, Jr. and D. R. Fulkerson, *Maximal flow through a network*, Canad. J. Math. 8
  (1956), 399–404.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 10 (§10.1–§10.3).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.MaxFlowMinCut

open scoped BigOperators

/-! ### Flow Networks, Flows, and Cuts -/

/-- A directed capacitated network on a vertex type `V` with nonnegative real arc capacities and
distinct `source` and `sink` vertices (Schrijver 2003, §10.1). -/
structure FlowNetwork (V : Type*) where
  /-- Capacity of the directed arc `(u, v)`. -/
  cap : V → V → ℝ
  /-- All capacities are nonnegative. -/
  cap_nonneg : ∀ u v, 0 ≤ cap u v
  /-- The source vertex. -/
  source : V
  /-- The sink vertex. -/
  sink : V
  /-- Source and sink are distinct. -/
  source_ne_sink : source ≠ sink

namespace FlowNetwork

/-- A flow network is integral if every arc capacity is a natural number. -/
def IsIntegral {V : Type*} (N : FlowNetwork V) : Prop :=
  ∀ u v, ∃ n : ℕ, N.cap u v = (n : ℝ)

/-- Construct an integral `FlowNetwork` from `ℕ`-valued arc capacities. -/
def ofNat {V : Type*} (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) : FlowNetwork V where
  cap u v := (cap u v : ℝ)
  cap_nonneg u v := Nat.cast_nonneg (cap u v)
  source := s
  sink := t
  source_ne_sink := hst

theorem ofNat_isIntegral {V : Type*} (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    (ofNat cap s t hst).IsIntegral :=
  fun u v => ⟨cap u v, rfl⟩

end FlowNetwork

/-- A feasible `s`-`t` flow on a finite `FlowNetwork` (Schrijver 2003, §10.1). -/
structure Flow {V : Type*} [Fintype V] (N : FlowNetwork V) where
  /-- Flow value along the directed arc `(u, v)`. -/
  val : V → V → ℝ
  /-- Flow values are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ val u v
  /-- Flow values do not exceed arc capacities. -/
  le_cap : ∀ u v, val u v ≤ N.cap u v
  /-- Flow conservation at every vertex other than `source` and `sink`. -/
  conservation : ∀ v, v ≠ N.source → v ≠ N.sink → ∑ u, val u v = ∑ w, val v w

namespace Flow

variable {V : Type*} [Fintype V] {N : FlowNetwork V}

@[ext]
theorem ext {f g : Flow N} (h : ∀ u v, f.val u v = g.val u v) : f = g := by
  cases f; cases g; congr; funext u v; exact h u v

theorem zero_conservation (N : FlowNetwork V) :
    ∀ v, v ≠ N.source → v ≠ N.sink → ∑ _u : V, (0 : ℝ) = ∑ _w : V, (0 : ℝ) := by
  intro _ _ _; simp

/-- The identically zero flow on `N`. -/
def zero (N : FlowNetwork V) : Flow N where
  val _ _ := 0
  nonneg _ _ := le_rfl
  le_cap u v := N.cap_nonneg u v
  conservation := zero_conservation N

/-- A flow is integral if every arc carries a nonnegative integer amount of flow. -/
def IsIntegral (f : Flow N) : Prop :=
  ∀ u v, ∃ n : ℕ, f.val u v = (n : ℝ)

theorem zero_isIntegral (N : FlowNetwork V) : (Flow.zero N).IsIntegral :=
  fun _ _ => ⟨0, by simp [Flow.zero]⟩

theorem isIntegral_iff_exists_int (f : Flow N) :
    f.IsIntegral ↔ ∀ u v, ∃ z : ℤ, f.val u v = (z : ℝ) := by
  constructor
  · intro h u v
    rcases h u v with ⟨n, hn⟩
    exact ⟨(n : ℤ), by simpa using hn⟩
  · intro h u v
    rcases h u v with ⟨z, hz⟩
    have hz0 : (0 : ℤ) ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := hz ▸ f.nonneg u v
      exact_mod_cast this
    exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩

/-- The value of a flow `f`, defined as the net flow leaving `N.source`. -/
def value (f : Flow N) : ℝ :=
  ∑ v, f.val N.source v - ∑ u, f.val u N.source

theorem zero_value (N : FlowNetwork V) : (Flow.zero N).value = 0 := by
  simp [Flow.value, Flow.zero]

/-- A flow is maximum if no feasible flow on `N` has strictly larger value. -/
def IsMaximum (f : Flow N) : Prop :=
  ∀ g : Flow N, g.value ≤ f.value

end Flow

/-- An `s`-`t` cut in `N`: a finite vertex set `S` containing `source` and not containing `sink`. -/
structure STCut {V : Type*} (N : FlowNetwork V) where
  /-- The source side of the cut. -/
  S : Finset V
  /-- The source belongs to `S`. -/
  source_mem : N.source ∈ S
  /-- The sink does not belong to `S`. -/
  sink_not_mem : N.sink ∉ S

namespace STCut

variable {V : Type*} {N : FlowNetwork V}

theorem sink_not_mem_singleton [DecidableEq V] (N : FlowNetwork V) :
    N.sink ∉ ({N.source} : Finset V) := by
  simp [N.source_ne_sink.symm]

/-- The trivial cut `{N.source}`. -/
def sourceSingleton [DecidableEq V] (N : FlowNetwork V) : STCut N where
  S := {N.source}
  source_mem := Finset.mem_singleton_self N.source
  sink_not_mem := sink_not_mem_singleton N

theorem source_mem_complSink [Fintype V] [DecidableEq V] (N : FlowNetwork V) :
    N.source ∈ ({N.sink} : Finset V)ᶜ := by
  simp [N.source_ne_sink]

theorem sink_not_mem_complSink [Fintype V] [DecidableEq V] (N : FlowNetwork V) :
    N.sink ∉ ({N.sink} : Finset V)ᶜ := by
  simp

/-- The trivial cut `{N.sink}ᶜ`. -/
def complSink [Fintype V] [DecidableEq V] (N : FlowNetwork V) : STCut N where
  S := ({N.sink} : Finset V)ᶜ
  source_mem := source_mem_complSink N
  sink_not_mem := sink_not_mem_complSink N

/-- The capacity of an `s`-`t` cut `C`, summing capacities of arcs leaving `C.S`. -/
def capacity [Fintype V] [DecidableEq V] (C : STCut N) : ℝ :=
  ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, N.cap u v

theorem capacity_nonneg [Fintype V] [DecidableEq V] (C : STCut N) : 0 ≤ C.capacity :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => N.cap_nonneg u v

/-- A cut is minimum if no `s`-`t` cut of `N` has strictly smaller capacity. -/
def IsMinimum [Fintype V] [DecidableEq V] (C : STCut N) : Prop :=
  ∀ C' : STCut N, C.capacity ≤ C'.capacity

end STCut

/-! ### Flow-Cut Identity and Weak Duality -/

section WeakDuality

variable {V : Type*} [Fintype V] [DecidableEq V] {N : FlowNetwork V}

/-- Flow-cut identity: the value of any feasible flow equals the net flow crossing any `s`-`t`
cut `C` (Schrijver 2003, §10.1). -/
theorem flowValue_eq_cut_netFlow (f : Flow N) (C : STCut N) :
    f.value = ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, (f.val u v - f.val v u) := by
  have hcons : ∑ u ∈ C.S, (∑ v, f.val u v - ∑ v, f.val v u) = f.value := by
    rw [← Finset.add_sum_erase _ _ C.source_mem]
    have hzero : ∑ u ∈ C.S.erase N.source, (∑ v, f.val u v - ∑ v, f.val v u) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hne_s : u ≠ N.source := (Finset.mem_erase.mp hu).1
      have hne_t : u ≠ N.sink := fun h => C.sink_not_mem (h ▸ (Finset.mem_erase.mp hu).2)
      linarith [f.conservation u hne_s hne_t]
    rw [hzero, add_zero]
    rfl
  rw [← hcons]
  have hsplit : ∀ u ∈ C.S,
      (∑ v, f.val u v - ∑ v, f.val v u) =
      ∑ v ∈ C.S, (f.val u v - f.val v u) + ∑ v ∈ C.Sᶜ, (f.val u v - f.val v u) := by
    intro u _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl C.S]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hint : ∑ u ∈ C.S, ∑ v ∈ C.S, (f.val u v - f.val v u) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := C.S) (t := C.S) (f := fun u v => f.val v u), sub_self]
  rw [hint, zero_add]

/-- The value of a flow equals the net flow entering the sink. -/
theorem flowValue_eq_sink_inflow (f : Flow N) :
    f.value = ∑ u, f.val u N.sink - ∑ v, f.val N.sink v := by
  have h := flowValue_eq_cut_netFlow f (STCut.complSink N)
  have hcompl : (STCut.complSink N).Sᶜ = {N.sink} := by
    simp [STCut.complSink]
  rw [h, hcompl]
  simp only [Finset.sum_singleton, STCut.complSink, Finset.sum_sub_distrib]
  have h1 : ∑ u ∈ ({N.sink} : Finset V)ᶜ, f.val u N.sink + f.val N.sink N.sink =
      ∑ u, f.val u N.sink := by
    rw [← Finset.sum_singleton (f := fun u => f.val u N.sink) N.sink, add_comm,
      Finset.sum_add_sum_compl]
  have h2 : ∑ u ∈ ({N.sink} : Finset V)ᶜ, f.val N.sink u + f.val N.sink N.sink =
      ∑ u, f.val N.sink u := by
    rw [← Finset.sum_singleton (f := fun u => f.val N.sink u) N.sink, add_comm,
      Finset.sum_add_sum_compl]
  linarith

/-- Weak duality: the value of any feasible flow is at most the capacity of any `s`-`t` cut
(Schrijver 2003, §10.1). -/
theorem flowValue_le_cutCapacity (f : Flow N) (C : STCut N) : f.value ≤ C.capacity := by
  rw [flowValue_eq_cut_netFlow f C, STCut.capacity]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  linarith [f.le_cap u v, f.nonneg v u]

theorem isMaximum_of_eq_cutCapacity {f : Flow N} {C : STCut N} (h : f.value = C.capacity) :
    f.IsMaximum :=
  fun g => h ▸ flowValue_le_cutCapacity g C

theorem isMinimum_of_eq_flowValue {f : Flow N} {C : STCut N} (h : f.value = C.capacity) :
    C.IsMinimum :=
  fun C' => h ▸ flowValue_le_cutCapacity f C'

/-- Complementary slackness: a flow `f` achieves the capacity of an `s`-`t` cut `C` if and only
if every forward arc across `C` is saturated and every backward arc across `C` carries zero flow. -/
theorem flowValue_eq_cutCapacity_iff (f : Flow N) (C : STCut N) :
    f.value = C.capacity ↔
      ∀ u ∈ C.S, ∀ v ∈ C.Sᶜ, f.val u v = N.cap u v ∧ f.val v u = 0 := by
  rw [flowValue_eq_cut_netFlow f C, STCut.capacity]
  have hterm : ∀ u ∈ C.S, ∀ v ∈ C.Sᶜ, 0 ≤ N.cap u v - (f.val u v - f.val v u) := by
    intro u _ v _
    linarith [f.le_cap u v, f.nonneg v u]
  constructor
  · intro heq u hu v hv
    have hdiff_zero :
        ∑ x ∈ C.S, ∑ y ∈ C.Sᶜ, (N.cap x y - (f.val x y - f.val y x)) = 0 := by
      simp_rw [Finset.sum_sub_distrib] at heq ⊢
      linarith
    have hinner : ∑ y ∈ C.Sᶜ, (N.cap u y - (f.val u y - f.val y u)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
        Finset.sum_nonneg fun y hy => hterm x hx y hy).mp hdiff_zero u hu
    have hxy : N.cap u v - (f.val u v - f.val v u) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hterm u hu y hy).mp hinner v hv
    have h1 := f.le_cap u v
    have h2 := f.nonneg v u
    constructor <;> linarith
  · intro h
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rcases h u hu v hv with ⟨h1, h2⟩
    linarith

end WeakDuality

/-! ### Residual Network and Reachability -/

section Residual

variable {V : Type*} [Fintype V] {N : FlowNetwork V}

/-- The residual capacity of the ordered pair `(u, v)` with respect to flow `f`:
forward slack `N.cap u v - f.val u v` plus backward cancelable flow `f.val v u`.
This formulation uniformly handles antiparallel arcs without requiring skew-symmetry. -/
def resCap (N : FlowNetwork V) (f : Flow N) (u v : V) : ℝ :=
  (N.cap u v - f.val u v) + f.val v u

theorem resCap_nonneg (f : Flow N) (u v : V) : 0 ≤ resCap N f u v := by
  unfold resCap
  linarith [f.le_cap u v, f.nonneg v u]

theorem resCap_eq_zero_iff (f : Flow N) (u v : V) :
    resCap N f u v = 0 ↔ f.val u v = N.cap u v ∧ f.val v u = 0 := by
  unfold resCap
  have h1 := f.le_cap u v
  have h2 := f.nonneg v u
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1', h2'⟩; linarith

/-- There is a residual arc from `u` to `v` if `resCap N f u v > 0`. -/
def resEdge (N : FlowNetwork V) (f : Flow N) (u v : V) : Prop :=
  0 < resCap N f u v

theorem not_resEdge_iff (f : Flow N) (u v : V) :
    ¬ resEdge N f u v ↔ f.val u v = N.cap u v ∧ f.val v u = 0 := by
  rw [resEdge, not_lt]
  constructor
  · intro h
    exact (resCap_eq_zero_iff f u v).mp (le_antisymm h (resCap_nonneg f u v))
  · intro h
    exact le_of_eq ((resCap_eq_zero_iff f u v).mpr h)

/-- `ReachIn E n u v` states that `v` is reachable from `u` by a directed walk of `n` edges in `E`. -/
inductive ReachIn {W : Type*} (E : W → W → Prop) : ℕ → W → W → Prop
  | refl (u : W) : ReachIn E 0 u u
  | tail {n : ℕ} {u v w : W} : ReachIn E n u v → E v w → ReachIn E (n + 1) u w

namespace ReachIn

variable {W : Type*} {E : W → W → Prop}

theorem trans {m n : ℕ} {u v w : W} (h1 : ReachIn E m u v) (h2 : ReachIn E n v w) :
    ReachIn E (m + n) u w := by
  induction h2 with
  | refl => simpa using h1
  | tail _ hxy ih =>
    rw [← Nat.add_assoc]
    exact ReachIn.tail (ih h1) hxy

theorem head {n : ℕ} {u v w : W} (huv : E u v) (hvw : ReachIn E n v w) :
    ReachIn E (n + 1) u w := by
  have h1 : ReachIn E 1 u v := ReachIn.tail (ReachIn.refl u) huv
  have h := h1.trans hvw
  rwa [Nat.add_comm] at h

theorem eq_of_zero {u v : W} (h : ReachIn E 0 u v) : u = v := by
  cases h
  rfl

/-- Extract a vertex sequence `p : Fin (n + 1) → W` realizing `ReachIn E n u v`. -/
theorem exists_walk {n : ℕ} {u v : W} (h : ReachIn E n u v) :
    ∃ p : Fin (n + 1) → W,
      p 0 = u ∧ p (Fin.last n) = v ∧ ∀ i : Fin n, E (p i.castSucc) (p i.succ) := by
  induction h with
  | refl u =>
    refine ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | @tail k u x y hkx hxy ih =>
    rcases ih with ⟨p, hp0, hplast, hpedge⟩
    refine ⟨Fin.snoc p y, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hp0]
    · simp [Fin.snoc]
    · intro i
      by_cases hi : i.val < k
      · have h1 : (i.castSucc : Fin (k + 2)) =
            (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)).castSucc := rfl
        have h2 : (i.succ : Fin (k + 2)) =
            (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin (k + 1)).castSucc := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hpedge ⟨i.val, hi⟩
      · have hik : i.val = k := by omega
        have h1 : i.castSucc = (Fin.last k).castSucc := Fin.ext hik
        have h2 : i.succ = Fin.last (k + 1) := Fin.ext (by simp [hik])
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hplast]
        exact hxy

/-- Construct `ReachIn E k (p i) (p j)` from a walk `p : Fin (n + 1) → W` when `j = i + k`. -/
theorem of_walk_add {n : ℕ} {p : Fin (n + 1) → W}
    (hp : ∀ i : Fin n, E (p i.castSucc) (p i.succ))
    {i : Fin (n + 1)} :
    ∀ {k : ℕ} {j : Fin (n + 1)}, j.val = i.val + k → ReachIn E k (p i) (p j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hji : i = j := Fin.ext (by omega)
    subst hji
    exact ReachIn.refl (p i)
  | succ k ih =>
    intro j hj
    have hprev_lt : i.val + k < n + 1 := by omega
    have hprev_lt_n : i.val + k < n := by omega
    let prev : Fin (n + 1) := ⟨i.val + k, hprev_lt⟩
    have hreach : ReachIn E k (p i) (p prev) := ih (j := prev) rfl
    have hstep := hp ⟨i.val + k, hprev_lt_n⟩
    have h1 : (⟨i.val + k, hprev_lt_n⟩ : Fin n).castSucc = prev := rfl
    have h2 : (⟨i.val + k, hprev_lt_n⟩ : Fin n).succ = j := Fin.ext (by simp; omega)
    rw [h1, h2] at hstep
    exact ReachIn.tail hreach hstep

/-- Construct `ReachIn E (j - i) (p i) (p j)` from a walk `p : Fin (n + 1) → W`. -/
theorem of_walk {n : ℕ} {p : Fin (n + 1) → W}
    (hp : ∀ i : Fin n, E (p i.castSucc) (p i.succ))
    {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    ReachIn E (j.val - i.val) (p i) (p j) :=
  of_walk_add hp (by omega)

/-- Exact bridge between bounded-length reachability `ReachIn` and Mathlib's reflexive-transitive
closure `Relation.ReflTransGen`. -/
theorem exists_iff_reflTransGen {u v : W} :
    (∃ n, ReachIn E n u v) ↔ Relation.ReflTransGen E u v := by
  constructor
  · rintro ⟨n, hn⟩
    induction hn with
    | refl _ => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact ih.tail hxy
  · intro h
    induction h with
    | refl => exact ⟨0, ReachIn.refl u⟩
    | tail _ hxy ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, ReachIn.tail hn hxy⟩

end ReachIn

/-- A feasible flow `f` has an augmenting path if `N.sink` is reachable from `N.source` in the
residual network `resEdge N f` (using Mathlib's `Relation.ReflTransGen`). -/
def HasAugmentingPath (N : FlowNetwork V) (f : Flow N) : Prop :=
  Relation.ReflTransGen (resEdge N f) N.source N.sink

/-- If `f` has no augmenting path, then the vertices reachable from `N.source` in the residual
network form an `s`-`t` cut whose capacity equals `f.value` (Schrijver 2003, Chapter 10, §10.2). -/
theorem exists_cut_eq_of_not_hasAugmentingPath [DecidableEq V] {f : Flow N}
    (hno : ¬ HasAugmentingPath N f) :
    ∃ C : STCut N, f.value = C.capacity := by
  classical
  let C : STCut N :=
    { S := Finset.univ.filter (fun v => Relation.ReflTransGen (resEdge N f) N.source v)
      source_mem := by
        simp [Relation.ReflTransGen.refl]
      sink_not_mem := by
        simp [HasAugmentingPath] at hno ⊢
        exact hno }
  refine ⟨C, (flowValue_eq_cutCapacity_iff f C).mpr ?_⟩
  intro u hu v hv
  have hu' : Relation.ReflTransGen (resEdge N f) N.source u := (Finset.mem_filter.mp hu).2
  have hv' : ¬ Relation.ReflTransGen (resEdge N f) N.source v := by
    intro hr
    exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)
  have hnot : ¬ resEdge N f u v := fun hedge => hv' (hu'.tail hedge)
  exact (not_resEdge_iff f u v).mp hnot

/-! ### Simple Augmenting Paths and Flow Augmentation -/

/-- A simple residual `s`-`t` path of positive length `len` in the residual network of `f`. -/
structure AugmentingPath (N : FlowNetwork V) (f : Flow N) where
  /-- Number of arcs along the path. -/
  len : ℕ
  /-- The path has at least one arc (since `source ≠ sink`). -/
  len_pos : 0 < len
  /-- The vertex sequence `v₀, v₁, ..., v_len`. -/
  verts : Fin (len + 1) → V
  /-- The path starts at `N.source`. -/
  start_eq : verts 0 = N.source
  /-- The path ends at `N.sink`. -/
  end_eq : verts (Fin.last len) = N.sink
  /-- The path visits no vertex twice. -/
  injective : Function.Injective verts
  /-- Every consecutive pair is a residual arc. -/
  edge_res : ∀ i : Fin len, resEdge N f (verts i.castSucc) (verts i.succ)

namespace AugmentingPath

/-- Predicate asserting that `(u, v)` is a directed arc of the simple path `P`. -/
def isEdge {f : Flow N} (P : AugmentingPath N f) (u v : V) : Prop :=
  ∃ i : Fin P.len, P.verts i.castSucc = u ∧ P.verts i.succ = v

theorem not_isEdge_symm {f : Flow N} (P : AugmentingPath N f) {u v : V}
    (h : P.isEdge u v) : ¬ P.isEdge v u := by
  rintro ⟨j, hj1, hj2⟩
  rcases h with ⟨i, hi1, hi2⟩
  have h1 : i.castSucc = j.succ := P.injective (hi1.trans hj2.symm)
  have h2 : i.succ = j.castSucc := P.injective (hi2.trans hj1.symm)
  have hv1 : i.val = j.val + 1 := congrArg Fin.val h1
  have hv2 : i.val + 1 = j.val := congrArg Fin.val h2
  omega

/-- The bottleneck (minimum residual capacity) along `P`. -/
noncomputable def bottleneck {f : Flow N} (P : AugmentingPath N f) : ℝ :=
  (Finset.univ : Finset (Fin P.len)).inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.len_pos⟩⟩)
    (fun i => resCap N f (P.verts i.castSucc) (P.verts i.succ))

theorem bottleneck_pos {f : Flow N} (P : AugmentingPath N f) : 0 < P.bottleneck := by
  unfold bottleneck
  rw [Finset.lt_inf'_iff]
  intro i _
  exact P.edge_res i

theorem bottleneck_le {f : Flow N} (P : AugmentingPath N f) (i : Fin P.len) :
    P.bottleneck ≤ resCap N f (P.verts i.castSucc) (P.verts i.succ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem bottleneck_le_of_isEdge {f : Flow N} (P : AugmentingPath N f) {u v : V}
    (h : P.isEdge u v) : P.bottleneck ≤ resCap N f u v := by
  rcases h with ⟨i, rfl, rfl⟩
  exact P.bottleneck_le i

theorem exists_critical_edge {f : Flow N} (P : AugmentingPath N f) :
    ∃ i : Fin P.len, resCap N f (P.verts i.castSucc) (P.verts i.succ) = P.bottleneck := by
  unfold bottleneck
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.len_pos⟩⟩)
    (fun i : Fin P.len => resCap N f (P.verts i.castSucc) (P.verts i.succ))
  exact ⟨i, hi.symm⟩

theorem bottleneck_isNat {f : Flow N} (P : AugmentingPath N f)
    (hN : N.IsIntegral) (hf : f.IsIntegral) :
    ∃ n : ℕ, 0 < n ∧ P.bottleneck = (n : ℝ) := by
  obtain ⟨i, hi⟩ := P.exists_critical_edge
  rcases hN (P.verts i.castSucc) (P.verts i.succ) with ⟨c, hc⟩
  rcases hf (P.verts i.castSucc) (P.verts i.succ) with ⟨a, ha⟩
  rcases hf (P.verts i.succ) (P.verts i.castSucc) with ⟨b, hb⟩
  have hle : a ≤ c := by
    have : (a : ℝ) ≤ (c : ℝ) := ha ▸ hc ▸ f.le_cap _ _
    exact_mod_cast this
  have hrc : P.bottleneck = ((c - a + b : ℕ) : ℝ) := by
    rw [← hi, resCap, hc, ha, hb, Nat.cast_add, Nat.cast_sub hle]
  have hpos : 0 < c - a + b := by
    have : (0 : ℝ) < ((c - a + b : ℕ) : ℝ) := hrc ▸ P.bottleneck_pos
    exact_mod_cast this
  exact ⟨c - a + b, hpos, hrc⟩

/-- Underlying arc-flow function after augmenting `f` along `P` by `δ`.
On each arc `(u, v)` of `P`, we first cancel backward flow `f.val v u` by `min δ (f.val v u)`
and add the remaining `δ - min δ (f.val v u)` to `f.val u v`. -/
noncomputable def augmentVal {f : Flow N} (P : AugmentingPath N f) (δ : ℝ) (u v : V) : ℝ :=
  letI := Classical.dec (P.isEdge u v)
  letI := Classical.dec (P.isEdge v u)
  if P.isEdge u v then
    f.val u v + (δ - min δ (f.val v u))
  else if P.isEdge v u then
    f.val u v - min δ (f.val u v)
  else
    f.val u v

theorem augmentVal_nonneg {f : Flow N} (P : AugmentingPath N f) (δ : ℝ) (u v : V) :
    0 ≤ P.augmentVal δ u v := by
  unfold augmentVal
  split_ifs with h1 h2
  · linarith [f.nonneg u v, min_le_left δ (f.val v u)]
  · linarith [min_le_right δ (f.val u v)]
  · exact f.nonneg u v

theorem augmentVal_le_cap {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) (u v : V) :
    P.augmentVal δ u v ≤ N.cap u v := by
  unfold augmentVal
  split_ifs with h1 h2
  · have hcap : δ ≤ (N.cap u v - f.val u v) + f.val v u :=
      hδ.trans (P.bottleneck_le_of_isEdge h1)
    have hle_cap : f.val u v ≤ N.cap u v := f.le_cap u v
    rcases le_total δ (f.val v u) with hmin | hmin
    · rw [min_eq_left hmin]; linarith
    · rw [min_eq_right hmin]; linarith
  · have hmin0 : 0 ≤ min δ (f.val u v) := le_min hδ0 (f.nonneg u v)
    linarith [f.le_cap u v]
  · exact f.le_cap u v

private theorem augmentVal_net_diff {f : Flow N} (P : AugmentingPath N f) (δ : ℝ) (u v : V) :
    (P.augmentVal δ u v - P.augmentVal δ v u) - (f.val u v - f.val v u) =
      letI := Classical.dec (P.isEdge u v)
      letI := Classical.dec (P.isEdge v u)
      if P.isEdge u v then δ else if P.isEdge v u then -δ else 0 := by
  classical
  unfold augmentVal
  by_cases huv : P.isEdge u v
  · have hvu : ¬ P.isEdge v u := P.not_isEdge_symm huv
    simp only [huv, hvu, ↓reduceIte]
    ring
  · by_cases hvu : P.isEdge v u
    · simp only [huv, hvu, ↓reduceIte]
      ring
    · simp only [huv, hvu, ↓reduceIte]
      ring

private theorem augmentVal_sum_diff {f : Flow N} (P : AugmentingPath N f) (δ : ℝ) (w : V) :
    (∑ v, P.augmentVal δ w v - ∑ v, P.augmentVal δ v w) -
      (∑ v, f.val w v - ∑ v, f.val v w) =
        letI := Classical.dec (w = N.source)
        letI := Classical.dec (w = N.sink)
        (if w = N.source then δ else 0) - (if w = N.sink then δ else 0) := by
  classical
  have hrewrite :
      (∑ v, P.augmentVal δ w v - ∑ v, P.augmentVal δ v w) -
        (∑ v, f.val w v - ∑ v, f.val v w) =
        ∑ v, ((P.augmentVal δ w v - P.augmentVal δ v w) - (f.val w v - f.val v w)) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hrewrite]
  have hsplit_if : ∀ v : V,
      ((P.augmentVal δ w v - P.augmentVal δ v w) - (f.val w v - f.val v w)) =
        (if P.isEdge w v then δ else 0) - (if P.isEdge v w then δ else 0) := by
    intro v
    rw [P.augmentVal_net_diff δ w v]
    by_cases h1 : P.isEdge w v
    · have h2 : ¬ P.isEdge v w := P.not_isEdge_symm h1
      simp [h1, h2]
    · by_cases h2 : P.isEdge v w
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit_if, Finset.sum_sub_distrib]
  by_cases hmem : ∃ k : Fin (P.len + 1), P.verts k = w
  · rcases hmem with ⟨k, rfl⟩
    have hout : ∑ v : V, (if P.isEdge (P.verts k) v then δ else 0) =
        if k.val < P.len then δ else 0 := by
      by_cases hk : k.val < P.len
      · have huniq : ∀ v : V, P.isEdge (P.verts k) v ↔ v = P.verts ⟨k.val + 1, by omega⟩ := by
          intro v
          constructor
          · rintro ⟨i, hi1, hi2⟩
            have hik : i.castSucc = k := P.injective hi1
            have hval : i.val = k.val := congrArg Fin.val hik
            rw [← hi2]
            congr 1
            exact Fin.ext (by simp [hval])
          · rintro rfl
            exact ⟨⟨k.val, hk⟩, rfl, rfl⟩
        simp_rw [huniq]
        simp [hk]
      · have hnone : ∀ v : V, ¬ P.isEdge (P.verts k) v := by
          rintro v ⟨i, hi1, _⟩
          have hik : i.castSucc = k := P.injective hi1
          have hval : i.val = k.val := congrArg Fin.val hik
          omega
        simp [hk, hnone]
    have hin : ∑ v : V, (if P.isEdge v (P.verts k) then δ else 0) =
        if 0 < k.val then δ else 0 := by
      by_cases hk : 0 < k.val
      · have huniq : ∀ v : V, P.isEdge v (P.verts k) ↔ v = P.verts ⟨k.val - 1, by omega⟩ := by
          intro v
          constructor
          · rintro ⟨i, hi1, hi2⟩
            have hik : i.succ = k := P.injective hi2
            have hval : i.val + 1 = k.val := congrArg Fin.val hik
            rw [← hi1]
            congr 1
            exact Fin.ext (by simp; omega)
          · rintro rfl
            refine ⟨⟨k.val - 1, by omega⟩, rfl, ?_⟩
            congr 1
            exact Fin.ext (by simp; omega)
        simp_rw [huniq]
        simp [hk]
      · have hnone : ∀ v : V, ¬ P.isEdge v (P.verts k) := by
          rintro v ⟨i, _, hi2⟩
          have hik : i.succ = k := P.injective hi2
          have hval : i.val + 1 = k.val := congrArg Fin.val hik
          omega
        simp [hk, hnone]
    rw [hout, hin]
    have hs : (P.verts k = N.source) ↔ k.val = 0 := by
      rw [← P.start_eq]
      exact ⟨fun h => congrArg Fin.val (P.injective h),
        fun h => congrArg P.verts (Fin.ext h)⟩
    have ht : (P.verts k = N.sink) ↔ k.val = P.len := by
      rw [← P.end_eq]
      exact ⟨fun h => congrArg Fin.val (P.injective h),
        fun h => congrArg P.verts (Fin.ext h)⟩
    have hlen := P.len_pos
    have hk_le : k.val ≤ P.len := Nat.lt_succ_iff.mp k.isLt
    simp only [hs, ht]
    by_cases h0 : k.val = 0
    · simp [h0, hlen, Nat.ne_of_lt hlen]
    · by_cases hl : k.val = P.len
      · simp [hl, hlen, Nat.ne_of_gt hlen]
      · have hlt : k.val < P.len := by omega
        have hpos : 0 < k.val := by omega
        simp [h0, hl, hlt, hpos]
  · have hno_out : ∀ v, ¬ P.isEdge w v := fun v ⟨i, hi1, _⟩ => hmem ⟨i.castSucc, hi1⟩
    have hno_in : ∀ v, ¬ P.isEdge v w := fun v ⟨i, _, hi2⟩ => hmem ⟨i.succ, hi2⟩
    have hne_s : w ≠ N.source := fun h => hmem ⟨0, P.start_eq.trans h.symm⟩
    have hne_t : w ≠ N.sink := fun h => hmem ⟨Fin.last P.len, P.end_eq.trans h.symm⟩
    simp [hno_out, hno_in, hne_s, hne_t]

theorem augmentVal_conservation {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (v : V) (hvs : v ≠ N.source) (hvt : v ≠ N.sink) :
    ∑ u, P.augmentVal δ u v = ∑ w, P.augmentVal δ v w := by
  have hdiff := P.augmentVal_sum_diff δ v
  simp only [hvs, hvt, ↓reduceIte, sub_self] at hdiff
  linarith [f.conservation v hvs hvt]

/-- Augment `f` along the simple path `P` by `δ ∈ [0, P.bottleneck]`. -/
noncomputable def augment {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) : Flow N where
  val := P.augmentVal δ
  nonneg := P.augmentVal_nonneg δ
  le_cap := P.augmentVal_le_cap δ hδ0 hδ
  conservation := P.augmentVal_conservation δ

theorem augment_val_edge {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V} (h : P.isEdge u v) :
    (P.augment δ hδ0 hδ).val u v = f.val u v + (δ - min δ (f.val v u)) := by
  simp [augment, augmentVal, h]

theorem augment_val_rev {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V} (h : P.isEdge v u) :
    (P.augment δ hδ0 hδ).val u v = f.val u v - min δ (f.val u v) := by
  have hnot : ¬ P.isEdge u v := fun h' => P.not_isEdge_symm h h'
  simp [augment, augmentVal, hnot, h]

theorem augment_val_other {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V}
    (h1 : ¬ P.isEdge u v) (h2 : ¬ P.isEdge v u) :
    (P.augment δ hδ0 hδ).val u v = f.val u v := by
  simp [augment, augmentVal, h1, h2]

theorem augment_resCap_edge {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V} (h : P.isEdge u v) :
    resCap N (P.augment δ hδ0 hδ) u v = resCap N f u v - δ := by
  rw [resCap, P.augment_val_edge δ hδ0 hδ h, P.augment_val_rev δ hδ0 hδ h, resCap]
  ring

theorem augment_resCap_rev {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V} (h : P.isEdge v u) :
    resCap N (P.augment δ hδ0 hδ) u v = resCap N f u v + δ := by
  rw [resCap, P.augment_val_rev δ hδ0 hδ h, P.augment_val_edge δ hδ0 hδ h, resCap]
  ring

theorem augment_resCap_other {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V}
    (h1 : ¬ P.isEdge u v) (h2 : ¬ P.isEdge v u) :
    resCap N (P.augment δ hδ0 hδ) u v = resCap N f u v := by
  rw [resCap, P.augment_val_other δ hδ0 hδ h1 h2, P.augment_val_other δ hδ0 hδ h2 h1, resCap]

theorem augment_resEdge_imp {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V}
    (h : resEdge N (P.augment δ hδ0 hδ) u v) :
    resEdge N f u v ∨ P.isEdge v u := by
  by_cases hrev : P.isEdge v u
  · exact Or.inr hrev
  · left
    by_cases hfwd : P.isEdge u v
    · rw [resEdge, P.augment_resCap_edge δ hδ0 hδ hfwd] at h
      exact lt_of_lt_of_le h (by linarith)
    · rw [resEdge, P.augment_resCap_other δ hδ0 hδ hfwd hrev] at h
      exact h

theorem augment_value {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) :
    (P.augment δ hδ0 hδ).value = f.value + δ := by
  have hdiff := P.augmentVal_sum_diff δ N.source
  simp only [↓reduceIte, N.source_ne_sink, sub_zero] at hdiff
  change (P.augment δ hδ0 hδ).value - f.value = δ at hdiff
  linarith

theorem augment_isIntegral {f : Flow N} (P : AugmentingPath N f) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck)
    (hf : f.IsIntegral) (hδ_nat : ∃ d : ℕ, δ = (d : ℝ)) :
    (P.augment δ hδ0 hδ).IsIntegral := by
  classical
  rcases hδ_nat with ⟨d, rfl⟩
  intro u v
  by_cases h1 : P.isEdge u v
  · rw [P.augment_val_edge _ hδ0 hδ h1]
    rcases hf u v with ⟨a, ha⟩
    rcases hf v u with ⟨b, hb⟩
    rw [ha, hb]
    have hmin : min (d : ℝ) (b : ℝ) = ((min d b : ℕ) : ℝ) := by
      rcases le_total d b with hdb | hbd
      · rw [min_eq_left hdb, min_eq_left (Nat.cast_le.mpr hdb)]
      · rw [min_eq_right hbd, min_eq_right (Nat.cast_le.mpr hbd)]
    rw [hmin]
    refine ⟨a + (d - min d b), ?_⟩
    rw [Nat.cast_add, Nat.cast_sub (min_le_left d b)]
  · by_cases h2 : P.isEdge v u
    · rw [P.augment_val_rev _ hδ0 hδ h2]
      rcases hf u v with ⟨a, ha⟩
      rw [ha]
      have hmin : min (d : ℝ) (a : ℝ) = ((min d a : ℕ) : ℝ) := by
        rcases le_total d a with hda | had
        · rw [min_eq_left hda, min_eq_left (Nat.cast_le.mpr hda)]
        · rw [min_eq_right had, min_eq_right (Nat.cast_le.mpr had)]
      rw [hmin]
      refine ⟨a - min d a, ?_⟩
      rw [Nat.cast_sub (min_le_right d a)]
    · rw [P.augment_val_other _ hδ0 hδ h1 h2]
      exact hf u v

end AugmentingPath

/-! ### Extracting a Simple Shortest Augmenting Path and Optimality Criterion -/

/-- If `f` has an augmenting path, then there exists a simple `AugmentingPath N f` of minimum
possible arc length. -/
theorem exists_shortest_augmentingPath {f : Flow N} (h : HasAugmentingPath N f) :
    ∃ P : AugmentingPath N f, ∀ k, ReachIn (resEdge N f) k N.source N.sink → P.len ≤ k := by
  classical
  have hex : ∃ n, ReachIn (resEdge N f) n N.source N.sink :=
    ReachIn.exists_iff_reflTransGen.mpr h
  let d := Nat.find hex
  have hd : ReachIn (resEdge N f) d N.source N.sink := Nat.find_spec hex
  have hmin : ∀ k, ReachIn (resEdge N f) k N.source N.sink → d ≤ k :=
    fun k hk => Nat.find_min' hex hk
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd
    exact N.source_ne_sink hd.eq_of_zero
  obtain ⟨p, hp0, hplast, hpedge⟩ := hd.exists_walk
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hpref : ReachIn (resEdge N f) i.val N.source (p i) := by
      simpa [hp0] using ReachIn.of_walk hpedge (i := 0) (j := i) (Nat.zero_le _)
    have hsuff : ReachIn (resEdge N f) (d - j.val) (p j) N.sink := by
      simpa [hplast] using ReachIn.of_walk hpedge (i := j) (j := Fin.last d) (Nat.lt_succ_iff.mp j.isLt)
    rw [← hij] at hsuff
    have hshort : ReachIn (resEdge N f) (i.val + (d - j.val)) N.source N.sink := hpref.trans hsuff
    have hle := hmin _ hshort
    have hj_le : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
    omega
  exact ⟨⟨d, hd_pos, p, hp0, hplast, hinj, hpedge⟩, hmin⟩

/-- Ford–Fulkerson augmenting-path optimality criterion: a feasible flow `f` is maximum if and
only if it admits no augmenting path (Schrijver 2003, Chapter 10, §10.2). -/
theorem isMaximum_iff_not_hasAugmentingPath [DecidableEq V] (f : Flow N) :
    f.IsMaximum ↔ ¬ HasAugmentingPath N f := by
  constructor
  · intro hmax haug
    obtain ⟨P, _⟩ := exists_shortest_augmentingPath haug
    let f' := P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl
    have hle : f'.value ≤ f.value := hmax f'
    have hgt : f.value < f'.value := by
      dsimp only [f']
      rw [P.augment_value]
      linarith [P.bottleneck_pos]
    linarith
  · intro hno
    obtain ⟨C, hC⟩ := exists_cut_eq_of_not_hasAugmentingPath hno
    exact isMaximum_of_eq_cutCapacity hC

/-- A feasible flow `f` is maximum if and only if its value equals the capacity of some `s`-`t`
cut (Schrijver 2003, Chapter 10, §10.2). -/
theorem isMaximum_iff_exists_cut_eq [DecidableEq V] (f : Flow N) :
    f.IsMaximum ↔ ∃ C : STCut N, f.value = C.capacity := by
  constructor
  · intro hmax
    exact exists_cut_eq_of_not_hasAugmentingPath ((isMaximum_iff_not_hasAugmentingPath f).mp hmax)
  · rintro ⟨C, hC⟩
    exact isMaximum_of_eq_cutCapacity hC

end Residual

end TruthMines.Core.Combinatorics.MaxFlowMinCut
