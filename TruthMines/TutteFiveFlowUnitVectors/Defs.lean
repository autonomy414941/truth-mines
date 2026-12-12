import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nowhere-Zero Graph Flows, Unit-Sphere Vector Flows, and Spherical Flow Colorings

Formalizes finite directed graph circulations, Tutte's nowhere-zero integer `k`-flows and abelian
group `A`-flows, K. Jain's `S^2` unit-vector flows (`HasUnitSphereFlow`), and spherical subset
flow colorings (`HasSubsetSphereIntFlow`, `HasSubsetSphereModFlow`), together with:

1. **Modular Projection (`hasNowhereZeroModFlow_of_intFlow`)**: every finite oriented graph with a
   nowhere-zero integer `k`-flow (`1 ≤ k`) admits a nowhere-zero `ZMod k`-flow.
2. **Jain's Cubic Unit-Sphere Pullback Reductions
   (`hasNowhereZeroGroupFlow_of_cubic_subsetUnitSphereFlow`,
   `hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow`)**: at every cubic vertex, three unit
   vectors in `ℝ^3` summing to `0` form a zero-sum great-circle `120°`-triple, so pulling back an
   `X`-restricted spherical flow map along an `X`-valued unit-sphere flow produces a nowhere-zero
   flow on the underlying graph.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

open scoped BigOperators

/-- A finite oriented multigraph with vertex type `V`, edge type `E`, and endpoint maps
`src, dst : E → V`. -/
structure OrientedGraph (V E : Type) where
  src : E → V
  dst : E → V

/-- Kirchhoff flow conservation for an `A`-valued edge assignment `f : E → A` on a finite oriented
graph `G`: at every vertex `v`, total incoming flow equals total outgoing flow. -/
def IsCirculation {V E A : Type} [Fintype E] [DecidableEq V] [AddCommGroup A]
    (G : OrientedGraph V E) (f : E → A) : Prop :=
  ∀ v : V,
    ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e

/-- `G` admits a nowhere-zero integer `k`-flow: an integer circulation `f : E → ℤ` satisfying
`f e ≠ 0` and `|f e| < k` on every edge `e`. -/
def HasNowhereZeroIntFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ f : E → ℤ, IsCirculation G f ∧ ∀ e : E, f e ≠ 0 ∧ |f e| < (k : ℤ)

/-- `G` admits a nowhere-zero `A`-flow for an additive abelian group `A`. -/
def HasNowhereZeroGroupFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (A : Type) [AddCommGroup A] : Prop :=
  ∃ f : E → A, IsCirculation G f ∧ ∀ e : E, f e ≠ 0

/-- `G` admits a nowhere-zero modular `ℤ/kℤ`-flow (`ZMod k`). -/
def HasNowhereZeroModFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  HasNowhereZeroGroupFlow G (ZMod k)

/-- The unit sphere `S^2 ⊂ ℝ^3`, represented as `Fin 3 → ℝ` with Euclidean norm squared `1`. -/
def OnUnitSphere (x : Fin 3 → ℝ) : Prop :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1

lemma onUnitSphere_neg {x : Fin 3 → ℝ} (hx : OnUnitSphere x) : OnUnitSphere (-x) := by
  unfold OnUnitSphere at hx ⊢
  simp only [Pi.neg_apply, neg_sq]
  exact hx

/-- `G` admits an `X`-valued unit-sphere vector flow (`X ⊆ S^2`): a vector circulation
`φ : E → (Fin 3 → ℝ)` assigning every edge a unit vector in `X ∩ S^2`. -/
def HasSubsetUnitSphereFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (X : Set (Fin 3 → ℝ)) : Prop :=
  ∃ φ : E → (Fin 3 → ℝ),
    (∀ e : E, φ e ∈ X ∧ OnUnitSphere (φ e)) ∧ IsCirculation G φ

/-- K. Jain's `S^2` unit-vector flow property: `G` admits an `ℝ^3`-circulation assigning every edge
a unit vector on `S^2`. -/
def HasUnitSphereFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : Prop :=
  ∃ φ : E → (Fin 3 → ℝ), (∀ e : E, OnUnitSphere (φ e)) ∧ IsCirculation G φ

lemma hasSubsetUnitSphereFlow_univ_iff {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) :
    HasSubsetUnitSphereFlow G Set.univ ↔ HasUnitSphereFlow G := by
  constructor
  · rintro ⟨φ, hφ, hcirc⟩
    exact ⟨φ, fun e => (hφ e).2, hcirc⟩
  · rintro ⟨φ, hφ, hcirc⟩
    exact ⟨φ, fun e => ⟨ trivial, hφ e ⟩, hcirc⟩

/-- An `A`-valued spherical flow map on a subset `X ⊆ ℝ^3` is a nowhere-zero, antipodally odd map
`q : (Fin 3 → ℝ) → A` satisfying `q x + q y + q z = 0` on every zero-sum unit-vector triple
`x, y, z ∈ X`. -/
structure IsSubsetSphereFlowMap {A : Type} [AddCommGroup A]
    (X : Set (Fin 3 → ℝ)) (q : (Fin 3 → ℝ) → A) : Prop where
  nowhere_zero : ∀ x ∈ X, OnUnitSphere x → q x ≠ 0
  map_neg : ∀ x ∈ X, OnUnitSphere x → q (-x) = -q x
  map_triple :
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
      OnUnitSphere x → OnUnitSphere y → OnUnitSphere z →
      x + y + z = 0 → q x + q y + q z = 0

/-- Global `A`-valued spherical flow map on all of `S^2`. -/
def IsGlobalSphereFlowMap {A : Type} [AddCommGroup A] (q : (Fin 3 → ℝ) → A) : Prop :=
  IsSubsetSphereFlowMap Set.univ q

/-- `X ⊆ S^2` admits a nowhere-zero integer `k`-flow coloring (`q(x) ∈ {±1, ..., ±(k-1)}`). -/
def HasSubsetSphereIntFlow (X : Set (Fin 3 → ℝ)) (k : ℕ) : Prop :=
  ∃ q : (Fin 3 → ℝ) → ℤ,
    IsSubsetSphereFlowMap X q ∧ ∀ x ∈ X, OnUnitSphere x → |q x| < (k : ℤ)

/-- `X ⊆ S^2` admits a nowhere-zero modular `ℤ/kℤ`-flow coloring (`ZMod k \ {0}`). -/
def HasSubsetSphereModFlow (X : Set (Fin 3 → ℝ)) (k : ℕ) : Prop :=
  ∃ q : (Fin 3 → ℝ) → ZMod k, IsSubsetSphereFlowMap X q

/-- `S^2` globally admits a nowhere-zero integer `k`-flow coloring. -/
def HasGlobalSphereIntFlow (k : ℕ) : Prop :=
  HasSubsetSphereIntFlow Set.univ k

/-- `S^2` globally admits a nowhere-zero modular `ℤ/kℤ`-flow coloring. -/
def HasGlobalSphereModFlow (k : ℕ) : Prop :=
  HasSubsetSphereModFlow Set.univ k

lemma isSubsetSphereFlowMap_mono {A : Type} [AddCommGroup A]
    {X Y : Set (Fin 3 → ℝ)} (hXY : X ⊆ Y) {q : (Fin 3 → ℝ) → A}
    (hq : IsSubsetSphereFlowMap Y q) :
    IsSubsetSphereFlowMap X q where
  nowhere_zero x hx := hq.nowhere_zero x (hXY hx)
  map_neg x hx := hq.map_neg x (hXY hx)
  map_triple x hx y hy z hz := hq.map_triple x (hXY hx) y (hXY hy) z (hXY hz)

lemma hasSubsetSphereIntFlow_anti_set {X Y : Set (Fin 3 → ℝ)} (hXY : X ⊆ Y) {k : ℕ}
    (hY : HasSubsetSphereIntFlow Y k) :
    HasSubsetSphereIntFlow X k := by
  rcases hY with ⟨q, hq, hb⟩
  exact ⟨q, isSubsetSphereFlowMap_mono hXY hq, fun x hx => hb x (hXY hx)⟩

lemma hasSubsetSphereIntFlow_of_global (X : Set (Fin 3 → ℝ)) {k : ℕ}
    (h : HasGlobalSphereIntFlow k) :
    HasSubsetSphereIntFlow X k :=
  hasSubsetSphereIntFlow_anti_set (Set.subset_univ X) h

lemma hasSubsetSphereModFlow_of_global (X : Set (Fin 3 → ℝ)) {k : ℕ}
    (h : HasGlobalSphereModFlow k) :
    HasSubsetSphereModFlow X k := by
  rcases h with ⟨q, hq⟩
  exact ⟨q, isSubsetSphereFlowMap_mono (Set.subset_univ X) hq⟩

lemma hasSubsetSphereIntFlow_mono {X : Set (Fin 3 → ℝ)} {j k : ℕ} (hjk : j ≤ k)
    (hj : HasSubsetSphereIntFlow X j) :
    HasSubsetSphereIntFlow X k := by
  rcases hj with ⟨q, hq, hb⟩
  refine ⟨q, hq, fun x hx hs => lt_of_lt_of_le (hb x hx hs) ?_⟩
  exact_mod_cast hjk

lemma hasGlobalSphereIntFlow_mono {j k : ℕ} (hjk : j ≤ k)
    (hj : HasGlobalSphereIntFlow j) :
    HasGlobalSphereIntFlow k :=
  hasSubsetSphereIntFlow_mono hjk hj

private lemma intCast_finset_sum {α R : Type} [AddCommGroupWithOne R]
    (s : Finset α) (g : α → ℤ) :
    ((∑ x ∈ s, g x : ℤ) : R) = ∑ x ∈ s, (g x : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma int_cast_zmod_ne_zero_of_abs_lt {k : ℕ} {z : ℤ}
    (hz0 : z ≠ 0) (hzk : |z| < (k : ℤ)) :
    (z : ZMod k) ≠ 0 := by
  intro hcast
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
  rcases hcast with ⟨m, rfl⟩
  have hm0 : m ≠ 0 := by
    intro hm
    subst hm
    simp at hz0
  have hkm : (k : ℤ) * 1 ≤ |(k : ℤ)| * |m| := by
    have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    have hm1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    rw [abs_of_nonneg hk_nonneg]
    exact mul_le_mul_of_nonneg_left hm1 hk_nonneg
  rw [← abs_mul] at hkm
  linarith

/-- **Integer-to-Modular Graph Flow Projection**: every finite oriented graph admitting a
nowhere-zero integer `k`-flow admits a nowhere-zero `ℤ/kℤ`-flow. (On finite graphs, Tutte's 1950
theorem establishes the converse; we prove in `SixFlowAndModularSeparation.lean` that this converse
*fails* on finite subsets of `S^2` at `k = 6`.) -/
theorem hasNowhereZeroModFlow_of_intFlow {V E : Type} [Fintype E] [DecidableEq V]
    {G : OrientedGraph V E} {k : ℕ} (h : HasNowhereZeroIntFlow G k) :
    HasNowhereZeroModFlow G k := by
  rcases h with ⟨f, hcirc, hf⟩
  refine ⟨fun e => (f e : ZMod k), ?_, fun e => ?_⟩
  · intro v
    have hv := congrArg (fun n : ℤ => (n : ZMod k)) (hcirc v)
    simpa only [intCast_finset_sum] using hv
  · exact int_cast_zmod_ne_zero_of_abs_lt (hf e).1 (hf e).2

/-- **Integer-to-Modular Spherical Flow Projection**: every subset `X ⊆ S^2` admitting a
nowhere-zero integer `k`-flow coloring also admits a nowhere-zero `ℤ/kℤ`-flow coloring. -/
theorem hasSubsetSphereModFlow_of_intFlow {X : Set (Fin 3 → ℝ)} {k : ℕ}
    (h : HasSubsetSphereIntFlow X k) :
    HasSubsetSphereModFlow X k := by
  rcases h with ⟨q, hq, hb⟩
  refine ⟨fun x => (q x : ZMod k), ?_⟩
  refine
    { nowhere_zero := fun x hx hs =>
        int_cast_zmod_ne_zero_of_abs_lt (hq.nowhere_zero x hx hs) (hb x hx hs)
      map_neg := fun x hx hs => by
        have hneg := congrArg (fun n : ℤ => (n : ZMod k)) (hq.map_neg x hx hs)
        simpa using hneg
      map_triple := fun x hx y hy z hz hsx hsy hsz hsum => by
        have htr := congrArg (fun n : ℤ => (n : ZMod k))
          (hq.map_triple x hx y hy z hz hsx hsy hsz hsum)
        simpa [Int.cast_add] using htr }

/-- A finite oriented graph `G` is **loopless cubic** (`3`-regular without self-loops) when no edge
has `src e = dst e` and every vertex has total incident degree `3`, represented explicitly via a
local `3`-edge witness `(e₁, e₂, e₃)` covering the incident edges of each vertex. -/
def IsLooplessCubic {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : Prop :=
  (∀ e : E, G.src e ≠ G.dst e) ∧
  ∀ v : V, ∃ e₁ e₂ e₃ : E,
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
    Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v) = {e₁, e₂, e₃}

private lemma signed_edge_balance_of_incident_triple
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → A} (hcirc : IsCirculation G f) {v : V}
    {e₁ e₂ e₃ : E} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hinc : Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v) = {e₁, e₂, e₃}) :
    let s : E → A := fun e => if G.dst e = v then f e else -f e
    s e₁ + s e₂ + s e₃ = 0 := by
  intro s
  have hdisj :
      Disjoint (Finset.univ.filter (fun e : E => G.dst e = v))
        (Finset.univ.filter (fun e : E => G.src e = v)) := by
    rw [Finset.disjoint_filter]
    intro e _ hdst hsrc
    exact hloop e (hsrc.trans hdst.symm)
  have hunion :
      (Finset.univ.filter (fun e : E => G.dst e = v)) ∪
        (Finset.univ.filter (fun e : E => G.src e = v)) =
      Finset.univ.filter (fun e : E => G.dst e = v ∨ G.src e = v) := by
    ext e
    simp [Finset.mem_union, Finset.mem_filter]
  have hsum_s :
      ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v ∨ G.src e = v), s e = 0 := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 :
        ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), s e =
        ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), f e := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      simp [s, he.2]
    have h2 :
        ∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), s e =
        -∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), f e := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      have hnot : G.dst e ≠ v := fun hd => hloop e (he.2.trans hd.symm)
      simp [s, hnot]
    rw [h1, h2, hcirc v, add_neg_cancel]
  rw [hinc] at hsum_s
  have hnotin1 : e₁ ∉ ({e₂, e₃} : Finset E) := by
    simp [h12, h13]
  have hnotin2 : e₂ ∉ ({e₃} : Finset E) := by
    simp [h23]
  rw [Finset.sum_insert hnotin1, Finset.sum_insert hnotin2, Finset.sum_singleton, ← add_assoc]
    at hsum_s
  exact hsum_s

/-- **Jain's Cubic Unit-Sphere Pullback Reduction (Abelian Group Form)**:
if a loopless cubic oriented graph `G` admits an `X`-valued unit-sphere flow (`X` antipodally
closed: `∀ x ∈ X, -x ∈ X`) and `X` admits an `A`-valued spherical flow map `q`, then `G` admits a
nowhere-zero `A`-flow `e ↦ q (φ e)`. -/
theorem hasNowhereZeroGroupFlow_of_cubic_subsetUnitSphereFlow
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {X : Set (Fin 3 → ℝ)} (hXneg : ∀ x ∈ X, -x ∈ X)
    (hφ : HasSubsetUnitSphereFlow G X)
    {q : (Fin 3 → ℝ) → A} (hq : IsSubsetSphereFlowMap X q) :
    HasNowhereZeroGroupFlow G A := by
  rcases hφ with ⟨φ, hφX, hcirc⟩
  refine ⟨fun e => q (φ e), ?_, fun e => hq.nowhere_zero (φ e) (hφX e).1 (hφX e).2⟩
  intro v
  rcases hcubic.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
  have hvec_zero :
      (if G.dst e₁ = v then φ e₁ else -φ e₁) +
      (if G.dst e₂ = v then φ e₂ else -φ e₂) +
      (if G.dst e₃ = v then φ e₃ else -φ e₃) = 0 :=
    signed_edge_balance_of_incident_triple hcubic.1 hcirc h12 h13 h23 hinc
  let w₁ : Fin 3 → ℝ := if G.dst e₁ = v then φ e₁ else -φ e₁
  let w₂ : Fin 3 → ℝ := if G.dst e₂ = v then φ e₂ else -φ e₂
  let w₃ : Fin 3 → ℝ := if G.dst e₃ = v then φ e₃ else -φ e₃
  have hwX : ∀ e : E, (if G.dst e = v then φ e else -φ e) ∈ X := fun e => by
    split_ifs
    · exact (hφX e).1
    · exact hXneg (φ e) (hφX e).1
  have hwS : ∀ e : E, OnUnitSphere (if G.dst e = v then φ e else -φ e) := fun e => by
    split_ifs
    · exact (hφX e).2
    · exact onUnitSphere_neg (hφX e).2
  have hwq : ∀ e : E,
      q (if G.dst e = v then φ e else -φ e) =
      if G.dst e = v then q (φ e) else -q (φ e) := fun e => by
    split_ifs
    · rfl
    · exact hq.map_neg (φ e) (hφX e).1 (hφX e).2
  have hq_triple : q w₁ + q w₂ + q w₃ = 0 :=
    hq.map_triple w₁ (hwX e₁) w₂ (hwX e₂) w₃ (hwX e₃) (hwS e₁) (hwS e₂) (hwS e₃) hvec_zero
  rw [show q w₁ = if G.dst e₁ = v then q (φ e₁) else -q (φ e₁) from hwq e₁,
      show q w₂ = if G.dst e₂ = v then q (φ e₂) else -q (φ e₂) from hwq e₂,
      show q w₃ = if G.dst e₃ = v then q (φ e₃) else -q (φ e₃) from hwq e₃] at hq_triple
  have hdisj :
      Disjoint (Finset.univ.filter (fun e : E => G.dst e = v))
        (Finset.univ.filter (fun e : E => G.src e = v)) := by
    rw [Finset.disjoint_filter]
    intro e _ hdst hsrc
    exact hcubic.1 e (hsrc.trans hdst.symm)
  have hunion :
      (Finset.univ.filter (fun e : E => G.dst e = v)) ∪
        (Finset.univ.filter (fun e : E => G.src e = v)) =
      Finset.univ.filter (fun e : E => G.dst e = v ∨ G.src e = v) := by
    ext e
    simp [Finset.mem_union, Finset.mem_filter]
  let sq : E → A := fun e => if G.dst e = v then q (φ e) else -q (φ e)
  have hsum_sq :
      ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v ∨ G.src e = v), sq e =
      (∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), q (φ e)) -
      (∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), q (φ e)) := by
    rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      simp [sq, he.2]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      have hnot : G.dst e ≠ v := fun hd => hcubic.1 e (he.2.trans hd.symm)
      simp [sq, hnot]
  rw [hinc] at hsum_sq
  have hnotin1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have hnotin2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  rw [Finset.sum_insert hnotin1, Finset.sum_insert hnotin2, Finset.sum_singleton, ← add_assoc]
    at hsum_sq
  have hdiff_zero :
      (∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), q (φ e)) -
      (∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), q (φ e)) = 0 := by
    rw [← hsum_sq]
    exact hq_triple
  exact sub_eq_zero.mp hdiff_zero

/-- **Jain's Cubic Unit-Sphere Pullback Reduction (Integer `k`-Flow Form)**:
if a loopless cubic oriented graph `G` admits an `X`-valued unit-sphere flow (`∀ x ∈ X, -x ∈ X`)
and `X` admits a nowhere-zero integer `k`-flow coloring, then `G` admits a nowhere-zero integer
`k`-flow. -/
theorem hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {X : Set (Fin 3 → ℝ)} (hXneg : ∀ x ∈ X, -x ∈ X)
    (hφ : HasSubsetUnitSphereFlow G X) {k : ℕ}
    (hq : HasSubsetSphereIntFlow X k) :
    HasNowhereZeroIntFlow G k := by
  rcases hφ with ⟨φ, hφX, hcirc⟩
  rcases hq with ⟨q, hqmap, hqbnd⟩
  -- Reuse the circulation proof via a singleton wrapper or directly:
  have hgrp :
      ∃ f : E → ℤ,
        f = (fun e => q (φ e)) ∧ IsCirculation G f := by
    -- Extract directly from the proof of `hasNowhereZeroGroupFlow_of_cubic_subsetUnitSphereFlow`
    -- by checking `IsCirculation G (fun e => q (φ e))`
    refine ⟨fun e => q (φ e), rfl, ?_⟩
    intro v
    rcases hcubic.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
    have hvec_zero :
        (if G.dst e₁ = v then φ e₁ else -φ e₁) +
        (if G.dst e₂ = v then φ e₂ else -φ e₂) +
        (if G.dst e₃ = v then φ e₃ else -φ e₃) = 0 :=
      signed_edge_balance_of_incident_triple hcubic.1 hcirc h12 h13 h23 hinc
    let w₁ : Fin 3 → ℝ := if G.dst e₁ = v then φ e₁ else -φ e₁
    let w₂ : Fin 3 → ℝ := if G.dst e₂ = v then φ e₂ else -φ e₂
    let w₃ : Fin 3 → ℝ := if G.dst e₃ = v then φ e₃ else -φ e₃
    have hwX : ∀ e : E, (if G.dst e = v then φ e else -φ e) ∈ X := fun e => by
      split_ifs
      · exact (hφX e).1
      · exact hXneg (φ e) (hφX e).1
    have hwS : ∀ e : E, OnUnitSphere (if G.dst e = v then φ e else -φ e) := fun e => by
      split_ifs
      · exact (hφX e).2
      · exact onUnitSphere_neg (hφX e).2
    have hwq : ∀ e : E,
        q (if G.dst e = v then φ e else -φ e) =
        if G.dst e = v then q (φ e) else -q (φ e) := fun e => by
      split_ifs
      · rfl
      · exact hqmap.map_neg (φ e) (hφX e).1 (hφX e).2
    have hq_triple : q w₁ + q w₂ + q w₃ = 0 :=
      hqmap.map_triple w₁ (hwX e₁) w₂ (hwX e₂) w₃ (hwX e₃) (hwS e₁) (hwS e₂) (hwS e₃) hvec_zero
    rw [show q w₁ = if G.dst e₁ = v then q (φ e₁) else -q (φ e₁) from hwq e₁,
        show q w₂ = if G.dst e₂ = v then q (φ e₂) else -q (φ e₂) from hwq e₂,
        show q w₃ = if G.dst e₃ = v then q (φ e₃) else -q (φ e₃) from hwq e₃] at hq_triple
    have hdisj :
        Disjoint (Finset.univ.filter (fun e : E => G.dst e = v))
          (Finset.univ.filter (fun e : E => G.src e = v)) := by
      rw [Finset.disjoint_filter]
      intro e _ hdst hsrc
      exact hcubic.1 e (hsrc.trans hdst.symm)
    have hunion :
        (Finset.univ.filter (fun e : E => G.dst e = v)) ∪
          (Finset.univ.filter (fun e : E => G.src e = v)) =
        Finset.univ.filter (fun e : E => G.dst e = v ∨ G.src e = v) := by
      ext e
      simp [Finset.mem_union, Finset.mem_filter]
    let sq : E → ℤ := fun e => if G.dst e = v then q (φ e) else -q (φ e)
    have hsum_sq :
        ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v ∨ G.src e = v), sq e =
        (∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), q (φ e)) -
        (∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), q (φ e)) := by
      rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mem_filter] at he
        simp [sq, he.2]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mem_filter] at he
        have hnot : G.dst e ≠ v := fun hd => hcubic.1 e (he.2.trans hd.symm)
        simp [sq, hnot]
    rw [hinc] at hsum_sq
    have hnotin1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
    have hnotin2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
    rw [Finset.sum_insert hnotin1, Finset.sum_insert hnotin2, Finset.sum_singleton, ← add_assoc]
      at hsum_sq
    exact sub_eq_zero.mp (hsum_sq.symm.trans hq_triple)
  rcases hgrp with ⟨f, rfl, hf_circ⟩
  exact ⟨fun e => q (φ e), hf_circ,
    fun e => ⟨hqmap.nowhere_zero (φ e) (hφX e).1 (hφX e).2, hqbnd (φ e) (hφX e).1 (hφX e).2⟩⟩

/-- **Global `S^2` Pullback Corollary**: if `S^2` admitted a global nowhere-zero integer `k`-flow
coloring, every loopless cubic graph with a unit-sphere vector flow would admit a nowhere-zero
integer `k`-flow. -/
theorem hasNowhereZeroIntFlow_of_cubic_unitSphereFlow
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hφ : HasUnitSphereFlow G) {k : ℕ} (hq : HasGlobalSphereIntFlow k) :
    HasNowhereZeroIntFlow G k :=
  hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow (X := Set.univ) hcubic
    (fun _ _ => Set.mem_univ _) ((hasSubsetUnitSphereFlow_univ_iff G).mpr hφ) hq

end TruthMines.TutteFiveFlowUnitVectors
