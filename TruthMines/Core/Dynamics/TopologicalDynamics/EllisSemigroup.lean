/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TruthMines.Core.Dynamics.TopologicalDynamics.MinimalAndRecurrence
import Mathlib.Topology.Constructions

set_option autoImplicit false

@[expose] public section

/-!
# The Ellis Enveloping Semigroup and Auslander–Ellis Proximal Theorem

This module constructs the Ellis enveloping semigroup `EllisSemigroup T` of a continuous self-map
`T : C(X, X)` on a topological space `X`, establishes its structure as a compact Hausdorff
right-topological semigroup when `X` is compact Hausdorff, reuses Mathlib's Ellis–Numakura
idempotent theorem (`exists_idempotent_of_compact_t2_of_continuous_mul_left` and
`exists_idempotent_in_compact_subsemigroup`), develops minimal closed left ideals, characterizes
proximality via the Ellis semigroup, and proves the Auslander–Ellis Proximal Theorem.

## Main definitions and theorems

* `ellisSet T`: the pointwise closure `closure (Set.range (fun n : ℕ => T^[n + 1]))` inside `X → X`.
* `EllisSemigroup T`: the compact Hausdorff right-topological semigroup structure on `ellisSet T`
  under composition `(p * q) x = p (q x)` with continuous right-multiplication `(· * q)`.
* `EllisSemigroup.exists_idempotent` and `EllisSemigroup.exists_idempotent_in_closed_subsemigroup`:
  direct applications of Mathlib's `exists_idempotent_of_compact_t2_of_continuous_mul_left` and
  `exists_idempotent_in_compact_subsemigroup`.
* `EllisSemigroup.exists_isMinimalLeftIdeal` and `EllisSemigroup.isMinimalSubsystem_eval_image`:
  every minimal closed left ideal `I` of `EllisSemigroup T` yields a minimal subsystem
  `{p x | p ∈ I}` of `(X, T)`.
* `IsProximal T x y` and `isProximal_iff_exists_ellis_eq`: two points in a compact metric
  dynamical system are proximal if and only if some element of `EllisSemigroup ⟨T, hT⟩` collapses
  them.
* `auslander_ellis_proximal` (**Auslander–Ellis Proximal Theorem, 1960**): every point `x` in a
  compact metric dynamical system `(X, T)` is proximal to a uniformly recurrent point
  `y ∈ orbitClosure T x`.

## References

* R. Ellis, *A semigroup associated with a transformation group*, Trans. AMS 94 (1960), 272–281.
* J. Auslander, *On the proximal relation in topological dynamics*, Proc. AMS 11 (1960), 890–895.
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press (1981), Ch. 8.
* M. Einsiedler & T. Ward, *Ergodic Theory with a view towards Number Theory*,
  Springer GTM 259 (2011), Ch. 1.
-/

namespace TruthMines.Core.Dynamics.TopologicalDynamics

open Filter Set Topology

section EllisSet

variable {X : Type*} [TopologicalSpace X]

/-- The underlying set of the Ellis enveloping semigroup of `T : X → X`: the closure of the
positive iterates `{T^[n + 1] | n : ℕ}` in the product topology on `X → X`. -/
def ellisSet (T : X → X) : Set (X → X) :=
  closure (Set.range (fun n : ℕ => T^[n + 1]))

theorem isClosed_ellisSet (T : X → X) : IsClosed (ellisSet T) :=
  isClosed_closure

theorem iterate_succ_mem_ellisSet (T : X → X) (n : ℕ) : T^[n + 1] ∈ ellisSet T :=
  subset_closure ⟨n, rfl⟩

theorem self_mem_ellisSet (T : X → X) : T ∈ ellisSet T :=
  iterate_succ_mem_ellisSet T 0

/-- The Ellis set `ellisSet T` of a continuous map `T` is closed under function composition. -/
theorem comp_mem_ellisSet {T : X → X} (hT : Continuous T) {p q : X → X}
    (hp : p ∈ ellisSet T) (hq : q ∈ ellisSet T) : p ∘ q ∈ ellisSet T := by
  have hleft : ∀ m : ℕ, T^[m + 1] ∘ q ∈ ellisSet T := fun m => by
    have himg : (fun r : X → X => T^[m + 1] ∘ r) '' ellisSet T ⊆ ellisSet T := by
      calc
        (fun r : X → X => T^[m + 1] ∘ r) '' closure (Set.range (fun n : ℕ => T^[n + 1]))
            ⊆ closure ((fun r : X → X => T^[m + 1] ∘ r) '' Set.range (fun n : ℕ => T^[n + 1])) :=
          image_closure_subset_closure_image (Pi.continuous_postcomp (hT.iterate (m + 1)))
        _ ⊆ closure (Set.range (fun n : ℕ => T^[n + 1])) := by
          refine closure_mono ?_
          rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
          refine ⟨m + n + 1, ?_⟩
          funext x
          change T^[m + n + 1 + 1] x = T^[m + 1] (T^[n + 1] x)
          rw [← Function.iterate_add_apply]
          congr 1
          omega
    exact himg ⟨q, hq, rfl⟩
  have hright : (fun r : X → X => r ∘ q) '' ellisSet T ⊆ ellisSet T := by
    calc
      (fun r : X → X => r ∘ q) '' closure (Set.range (fun n : ℕ => T^[n + 1]))
          ⊆ closure ((fun r : X → X => r ∘ q) '' Set.range (fun n : ℕ => T^[n + 1])) :=
        image_closure_subset_closure_image (Pi.continuous_precomp q)
      _ ⊆ closure (ellisSet T) := by
        refine closure_mono ?_
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        exact hleft m
      _ = ellisSet T := isClosed_closure.closure_eq
  exact hright ⟨p, hp, rfl⟩

end EllisSet

/-- The **Ellis enveloping semigroup** `EllisSemigroup T` of a continuous self-map `T : C(X, X)`,
defined as the pointwise closure of the positive iterates `{T^[n + 1] | n : ℕ}` (following the
standard Auslander/Ellis/Glasner convention for semigroups of positive iterates rather than forcing
the identity map) endowed with the subspace topology inherited from `X → X` (`Pi.topologicalSpace`)
and composition multiplication `(p * q) x = p (q x)`. -/
structure EllisSemigroup {X : Type*} [TopologicalSpace X] (T : C(X, X)) where
  /-- The underlying self-map of `X`. -/
  toFun : X → X
  /-- Membership in the pointwise closure of positive iterates of `T`. -/
  mem_ellisSet : toFun ∈ ellisSet T

namespace EllisSemigroup

variable {X : Type*} [TopologicalSpace X] {T : C(X, X)}

instance : CoeFun (EllisSemigroup T) (fun _ => X → X) :=
  ⟨EllisSemigroup.toFun⟩

@[ext]
theorem ext {p q : EllisSemigroup T} (h : ∀ x, p x = q x) : p = q := by
  cases p
  cases q
  congr
  funext x
  exact h x

theorem toFun_injective : Function.Injective (EllisSemigroup.toFun : EllisSemigroup T → (X → X)) := by
  intro p q h
  exact ext fun x => congrFun h x

/-- The `(n + 1)`-st iterate of `T` viewed as an element of `EllisSemigroup T`. -/
def ofIterate (T : C(X, X)) (n : ℕ) : EllisSemigroup T :=
  ⟨T^[n + 1], iterate_succ_mem_ellisSet T n⟩

@[simp]
theorem ofIterate_apply (T : C(X, X)) (n : ℕ) (x : X) : ofIterate T n x = T^[n + 1] x :=
  rfl

instance : Nonempty (EllisSemigroup T) :=
  ⟨ofIterate T 0⟩

instance : TopologicalSpace (EllisSemigroup T) :=
  TopologicalSpace.induced EllisSemigroup.toFun inferInstance

theorem isInducing_toFun (T : C(X, X)) :
    Topology.IsInducing (EllisSemigroup.toFun : EllisSemigroup T → (X → X)) :=
  ⟨rfl⟩

theorem isEmbedding_toFun (T : C(X, X)) :
    Topology.IsEmbedding (EllisSemigroup.toFun : EllisSemigroup T → (X → X)) :=
  ⟨isInducing_toFun T, toFun_injective⟩

theorem continuous_toFun (T : C(X, X)) :
    Continuous (EllisSemigroup.toFun : EllisSemigroup T → (X → X)) :=
  (isInducing_toFun T).continuous

theorem continuous_eval (T : C(X, X)) (x : X) :
    Continuous (fun p : EllisSemigroup T => p x) :=
  (continuous_apply x).comp (continuous_toFun T)

theorem range_toFun (T : C(X, X)) :
    Set.range (EllisSemigroup.toFun : EllisSemigroup T → (X → X)) = ellisSet T := by
  ext f
  constructor
  · rintro ⟨p, rfl⟩
    exact p.mem_ellisSet
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

instance [CompactSpace X] : CompactSpace (EllisSemigroup T) := by
  rw [← isCompact_univ_iff, (isEmbedding_toFun T).isCompact_iff, Set.image_univ, range_toFun]
  exact (isClosed_ellisSet T).isCompact

instance [T2Space X] : T2Space (EllisSemigroup T) :=
  (isEmbedding_toFun T).t2Space

instance : Semigroup (EllisSemigroup T) where
  mul p q := ⟨p.toFun ∘ q.toFun, comp_mem_ellisSet T.continuous p.mem_ellisSet q.mem_ellisSet⟩
  mul_assoc _ _ _ := rfl

@[simp]
theorem mul_apply (p q : EllisSemigroup T) (x : X) : (p * q) x = p (q x) :=
  rfl

/-- Right-multiplication `(· * q)` is continuous on `EllisSemigroup T` (making `EllisSemigroup T`
a right-topological semigroup in the sense matching Mathlib's
`exists_idempotent_of_compact_t2_of_continuous_mul_left`). -/
theorem continuous_mul_right (T : C(X, X)) (q : EllisSemigroup T) :
    Continuous (fun p : EllisSemigroup T => p * q) := by
  rw [(isInducing_toFun T).continuous_iff]
  exact (Pi.continuous_precomp q.toFun).comp (continuous_toFun T)

/-- **Ellis–Numakura Idempotent Existence in `EllisSemigroup T`** (directly reusing Mathlib's
`exists_idempotent_of_compact_t2_of_continuous_mul_left`). -/
theorem exists_idempotent [CompactSpace X] [T2Space X] (T : C(X, X)) :
    ∃ u : EllisSemigroup T, u * u = u :=
  exists_idempotent_of_compact_t2_of_continuous_mul_left (continuous_mul_right T)

/-- Every nonempty closed subsemigroup of `EllisSemigroup T` contains an idempotent (directly
reusing Mathlib's `exists_idempotent_in_compact_subsemigroup`). -/
theorem exists_idempotent_in_closed_subsemigroup [CompactSpace X] [T2Space X]
    {S : Set (EllisSemigroup T)} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) :
    ∃ u ∈ S, u * u = u :=
  exists_idempotent_in_compact_subsemigroup (continuous_mul_right T) S hSne hScl.isCompact hSmul

/-- A subset `I` of `EllisSemigroup T` is a left ideal if `p * q ∈ I` for all `p` and `q ∈ I`. -/
def IsLeftIdeal (I : Set (EllisSemigroup T)) : Prop :=
  ∀ p : EllisSemigroup T, ∀ q ∈ I, p * q ∈ I

/-- A minimal closed left ideal of `EllisSemigroup T`. -/
def IsMinimalLeftIdeal (I : Set (EllisSemigroup T)) : Prop :=
  I.Nonempty ∧ IsClosed I ∧ IsLeftIdeal I ∧
    ∀ J : Set (EllisSemigroup T), J.Nonempty → IsClosed J → IsLeftIdeal J → J ⊆ I → J = I

/-- Every nonempty closed left ideal of `EllisSemigroup T` contains a minimal closed left ideal. -/
theorem exists_isMinimalLeftIdeal_subset [CompactSpace X] {L : Set (EllisSemigroup T)}
    (hLne : L.Nonempty) (hLcl : IsClosed L) (hLideal : IsLeftIdeal L) :
    ∃ I ⊆ L, IsMinimalLeftIdeal I := by
  have hinv : IsInvariant (fun p : EllisSemigroup T => (p * ·)) L := fun p _ hq => hLideal p _ hq
  obtain ⟨I, hIL, hImin⟩ :=
    exists_isMinimalFamilySubsystem_subset (fun p : EllisSemigroup T => (p * ·)) hLne hLcl hinv
  exact ⟨I, hIL, hImin.1, hImin.2.1, fun p _ hq => hImin.2.2.1 p hq,
    fun J hJne hJcl hJideal hJI =>
      hImin.2.2.2 J hJne hJcl (fun p _ hq => hJideal p _ hq) hJI⟩

/-- `EllisSemigroup T` admits a minimal closed left ideal whenever `X` is compact. -/
theorem exists_isMinimalLeftIdeal [CompactSpace X] (T : C(X, X)) :
    ∃ I : Set (EllisSemigroup T), IsMinimalLeftIdeal I := by
  obtain ⟨I, _, hI⟩ := exists_isMinimalLeftIdeal_subset (T := T)
    Set.univ_nonempty isClosed_univ (fun _ _ _ => Set.mem_univ _)
  exact ⟨I, hI⟩

/-- Every minimal closed left ideal of `EllisSemigroup T` contains an idempotent. -/
theorem exists_idempotent_mem_isMinimalLeftIdeal [CompactSpace X] [T2Space X]
    {I : Set (EllisSemigroup T)} (hI : IsMinimalLeftIdeal I) :
    ∃ u ∈ I, u * u = u :=
  exists_idempotent_in_closed_subsemigroup hI.1 hI.2.1 fun p _ q hq => hI.2.2.1 p q hq

/-- Every element `p` of `EllisSemigroup T` maps `x` into `orbitClosure T x`. -/
theorem eval_mem_orbitClosure (p : EllisSemigroup T) (x : X) : p x ∈ orbitClosure T x := by
  have himg : (fun f : X → X => f x) '' ellisSet T ⊆ orbitClosure T x := by
    calc
      (fun f : X → X => f x) '' closure (Set.range (fun n : ℕ => T^[n + 1]))
          ⊆ closure ((fun f : X → X => f x) '' Set.range (fun n : ℕ => T^[n + 1])) :=
        image_closure_subset_closure_image (continuous_apply x)
      _ ⊆ closure (orbit T x) := by
        refine closure_mono ?_
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n + 1, rfl⟩
  exact himg ⟨p.toFun, p.mem_ellisSet, rfl⟩

/-- Every closed `T`-invariant subset `K` is preserved by all elements of `EllisSemigroup T`. -/
theorem eval_mem_of_isClosed_mapsTo {K : Set X} (hKcl : IsClosed K)
    (hKinv : Set.MapsTo T K K) (p : EllisSemigroup T) {x : X} (hx : x ∈ K) :
    p x ∈ K := by
  have hsub : ellisSet T ⊆ (fun f : X → X => f x) ⁻¹' K := by
    refine closure_minimal ?_ (hKcl.preimage (continuous_apply x))
    rintro _ ⟨n, rfl⟩
    exact hKinv.iterate (n + 1) hx
  exact hsub p.mem_ellisSet

/-- Evaluating a minimal closed left ideal `I` of `EllisSemigroup T` at any point `x` produces a
minimal subsystem of `(X, T)`. -/
theorem isMinimalSubsystem_eval_image [CompactSpace X] [T2Space X]
    {I : Set (EllisSemigroup T)} (hI : IsMinimalLeftIdeal I) (x : X) :
    IsMinimalSubsystem T ((fun p : EllisSemigroup T => p x) '' I) := by
  obtain ⟨hIne, hIcl, hIideal, hImin⟩ := hI
  refine ⟨hIne.image _, (hIcl.isCompact.image (continuous_eval T x)).isClosed, ?_, ?_⟩
  · rintro _ ⟨p, hpI, rfl⟩
    exact ⟨ofIterate T 0 * p, hIideal (ofIterate T 0) p hpI, rfl⟩
  · intro K hKne hKcl hKinv hKM
    let J : Set (EllisSemigroup T) := I ∩ (fun p : EllisSemigroup T => p x) ⁻¹' K
    have hJne : J.Nonempty := by
      obtain ⟨z, hzK⟩ := hKne
      obtain ⟨p, hpI, rfl⟩ := hKM hzK
      exact ⟨p, hpI, hzK⟩
    have hJcl : IsClosed J := hIcl.inter (hKcl.preimage (continuous_eval T x))
    have hJideal : IsLeftIdeal J := by
      intro p q ⟨hqI, hqxK⟩
      refine ⟨hIideal p q hqI, ?_⟩
      exact eval_mem_of_isClosed_mapsTo hKcl hKinv p hqxK
    have hJI : J = I := hImin J hJne hJcl hJideal Set.inter_subset_left
    refine Set.Subset.antisymm hKM ?_
    rintro _ ⟨p, hpI, rfl⟩
    rw [← hJI] at hpI
    exact hpI.2

end EllisSemigroup

section ProximalityAndAuslanderEllis

variable {X : Type*}

/-- Two points `x` and `y` in a metric dynamical system `(X, T)` are *proximal* if their positive
iterates come arbitrarily close to each other. -/
def IsProximal [MetricSpace X] (T : X → X) (x y : X) : Prop :=
  ∀ ε > 0, ∃ n ≥ 1, dist (T^[n] x) (T^[n] y) < ε

theorem isProximal_refl [MetricSpace X] (T : X → X) (x : X) : IsProximal T x x :=
  fun _ hε => ⟨1, le_rfl, by simpa using hε⟩

theorem isProximal_symm [MetricSpace X] {T : X → X} {x y : X} (h : IsProximal T x y) :
    IsProximal T y x := by
  intro ε hε
  obtain ⟨n, hn, hlt⟩ := h ε hε
  exact ⟨n, hn, by rwa [dist_comm]⟩

/-- Characterization of proximality via the Ellis enveloping semigroup: on a compact metric space,
`x` and `y` are proximal under `T` if and only if there exists `p ∈ EllisSemigroup ⟨T, hT⟩` with
`p x = p y`. -/
theorem isProximal_iff_exists_ellis_eq [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (x y : X) :
    IsProximal T x y ↔ ∃ p : EllisSemigroup ⟨T, hT⟩, p x = p y := by
  let Tc : C(X, X) := ⟨T, hT⟩
  constructor
  · intro hprox
    have hseq : ∀ k : ℕ, ∃ m : ℕ, dist (T^[m + 1] x) (T^[m + 1] y) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hn, hlt⟩ := hprox _ hpos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨m, hlt⟩
    choose m hm using hseq
    let f : ℕ → EllisSemigroup Tc := fun k => EllisSemigroup.ofIterate Tc (m k)
    obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (Filter.map f Filter.atTop)
    refine ⟨p, ?_⟩
    let g : EllisSemigroup Tc → ℝ := fun q => dist (q x) (q y)
    have hgcont : Continuous g :=
      (EllisSemigroup.continuous_eval Tc x).dist (EllisSemigroup.continuous_eval Tc y)
    have hcl : ClusterPt (g p) (Filter.map (g ∘ f) Filter.atTop) := by
      have := hp.map hgcont.continuousAt tendsto_map
      simpa [Filter.map_map] using this
    have htend : Tendsto (g ∘ f) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      dsimp only [Function.comp_apply, g, f, EllisSemigroup.ofIterate_apply]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : (1 / ε) < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h2 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hkpos]
        have h3 : 1 < ((k : ℝ) + 1) * ε := by
          have := (div_lt_iff₀ hε).mp h1
          linarith
        linarith
      exact lt_trans (hm k) h2
    have hgp0 : g p = 0 := eq_of_nhds_neBot (hcl.mono htend)
    exact dist_eq_zero.mp hgp0
  · rintro ⟨p, hpxy⟩ ε hε
    let z : X := p x
    let U : Set (X → X) :=
      (fun f : X → X => f x) ⁻¹' Metric.ball z (ε / 2) ∩
      (fun f : X → X => f y) ⁻¹' Metric.ball z (ε / 2)
    have hUopen : IsOpen U :=
      (Metric.isOpen_ball.preimage (continuous_apply x)).inter
        (Metric.isOpen_ball.preimage (continuous_apply y))
    have hpU : p.toFun ∈ U := by
      refine ⟨?_, ?_⟩
      · show dist (p x) z < ε / 2
        simp [z, half_pos hε]
      · show dist (p y) z < ε / 2
        simp [z, ← hpxy, half_pos hε]
    obtain ⟨_, hfU, ⟨n, rfl⟩⟩ := mem_closure_iff.mp p.mem_ellisSet U hUopen hpU
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
    have hx' : dist (T^[n + 1] x) z < ε / 2 := hfU.1
    have hy' : dist (T^[n + 1] y) z < ε / 2 := hfU.2
    calc
      dist (T^[n + 1] x) (T^[n + 1] y)
          ≤ dist (T^[n + 1] x) z + dist z (T^[n + 1] y) := dist_triangle _ _ _
      _ = dist (T^[n + 1] x) z + dist (T^[n + 1] y) z := by rw [dist_comm z]
      _ < ε / 2 + ε / 2 := add_lt_add hx' hy'
      _ = ε := add_halves ε

/-- **Auslander–Ellis Proximal Theorem (1960)**: for every point `x` in a compact metric
dynamical system `(X, T)`, there exists a uniformly recurrent point `y ∈ orbitClosure T x`
such that `x` and `y` are proximal under `T`. -/
theorem auslander_ellis_proximal [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (x : X) :
    ∃ y ∈ orbitClosure T x, IsUniformlyRecurrent T y ∧ IsProximal T x y := by
  let Tc : C(X, X) := ⟨T, hT⟩
  obtain ⟨I, hImin⟩ := EllisSemigroup.exists_isMinimalLeftIdeal Tc
  obtain ⟨u, huI, huidem⟩ := EllisSemigroup.exists_idempotent_mem_isMinimalLeftIdeal hImin
  refine ⟨u x, EllisSemigroup.eval_mem_orbitClosure u x, ?_, ?_⟩
  · have hM : IsMinimalSubsystem T ((fun p : EllisSemigroup Tc => p x) '' I) :=
      EllisSemigroup.isMinimalSubsystem_eval_image hImin x
    exact isUniformlyRecurrent_of_mem_isMinimalSubsystem hT hM ⟨u, huI, rfl⟩
  · rw [isProximal_iff_exists_ellis_eq hT]
    refine ⟨u, ?_⟩
    change u x = (u * u) x
    rw [huidem]

end ProximalityAndAuslanderEllis

end TruthMines.Core.Dynamics.TopologicalDynamics
