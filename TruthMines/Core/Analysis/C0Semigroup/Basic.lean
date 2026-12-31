/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Tactic.Linarith

/-!
# Strongly Continuous (`C₀`) Contraction Semigroups and Unbounded Linear Operators

This module defines strongly continuous (`C₀`) one-parameter semigroups of linear contractions on
Banach spaces over `𝕜` (`ℝ` or `ℂ`, via `[RCLike 𝕜]`), together with basic vocabulary for
unbounded linear operators `A : D →ₗ[𝕜] E` on a subspace domain `D : Submodule 𝕜 E` (a
sequential characterization `linearPMap_isClosed_iff_seq` of Mathlib's `LinearPMap.IsClosed`,
and the shifted operator `resolventMap A r = r • incl - A`).

## Main definitions

* `C0ContractionSemigroup 𝕜 E`: a strongly continuous one-parameter semigroup of linear
  contractions `T : ℝ≥0 → E →L[𝕜] E` with `T 0 = id`, `T (s + t) = T s ∘L T t`, `‖T t‖ ≤ 1`,
  and `Continuous (fun t : ℝ≥0 => T t x)` for every `x : E`.
* `linearPMap_isClosed_iff_seq f`: sequential characterization of Mathlib's `LinearPMap.IsClosed f`.
* `resolventMap A r`: the linear map `D →ₗ[𝕜] E` sending `x` to `(r : 𝕜) • (x : E) - A x`.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer (1983), Chapter 1, §1.2.
* K.-J. Engel & R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  GTM 194, Springer (2000), Chapter II, §1.
* L. C. Evans, *Partial Differential Equations* (2nd ed.), GSM 19, AMS (2010), Chapter 7, §7.4.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Analysis.C0Semigroup

open Filter Topology
open scoped NNReal

section SemigroupDef

/-- A strongly continuous (`C₀`) one-parameter semigroup of contractions on a normed `𝕜`-space `E`,
indexed by `t : ℝ≥0`: `T 0 = id`, `T (s + t) = T s ∘L T t`, `‖T t‖ ≤ 1`, and `t ↦ T t x` is
continuous for every `x : E`. -/
structure C0ContractionSemigroup (𝕜 : Type*) (E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The underlying family of bounded linear operators indexed by `t : ℝ≥0`. -/
  toFun : ℝ≥0 → E →L[𝕜] E
  /-- Identity at `t = 0`. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id 𝕜 E
  /-- Semigroup composition law `T (s + t) = T s ∘L T t`. -/
  map_add' : ∀ s t : ℝ≥0, toFun (s + t) = (toFun s).comp (toFun t)
  /-- Contraction bound `‖T t‖ ≤ 1` for all `t ≥ 0`. -/
  opNorm_le_one' : ∀ t : ℝ≥0, ‖toFun t‖ ≤ 1
  /-- Strong continuity: `t ↦ T t x` is continuous for every `x : E`. -/
  continuous_apply' : ∀ x : E, Continuous (fun t : ℝ≥0 => toFun t x)

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance : FunLike (C0ContractionSemigroup 𝕜 E) ℝ≥0 (E →L[𝕜] E) where
  coe := C0ContractionSemigroup.toFun
  coe_injective S T h := by cases S; cases T; congr

@[ext]
theorem C0ContractionSemigroup.ext {S T : C0ContractionSemigroup 𝕜 E}
    (h : ∀ t : ℝ≥0, S t = T t) : S = T :=
  DFunLike.ext S T h

namespace C0ContractionSemigroup

variable (T : C0ContractionSemigroup 𝕜 E)

@[simp]
theorem map_zero : T 0 = ContinuousLinearMap.id 𝕜 E :=
  T.map_zero'

@[simp]
theorem map_zero_apply (x : E) : T 0 x = x := by
  simp [T.map_zero]

theorem map_add (s t : ℝ≥0) : T (s + t) = (T s).comp (T t) :=
  T.map_add' s t

theorem map_add_apply (s t : ℝ≥0) (x : E) : T (s + t) x = T s (T t x) := by
  rw [T.map_add, ContinuousLinearMap.comp_apply]

theorem comp_comm (s t : ℝ≥0) : (T s).comp (T t) = (T t).comp (T s) := by
  rw [← T.map_add, add_comm, T.map_add]

theorem apply_comm (s t : ℝ≥0) (x : E) : T s (T t x) = T t (T s x) := by
  rw [← T.map_add_apply, add_comm, T.map_add_apply]

theorem opNorm_le_one (t : ℝ≥0) : ‖T t‖ ≤ 1 :=
  T.opNorm_le_one' t

theorem norm_apply_le (t : ℝ≥0) (x : E) : ‖T t x‖ ≤ ‖x‖ := by
  calc
    ‖T t x‖ ≤ ‖T t‖ * ‖x‖ := (T t).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (T.opNorm_le_one t) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

theorem continuous_apply (x : E) : Continuous (fun t : ℝ≥0 => T t x) :=
  T.continuous_apply' x

theorem continuous_apply_real (x : E) : Continuous (fun t : ℝ => T t.toNNReal x) :=
  (T.continuous_apply x).comp continuous_real_toNNReal

theorem map_add_real_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    T (s + t).toNNReal x = T s.toNNReal (T t.toNNReal x) := by
  rw [Real.toNNReal_add hs ht, T.map_add_apply]

theorem continuous_uncurry : Continuous (fun p : ℝ≥0 × E => T p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨t, x⟩ ε hε
  have hcont := Metric.continuous_iff.mp (T.continuous_apply x) t (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hT⟩ := hcont
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  intro ⟨s, y⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : dist (T s y) (T s x) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖T s (y - x)‖ ≤ ‖y - x‖ := T.norm_apply_le s (y - x)
      _ = dist y x := (dist_eq_norm y x).symm
      _ < ε / 2 := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have h2 : dist (T s x) (T t x) < ε / 2 :=
    hT s (lt_of_lt_of_le hdist.1 (min_le_left _ _))
  calc
    dist (T s y) (T t x) ≤ dist (T s y) (T s x) + dist (T s x) (T t x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

theorem continuous_uncurry_real : Continuous (fun p : ℝ × E => T p.1.toNNReal p.2) :=
  T.continuous_uncurry.comp (continuous_real_toNNReal.prodMap continuous_id)

theorem tendsto_apply_zero (x : E) :
    Tendsto (fun t : ℝ≥0 => T t x) (𝓝 0) (𝓝 x) := by
  simpa using (T.continuous_apply x).tendsto 0

theorem tendsto_apply_zero_real (x : E) :
    Tendsto (fun t : ℝ => T t.toNNReal x) (𝓝[≥] 0) (𝓝 x) := by
  have h := (T.continuous_apply_real x).tendsto 0
  rw [Real.toNNReal_zero, T.map_zero_apply] at h
  exact h.mono_left nhdsWithin_le_nhds

end C0ContractionSemigroup

end SemigroupDef

section UnboundedOperator

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Sequential characterization of Mathlib's `LinearPMap.IsClosed` for an unbounded linear
operator `f : E →ₗ.[𝕜] E` on a normed space. -/
theorem linearPMap_isClosed_iff_seq (f : E →ₗ.[𝕜] E) :
    f.IsClosed ↔
      ∀ (u : ℕ → f.domain) (x y : E),
        Tendsto (fun n => (u n : E)) atTop (𝓝 x) →
        Tendsto (fun n => f (u n)) atTop (𝓝 y) →
        ∃ hx : x ∈ f.domain, f ⟨x, hx⟩ = y := by
  rw [LinearPMap.IsClosed, isClosed_iff_frequently]
  constructor
  · intro hcl u x y hux huy
    have hmem : (x, y) ∈ (f.graph : Set (E × E)) := by
      apply hcl (x, y)
      have hprod : Tendsto (fun n => ((u n : E), f (u n))) atTop (𝓝 (x, y)) :=
        hux.prodMk_nhds huy
      exact hprod.frequently (Frequently.of_forall fun n =>
        (LinearPMap.mem_graph_iff f).mpr ⟨u n, rfl, rfl⟩)
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff f).mp hmem
    dsimp only at hz1 hz2
    have hx : x ∈ f.domain := hz1 ▸ z.2
    refine ⟨hx, ?_⟩
    have hz : (⟨x, hx⟩ : f.domain) = z := Subtype.ext hz1.symm
    rw [hz, hz2]
  · intro hseq ⟨x, y⟩ hfreq
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    rw [← mem_closure_iff_frequently, mem_closure_iff_seq_limit] at hfreq
    obtain ⟨v, hv_mem, hv_lim⟩ := hfreq
    have hv_ex : ∀ n, ∃ u : f.domain, (u : E) = (v n).1 ∧ f u = (v n).2 := fun n => by
      obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff f).mp (hv_mem n)
      exact ⟨u, hu1, hu2⟩
    choose u hu1 hu2 using hv_ex
    have hux : Tendsto (fun n => (u n : E)) atTop (𝓝 x) :=
      ((continuous_fst.tendsto (x, y)).comp hv_lim).congr fun n => (hu1 n).symm
    have huy : Tendsto (fun n => f (u n)) atTop (𝓝 y) :=
      ((continuous_snd.tendsto (x, y)).comp hv_lim).congr fun n => (hu2 n).symm
    obtain ⟨hx, hfx⟩ := hseq u x y hux huy
    exact ⟨⟨x, hx⟩, rfl, hfx⟩

/-- For a real parameter `r : ℝ` and an unbounded linear operator `A : D →ₗ[𝕜] E`, the shifted
linear operator `r I - A : D →ₗ[𝕜] E` sending `x ↦ (r : 𝕜) • (x : E) - A x`. -/
def resolventMap {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E) (r : ℝ) : D →ₗ[𝕜] E :=
  (r : 𝕜) • D.subtype - A

@[simp]
theorem resolventMap_apply {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E) (r : ℝ) (x : D) :
    resolventMap A r x = (r : 𝕜) • (x : E) - A x :=
  rfl

theorem resolventMap_apply_real {D : Submodule 𝕜 E} [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (A : D →ₗ[𝕜] E) (r : ℝ) (x : D) :
    resolventMap A r x = r • (x : E) - A x := by
  rw [resolventMap_apply, ← algebraMap_smul 𝕜 r (x : E), RCLike.algebraMap_eq_ofReal]

end UnboundedOperator

end TruthMines.Core.Analysis.C0Semigroup
