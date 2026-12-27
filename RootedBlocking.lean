module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Gauge roots in a normalized lattice block kernel

At fixed input, two choices of the root in each block may rotate the
output by an input-dependent gauge. Each kernel is equivariant for
its own lifting of the gauge group. Orbit integration shows that their
full marginals agree pointwise.
-/

@[expose] public section
namespace RootedBlocking
open MeasureTheory
noncomputable section

variable {U V G : Type*} [MeasurableSpace U] [MeasurableSpace G]
  [Group G] [MeasurableMul G] [MulAction G V]
  (μ : Measure U) [SFinite μ] (γ : Measure G) [IsProbabilityMeasure γ]
  [γ.IsMulLeftInvariant]

def marginal (k : U → V → ℝ) (v : V) := ∫ u, k u v ∂μ

structure Lift (k : U → V → ℝ) where
  transform : G → U ≃ᵐ U
  preserves : ∀ g, MeasurePreserving (transform g) μ μ
  covariant : ∀ g u v, k (transform g u) v = k u (g • v)
  joint : ∀ v, Integrable (Function.uncurry fun (u : U) (g : G) => k u (g • v)) (μ.prod γ)

variable {μ γ} {k k' : U → V → ℝ}

omit [MeasurableMul G] [SFinite μ] [IsProbabilityMeasure γ] [γ.IsMulLeftInvariant] in
theorem invariant (h : Lift μ γ k) (g : G) (v : V) :
    marginal μ k (g • v) = marginal μ k v := by
  unfold marginal
  simp_rw [← h.covariant]
  exact (h.preserves g).integral_comp' (fun u => k u v)

omit [MeasurableMul G] [γ.IsMulLeftInvariant] in
theorem orbit_formula (h : Lift μ γ k) (v : V) :
    (∫ u, ∫ g, k u (g • v) ∂γ ∂μ) = marginal μ k v := by
  rw [integral_integral_swap (h.joint v)]
  change (∫ g, marginal μ k (g • v) ∂γ) = _
  simp_rw [invariant h]
  simp

/-- There is no independence hypothesis on the change of frame. -/
theorem reroot (h : Lift μ γ k) (h' : Lift μ γ k') (r : U → G)
    (changeFrame : ∀ u v, k' u v = k u (r u • v)) (v : V) :
    marginal μ k' v = marginal μ k v := by
  rw [← orbit_formula h', ← orbit_formula h]
  apply integral_congr_ae
  filter_upwards with u
  simp_rw [changeFrame, ← mul_smul]
  exact integral_mul_left_eq_self (fun g : G => k u (g • v)) (r u)

/-- Normalization is applied before taking the sector projection. -/
theorem mass [MeasurableSpace V] (ν : Measure V) [SFinite ν]
    (f : U → ℝ) (K : U → V → ℝ)
    (h : Integrable (Function.uncurry fun u v => f u * K u v) (μ.prod ν))
    (hK : ∀ u, ∫ v, K u v ∂ν = 1) :
    (∫ v, marginal μ (fun u v => f u * K u v) v ∂ν) = ∫ u, f u ∂μ := by
  unfold marginal
  rw [← integral_integral_swap h]
  simp_rw [integral_const_mul, hK, mul_one]


/-- A pair of finite-volume densities, separately in the two flux sectors. -/
structure Stage where
  space : Type
  measurable : MeasurableSpace space
  haar : @Measure space measurable
  finite : @IsFiniteMeasure space measurable haar
  field : Bool → space → ℝ

attribute [instance] Stage.measurable Stage.finite

def Stage.Z (s : Stage) : ℝ :=
  ((∫ u, s.field false u ∂s.haar) + (∫ u, s.field true u ∂s.haar)) / 2

/-- Each step removes the same scalar for both twists in a given shape. -/
structure Block (s t : Stage) (r : ℝ) where
  K : Bool → s.space → t.space → ℝ
  prob : ∀ k u, ∫ v, K k u v ∂t.haar = 1
  int : ∀ k, Integrable (Function.uncurry fun u v => s.field k u * K k u v)
    (s.haar.prod t.haar)
  push : ∀ k v, marginal s.haar (fun u v => s.field k u * K k u v) v =
    Real.exp r * t.field k v

theorem Block.transfer {s t : Stage} {r : ℝ} (h : Block s t r) :
    s.Z = Real.exp r * t.Z := by
  have hk (k : Bool) :
      (∫ u, s.field k u ∂s.haar) = Real.exp r * ∫ v, t.field k v ∂t.haar := by
    rw [← mass t.haar (s.field k) (h.K k) (h.int k) (h.prob k)]
    simp_rw [h.push, integral_const_mul]
  unfold Stage.Z
  rw [hk false, hk true]; ring

def defect (s t : Stage) := 2 * Real.log s.Z - Real.log t.Z

theorem cascade (A B : ℕ → Stage) (α β e : ℕ → ℝ) (n : ℕ)
    (hA : ∀ i, i < n → Block (A i) (A (i+1)) (α i))
    (hB : ∀ i, i < n → Block (B i) (B (i+1)) (β i))
    (hpa : ∀ i, 0 < (A i).Z) (hpb : ∀ i, 0 < (B i).Z)
    (he : ∀ i < n, |2*α i-β i| ≤ e i) :
    |defect (A 0) (B 0) - defect (A n) (B n)| ≤ ∑ i ∈ Finset.range n, e i := by
  rw [← Finset.sum_range_sub' (fun i => defect (A i) (B i)) n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have ha := (hA i (Finset.mem_range.mp hi)).transfer
  have hb := (hB i (Finset.mem_range.mp hi)).transfer
  unfold defect
  rw [ha,hb,Real.log_mul (Real.exp_pos _).ne' (hpa _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hpb _).ne', Real.log_exp, Real.log_exp]
  convert he i (Finset.mem_range.mp hi) using 2
  ring


/-- A final determinant estimate plus a summable scalar error suffices
for the projected ratio on the original, unblocked volumes. -/
theorem criterion (A B : ℕ → Stage) (α β e : ℕ → ℝ) (n : ℕ)
    (hA : ∀ i, i < n → Block (A i) (A (i+1)) (α i))
    (hB : ∀ i, i < n → Block (B i) (B (i+1)) (β i))
    (hpa : ∀ i, 0 < (A i).Z) (hpb : ∀ i, 0 < (B i).Z)
    (he : ∀ i < n, |2*α i-β i| ≤ e i)
    {G r : ℝ} (hterm : defect (A n) (B n) ≤ G+r)
    (hfree : G ≤ 19/10000) (herr : r + ∑ i ∈ Finset.range n, e i ≤ 9/100000) :
    (A 0).Z ^ 2 ≤ (1 + 1/500) * (B 0).Z := by
  have hi := (abs_le.mp (cascade A B α β e n hA hB hpa hpb he)).2
  have hp : (0:ℝ) < 1+1/500 := by norm_num
  have h : defect (A 0) (B 0) ≤ Real.log (1+1/500) := by
    linarith [Real.one_sub_inv_le_log_of_pos hp]
  rw [← Real.log_le_log_iff (pow_pos (hpa 0) _) (mul_pos hp (hpb 0)),
    Real.log_pow, Real.log_mul hp.ne' (hpb 0).ne']
  unfold defect at h
  norm_num
  linarith

end
end RootedBlocking
