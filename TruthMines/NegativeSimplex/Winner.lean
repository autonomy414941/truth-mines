module

public import TruthMines.NegativeSimplex.Lower

/-!
# Exchangeability of the Gaussian winner
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- Largest coordinate among independent scores. -/
def top (x : V) := peak (fun i => x i)

/-- The regular simplex cones, ignoring their null common boundaries. -/
def simplex (i : ι) (x : V) : ℝ := if top x = x i then 1 else 0

def topSquare (ι : Type*) [Fintype ι] [Nonempty ι] :=
  ∫ x : EuclideanSpace ℝ ι, top x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)

omit [DecidableEq ι] in
theorem top_cont : Continuous (top (ι := ι)) :=
  continuous_peak.comp (continuous_pi fun i => by fun_prop)

omit [DecidableEq ι] in
theorem top_eq (x : V) : ∃ i, top x = x i := peak_attains _

omit [DecidableEq ι] in
theorem le_top (x : V) (i : ι) : x i ≤ top x := peak_ge _ _

omit [Nonempty ι] in
theorem coord_dot (i : ι) (x : V) : ⟪e i,x⟫ = x i := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

omit [DecidableEq ι] in
theorem top_lp {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (top (ι := ι)) p G := by
  apply (IsGaussian.memLp_id G p hp).mono top_cont.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  obtain ⟨i,hi⟩ := top_eq x
  rw [hi]
  exact PiLp.norm_apply_le x i

omit [DecidableEq ι] in
theorem top_sq_int : Integrable (fun x : V => top x ^ 2) G :=
  (memLp_two_iff_integrable_sq top_cont.aestronglyMeasurable).mp (top_lp (by norm_num))

omit [DecidableEq ι] in
theorem simplex_cell (i : ι) : Cell (simplex i) := by
  refine ⟨Measurable.ite (measurableSet_eq_fun top_cont.measurable (by fun_prop))
    measurable_const measurable_const, fun x => ?_, fun x => ?_⟩ <;>
      unfold simplex <;> split <;> norm_num

omit [Nonempty ι] in
private theorem distinct (i j : ι) (hij : i ≠ j) : ∀ᵐ x : V ∂G, x i ≠ x j := by
  let L : StrongDual ℝ V := InnerProductSpace.toDual ℝ V (e i - e j)
  have he (x : V) : L x = x i - x j := by
    simp only [L, InnerProductSpace.toDual_apply_apply, inner_sub_left, coord_dot]
  have hn : ‖L‖^2 = 2 := by
    unfold L
    rw [LinearIsometryEquiv.norm_map, norm_sub_sq_real,
      (e).orthonormal.inner_eq_zero hij, (e).norm_eq_one, (e).norm_eq_one]
    norm_num
  have hh : (G).map L = gaussianReal 0 2 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      hn]
    norm_num
  have hz : (G).map L {0} = 0 := by
    rw [hh]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 2) (by norm_num)
    exact measure_singleton _
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hz
  rw [ae_iff]
  simpa [Set.preimage, he, sub_eq_zero] using hz

theorem simplex_partition : Partition (simplex (ι := ι)) := by
  refine ⟨simplex_cell, ?_⟩
  have hh : ∀ᵐ x : V ∂G, ∀ i j : ι, i ≠ j → x i ≠ x j := by
    simp only [ae_all_iff]
    exact distinct
  filter_upwards [hh] with x hx
  obtain ⟨i,hi⟩ := top_eq x
  rw [sum_eq_single i]
  · simp [simplex, hi]
  · intro j _ hj
    simp [simplex, hi, hx i j hj.symm]
  · simp

omit [DecidableEq ι] [Nonempty ι] in
theorem permute (p : Equiv.Perm ι) (x : V) (i : ι) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p x) (p i) = x i := by
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp

omit [DecidableEq ι] in
theorem perm_top (p : Equiv.Perm ι) (x : V) :
    top (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p x) = top x := by
  obtain ⟨i,hi⟩ := top_eq (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p x)
  obtain ⟨k,rfl⟩ := p.surjective i
  obtain ⟨j,hj⟩ := top_eq x
  rw [permute] at hi
  rw [hi]
  apply le_antisymm (le_top _ _)
  rw [hj, ← permute p x j]
  exact (le_top _ _).trans_eq hi

omit [DecidableEq ι] in
theorem perm_cell (p : Equiv.Perm ι) (x : V) (i : ι) :
    simplex (p i) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p x) = simplex i x := by
  simp only [simplex, perm_top, permute]

omit [DecidableEq ι] [Nonempty ι] in
theorem change_coords (T : V ≃ₗᵢ[ℝ] V) (f : V → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂G) = ∫ x, f (T x) ∂G := by
  rw [← integral_map T.continuous.aemeasurable hf.aestronglyMeasurable, stdGaussian_map]
