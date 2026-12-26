module

public import TruthMines.Results.NegativeSimplex.FinitePlan
public import TruthMines.Results.NegativeSimplex.Mixture

/-!
# From bounded continuous tests to a coupling
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Finset
variable {μ ν : Measure E} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Only bounded continuous potentials are needed. -/
structure Potential (f : E → ℝ) (C : ℝ) : Prop where
  cont : Continuous f
  bound : ∀ x, |f x| ≤ C

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem Potential.int {f : E → ℝ} {C : ℝ} (hf : Potential f C) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound hf.cont.aestronglyMeasurable C (ae_of_all _ fun x => hf.bound x)

private def extend [Nonempty ι] (A : Grid μ ι) (a : ι → ℝ) (C : ℝ) (x : E) :=
  max (-C) (univ.sup' univ_nonempty fun i => a i - ‖x-A.x i‖^2)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem extend_test [Nonempty ι] (A : Grid μ ι) (a : ι → ℝ) {C : ℝ}
    (hc : 0 ≤ C) (ha : ∀ i, a i ≤ C) : Potential (extend A a C) C := by
  constructor
  · exact continuous_const.max (Continuous.finset_sup'_apply
      (f := fun i x => a i - ‖x-A.x i‖^2) _ fun _ _ => by fun_prop)
  · intro x
    rw [extend, abs_le]
    exact ⟨le_max_left .., max_le (by linarith)
      ((sup'_le_iff ..).mpr fun i _ => (sub_le_self _ (sq_nonneg _)).trans (ha i))⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem extend_mean [Nonempty ι] (A : Grid μ ι) (a : ι → ℝ) {C : ℝ}
    (ha : Potential (extend A a C) C) :
    (∑ i, A.p i * a i) ≤ (∫ x, extend A a C x ∂μ) + 1 := by
  have := A.prob
  let f := extend A a C
  have hi (i) : Integrable f (A.part i) := ha.int
  have he (i) : a i ≤ (∫ x, f x ∂A.part i) + (∫ x, ‖x-A.x i‖^2 ∂A.part i) := by
    rw [← integral_add (hi i) (A.finite i)]
    have hh := integral_mono (integrable_const (a i)) ((hi i).fun_add (A.finite i))
      fun x => sub_le_iff_le_add.mp
        ((le_sup' (s := univ) (fun j => a j - ‖x-A.x j‖^2) (mem_univ i)).trans
          (le_max_right (-C) _))
    simpa using hh
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (he i) (A.nonneg i)
  simp only [mul_add, sum_add_distrib] at hh
  refine hh.trans (add_le_add (le_of_eq ?_) A.error)
  have heq : (∫ x, f x ∂μ) = ∑ i, A.p i * (∫ x, f x ∂A.part i) := by
    conv_lhs => rw [← A.mix]
    rw [integral_finsetSum_measure (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
    simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (A.nonneg _), smul_eq_mul]
  exact heq.symm

def Dual (μ ν : Measure E) (m : E) (L : ℝ) : Prop :=
  ∀ (C : ℝ) (f g : E → ℝ), 0 ≤ C → Potential f C → Potential g C →
    (∀ x y, f x + g y ≤ ‖y-x-m‖^2) → (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ L

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem discrete_dual [Nonempty ι] [Nonempty κ] (A : Grid μ ι) (D : Grid ν κ)
    {m : E} {L : ℝ} (h : Dual μ ν m L) (a : ι → ℝ) (b : κ → ℝ)
    (hc : ∀ i j, a i + b j ≤ ‖D.x j-A.x i-m‖^2 / 3) :
    (∑ i, A.p i * a i) + (∑ j, D.p j * b j) ≤ L + 2 := by
  let C := (∑ i, |a i|) + ∑ j, |b j|
  have hC : 0 ≤ C := by unfold C; positivity
  have ha := extend_test A a hC fun i => (le_abs_self _).trans
    ((single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hb := extend_test D b hC fun j => (le_abs_self _).trans
    ((single_le_sum (f := fun k => |b k|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (le_add_of_nonneg_left (by positivity)))
  have hh := h C _ _ hC ha hb (by
    intro x y
    have hu := (abs_le.mp (ha.bound x)).2
    have hv := (abs_le.mp (hb.bound y)).2
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => a i - ‖x-A.x i‖^2)
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun j => b j - ‖y-D.x j‖^2)
    simp only [extend, hi, hj] at hu hv ⊢
    have hw := triple (A.x i) (D.x j) x y m
    rw [norm_sub_rev (A.x i), norm_sub_rev (D.x j)] at hw
    rcases max_choice (-C) (a i - ‖x-A.x i‖^2) with h₁ | h₁ <;>
      rcases max_choice (-C) (b j - ‖y-D.x j‖^2) with h₂ | h₂ <;>
      rw [h₁, h₂] <;> linarith [sq_nonneg ‖y-x-m‖, hc i j])
  linarith [extend_mean A a ha, extend_mean D b hb]

/-- A constant loss suffices because the transport cost has been centered. -/
theorem plan_of_dual [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {m : E} {L : ℝ} (h : Dual μ ν m L) :
    ∃ P : Measure (E × E), MeasurePreserving Prod.fst P μ ∧ MeasurePreserving Prod.snd P ν ∧
      (∫ z, ‖z.2-z.1-m‖^2 ∂P) ≤ 9 * L + 24 := by
  obtain ⟨s,⟨A⟩⟩ := grid_exists hμ
  obtain ⟨r,⟨D⟩⟩ := grid_exists hν
  have hs : Nonempty s := by
    by_contra! h
    simpa using A.total
  have hr : Nonempty r := by
    by_contra! h
    simpa using D.total
  obtain ⟨w,hw,hrow,hcol,hcost⟩ := finite_plan A.nonneg D.nonneg A.total D.total
    (discrete_dual A D h)
  obtain ⟨P,hP,hQ,hc⟩ := assemble A D w hw hrow hcol m
  refine ⟨P,hP,hQ,hc.trans ?_⟩
  simp only [← mul_div_assoc, ← sum_div] at hcost
  linarith
