module

public import TruthMines.Results.NegativeSimplex.Link
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Conditioning an independent sample on one distinguished observation
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ]

def iid (ι : Type*) [Fintype ι] (μ : Measure α) := Measure.pi fun _ : ι => μ

instance : IsProbabilityMeasure (iid ι μ) := by unfold iid; infer_instance

private def refresh (i : ι) (z : α × (ι → α)) := Function.update z.2 i z.1

private theorem refresh_law (i : ι) :
    MeasurePreserving (refresh i) (μ.prod (iid ι μ)) (iid ι μ) := by
  have hm : Measurable (refresh (α := α) i) := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · simp [hj, refresh]; exact measurable_fst
    simp only [refresh, Function.update_of_ne hj]
    fun_prop
  refine ⟨hm, Eq.symm (Measure.pi_eq (fun s hs => ?_))⟩
  let A (j : ι) := if j = i then Set.univ else s j
  have he : refresh i ⁻¹' (Set.univ.pi s) = (s i) ×ˢ (Set.univ.pi A) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, refresh]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · simp [A,hj]
      simpa [A,hj] using h j
    rintro ⟨h,h'⟩ j
    by_cases hj : j = i
    · simpa [hj]
    simpa [A,hj] using h' j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod, iid,
    Measure.pi_pi, ← mul_prod_erase _ (fun j => μ (s j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => μ (A j)) (mem_univ i), show μ (A i) = 1 by simp [A], one_mul]
  congr 1
  exact prod_congr rfl fun j hj => by simp [A, ne_of_mem_erase hj]

/-- At the winning index the other observations must independently pass a test
depending on that observation. The identity also gives integrability on the right. -/
theorem record_integral (i : ι) (R : α → α → ℝ) (hr : ∀ x, R x x = 1)
    (g : α → ℝ) {H : (ι → α) → ℝ} (hi : Integrable H (iid ι μ)) (hm : Measurable H)
    (he : ∀ x, H x = g (x i) * ∏ j, R (x i) (x j)) :
    let k (x) := g x * (∫ y, R x y ∂μ)^(Fintype.card ι - 1)
    Integrable k μ ∧ (∫ z, H z ∂iid ι μ) = ∫ x, k x ∂μ := by
  intro k
  have hu : Integrable (fun z => H (refresh i z)) (μ.prod (iid ι μ)) :=
    (refresh_law i).integrable_comp_of_integrable hi
  have hw (x : α) : (∫ y, H (refresh i (x,y)) ∂iid ι μ) = k x := by
    let r (j : ι) (y : α) := if j = i then 1 else R x y
    have hh (y : ι → α) : H (refresh i (x,y)) = g x * ∏ j, r j (y j) := by
      rw [he]
      simp only [refresh, Function.update_self]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i <;> simp [r,hj,hr]
    simp_rw [hh]
    rw [integral_const_mul, iid, integral_fintype_prod_eq_prod r, ← mul_prod_erase _
      (fun j => ∫ y, r j y ∂μ) (mem_univ i), show (∫ y, r i y ∂μ) = 1 by simp [r], one_mul]
    have hr' : (∏ j ∈ univ.erase i, ∫ y, r j y ∂μ) =
        ∏ _j ∈ univ.erase i, ∫ y, R x y ∂μ :=
      prod_congr rfl fun j hj => by simp [r, ne_of_mem_erase hj]
    rw [hr', prod_const, card_erase_of_mem (mem_univ i), card_univ]
  have h := hu.integral_prod_left
  rw [← expect_map (refresh_law i) hm, integral_prod _ hu]
  simp_rw [hw] at h ⊢
  exact ⟨h,trivial⟩
