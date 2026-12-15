module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# One-sided planar Nikodym sets

The line through the base point p has horizontal coordinate
p₁ + t z(p) at height p₂ + t. We use open neighborhoods in the maximum
metric on the product of two real lines.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

abbrev Plane := ℝ × ℝ

def square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

lemma square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

lemma square_volume : volume square = 1 := by
  change (volume.prod volume) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = _
  rw [Measure.prod_prod]
  simp [Real.volume_Icc]

/-- A line is represented by (horizontal intercept, horizontal velocity). -/
def eval (l : Plane) (y : ℝ) := l.1 + y * l.2

def param (z : Plane → ℝ) (p : Plane) : Plane := (p.1 - p.2*z p, z p)

def ray (z : Plane → ℝ) (p : Plane) (t : ℝ) : Plane := (p.1+t*z p,p.2+t)

@[simp] lemma eval_param (z : Plane → ℝ) (p : Plane) (t : ℝ) :
    eval (param z p) (p.2+t) = (ray z p t).1 := by
  simp only [param, ray, eval]
  ring

def punctured (z : Plane → ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t ∈ Ioc (0:ℝ) 1, ray z p t = q}

def truncated (z : Plane → ℝ) (ε : ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t ∈ Icc ε 1, ray z p t = q}

structure IsNikodym (z : Plane → ℝ) : Prop where
  measurable : AEMeasurable z (volume.restrict square)
  null : volume (punctured z) = 0

lemma punctured_null {z : Plane → ℝ} (h : ∀ ε > 0, volume (truncated z ε) = 0) :
    volume (punctured z) = 0 := by
  apply measure_mono_null (t := ⋃ k : ℕ, truncated z (1 / ((k:ℝ)+1)))
  · rintro q ⟨p,hp,t,ht,rfl⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt ht.1
    exact mem_iUnion.mpr ⟨k,p,hp,t,⟨hk.le,ht.2⟩,rfl⟩
  exact measure_iUnion_null fun k => h _ (by positivity)

def area (z : Plane → ℝ) (ε δ : ℝ) := volume (thickening δ (truncated z ε))

def weighted (z : Plane → ℝ) (ε δ : ℝ) :=
  ENNReal.ofReal (log (1/δ)) * area z ε δ

lemma area_mono (z : Plane → ℝ) (ε : ℝ) {δ η : ℝ} (h : δ ≤ η) :
    area z ε δ ≤ area z ε η := measure_mono (thickening_mono h _)

lemma abs_fst {p q : Plane} {r : ℝ} (h : dist p q < r) : |p.1 - q.1| < r := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h
  exact h.1

lemma abs_snd {p q : Plane} {r : ℝ} (h : dist p q < r) : |p.2 - q.2| < r := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact h.2

lemma by_sections (S : Set Plane) (hS : MeasurableSet S) :
    volume S = ∫⁻ y : ℝ, volume {x : ℝ | (x,y) ∈ S} := Measure.prod_apply_symm hS

/-- Width times height, allowing the horizontal location to vary arbitrarily. -/
lemma area_by_width {S : Set Plane} (hm : MeasurableSet S) {a b C : ℝ} (hab : a ≤ b)
    (hy : ∀ q ∈ S, q.2 ∈ Icc a b)
    (hw : ∀ y : ℝ, volume {x : ℝ | (x,y) ∈ S} ≤ ENNReal.ofReal C) :
    volume S ≤ ENNReal.ofReal (C * (b-a)) := by
  rw [by_sections S hm]
  apply le_trans (b := ∫⁻ y : ℝ, (Icc a b).indicator (fun _ => ENNReal.ofReal C) y)
  · apply lintegral_mono
    intro y
    by_cases h : y ∈ Icc a b
    · simpa only [indicator_of_mem h] using hw y
    have H : {x : ℝ | (x,y) ∈ S} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => h (hy (x,y) hx)
    simp [H]
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.ofReal_mul' (sub_nonneg.mpr hab)]

end TruthMines.NikodymNeighborhoods
