module

public import TruthMines.Results.NikodymNeighborhoods.Density

/-!
# The horizontal tubes and their first moment
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

variable {v z : Plane → ℝ} {ε δ : ℝ} {p q : Plane}

def tube (v : Plane → ℝ) (ε δ : ℝ) (p : Plane) : Set Plane :=
  {u | u.2 ∈ Icc (p.2+ε) (p.2+1) ∧ |u.1-eval (param v p) u.2| < δ}

lemma tube_joint (hv : Measurable v) (ε δ : ℝ) :
    MeasurableSet {a : Plane × Plane | a.2 ∈ tube v ε δ a.1} := by
  have hm : Measurable (fun a : Plane × Plane =>
      |a.2.1-eval (param v a.1) a.2.2|) := by unfold eval param; fun_prop
  have ha : Measurable (fun a : Plane × Plane => a.1.2 + ε) := by fun_prop
  have hb : Measurable (fun a : Plane × Plane => a.1.2 + 1) := by fun_prop
  have hy : Measurable (fun a : Plane × Plane => a.2.2) := by fun_prop
  exact ((measurableSet_le ha hy).inter (measurableSet_le hy hb)).inter
    (measurableSet_lt hm measurable_const)

lemma tube_measurable (v : Plane → ℝ) (ε δ : ℝ) (p : Plane) :
    MeasurableSet (tube v ε δ p) := by
  have hm : Measurable (fun u : Plane => |u.1-eval (param v p) u.2|) := by
    unfold eval
    fun_prop
  exact (measurableSet_Icc.preimage measurable_snd).inter
    (measurableSet_lt hm measurable_const)

lemma tube_area (v : Plane → ℝ) (p : Plane) {ε δ : ℝ} (he : ε ≤ 1) :
    volume (tube v ε δ p) = ENNReal.ofReal (2*δ*(1-ε)) := by
  rw [by_sections _ (tube_measurable ..)]
  have hs : ∀ y : ℝ, volume {x : ℝ | (x,y) ∈ tube v ε δ p} =
      (Icc (p.2+ε) (p.2+1)).indicator (fun _ => ENNReal.ofReal (2*δ)) y := by
    intro y
    by_cases h : y ∈ Icc (p.2+ε) (p.2+1)
    · rw [indicator_of_mem h]
      let c := eval (param v p) y
      have hh : {x : ℝ | (x,y) ∈ tube v ε δ p} = Ioo (c-δ) (c+δ) := by
        ext x
        change (y ∈ Icc (p.2+ε) (p.2+1) ∧ |x-c| < δ) ↔ _
        rw [and_iff_right h, abs_lt, mem_Ioo]
        constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
      rw [hh,Real.volume_Ioo,show c+δ-(c-δ) = 2*δ by ring]
    rw [indicator_of_notMem h]
    exact measure_mono_null (t := ∅) (fun _ hx => (h hx.1).elim) measure_empty
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Icc,lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc,show p.2+1-(p.2+ε) = 1-ε by ring, ← ENNReal.ofReal_mul' (by linarith)]

lemma tube_subset (hp : p ∈ square) (hv : z p = v p) (h : q ∈ tube v ε δ p) :
    q ∈ thickening δ (truncated z ε) := by
  obtain ⟨⟨hl,hu⟩,hd⟩ := h
  have ht : q.2 - p.2 ∈ Icc ε 1 := ⟨by linarith, by linarith⟩
  apply mem_thickening_iff.mpr
  refine ⟨ray z p (q.2-p.2),⟨p,hp,_,ht,rfl⟩,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
    ← eval_param, add_sub_cancel]
  have hpos := (abs_nonneg _).trans_lt hd
  constructor
  · simpa only [param,hv] using hd
  simp [ray,hpos]

end TruthMines.Results.NikodymNeighborhoods
