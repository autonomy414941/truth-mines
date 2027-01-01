module

public import TruthMines.Results.CramerWold.Pareto

/-!
# One radial component and the bounds inherited by mixtures
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

namespace Sharp

open TruthMines.Core.Probability.ProbabilityMixtures

variable {d : ℕ} {s q t : ℝ} {μ ν : Measure (Space d)} {v : Space d}

structure Controlled (μ : Measure (Space d)) (s q t : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  tail : Tails μ q (t^q)
  int : Integrable (fun x : Space d => ‖x‖^q) μ
  bound : ∫ x, ‖x‖^q ∂μ ≤ t^q * (s/(s-q))

lemma Controlled.mix (h : Controlled μ s q t) (k : Controlled ν s q t) :
    Controlled (half μ ν) s q t := by
  have := h.prob
  have := k.prob
  refine ⟨inferInstance,?_,(h.int.add_measure k.int).smul_measure (by finiteness),?_⟩
  · intro r hr
    let A := {x : Space d | r ≤ ‖x‖}
    have he : (half μ ν).real A = (μ.real A + ν.real A)/2 := by
      rw [half,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
        ENNReal.toReal_ofNat,Measure.add_apply,ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)]
      unfold Measure.real
      ring
    rw [he]
    change r^q * ((μ.real {x | r ≤ ‖x‖} + ν.real {x | r ≤ ‖x‖})/2) ≤ _
    linarith [h.tail r hr,k.tail r hr]
  rw [half_integral_of_integrable h.int k.int]
  linarith [h.bound,k.bound]

def ray (s t : ℝ) (v : Space d) := (law s).map (fun r => (t*r) • v)

lemma ray_prob (hs : 1 < s) (t : ℝ) (v : Space d) : IsProbabilityMeasure (ray s t v) := by
  have := probability hs
  constructor
  rw [ray,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

lemma ray_size (hv : ‖v‖ ≤ 1) (ht : 0 < t) {r : ℝ} (hr : 1 ≤ r) :
    ‖(t*r) • v‖ ≤ t*r := by
  have hn := zero_le_one.trans hr
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hv

lemma ray_tail (hq : 1 < q) (hs : q < s) (ht : 0 < t) (hv : ‖v‖ ≤ 1) :
    Tails (ray s t v) q (t^q) := by
  have := probability (hq.trans hs)
  have := ray_prob (hq.trans hs) t v
  intro r hr
  rcases le_total r t with h|h
  · exact (mul_le_of_le_one_right (by positivity) measureReal_le_one).trans
      (Real.rpow_le_rpow hr.le h (by linarith))
  have hr' := (one_le_div ht).mpr h
  have he : (ray s t v).real {x | r ≤ ‖x‖} ≤ (law s).real (Ici (r/t)) := by
    rw [measureReal_def,ray,Measure.map_apply (by fun_prop)
      (measurableSet_le measurable_const (by fun_prop))]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [support (hq.trans hs)] with x hx
    intro hy
    rw [mem_Ici,div_le_iff₀ ht,mul_comm]
    exact le_trans hy (ray_size hv ht hx)
  rw [tail_eq (hq.trans hs) hr'] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (Real.rpow_le_rpow_of_exponent_le hr'
    (neg_le_neg hs.le))) (by positivity : 0 ≤ r^q)).trans_eq ?_
  rw [Real.rpow_neg (by positivity : 0 ≤ r/t),Real.div_rpow hr.le ht.le]
  field_simp

lemma ray_controlled (hq : 1 < q) (hs : q < s) (ht : 0 < t) (hv : ‖v‖ ≤ 1) :
    Controlled (ray s t v) s q t := by
  have h := hq.trans hs
  have hi := (pareto_int h hs).const_mul (t^q)
  have he : ∀ᵐ r ∂law s, ‖(t*r) • v‖^q ≤ t^q * r^q := by
    filter_upwards [support h] with r hr
    rw [← Real.mul_rpow ht.le (zero_le_one.trans hr)]
    exact Real.rpow_le_rpow (norm_nonneg _) (ray_size hv ht hr) (by linarith)
  have q0 : 0 < q := by linarith
  have hj : Integrable (fun r => ‖(t*r) • v‖^q) (law s) :=
    hi.mono' (by fun_prop) (by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)] using he)
  refine ⟨ray_prob h t v,ray_tail hq hs ht hv,?_,?_⟩
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hj
  rw [ray,integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono_ae hj hi he).trans_eq ?_
  rw [integral_const_mul,pareto_power h hs]

end Sharp

end TruthMines.CramerWold
