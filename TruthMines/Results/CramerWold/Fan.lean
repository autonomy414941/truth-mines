module

public import TruthMines.Results.CramerWold.Ray
public import TruthMines.Results.CramerWold.Cancellation

/-!
# Three rays whose projected linear terms cancel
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

variable {d : ℕ} {u v e : Space d} {s q t : ℝ}

def third (u v : Space d) := (-1/2:ℝ) • (u+v)

lemma third_norm (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖third u v‖ ≤ 1 := by
  rw [third,norm_smul,Real.norm_eq_abs]
  norm_num
  linarith [norm_add_le u v]

lemma third_neg (u v : Space d) : third (-u) (-v) = -third u v := by
  rw [third,third,← neg_add,smul_neg]

/-- Assign probabilities 1/4, 1/4, 1/2 to rays along u, v and −(u+v)/2. -/
def fan (s t : ℝ) (u v : Space d) :=
  half (half (ray s t u) (ray s t v)) (ray s t (third u v))

lemma fan_controlled (hq : 1 < q) (hs : q < s) (ht : 0 < t) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Controlled (fan s t u v) s q t :=
  ((ray_controlled hq hs ht hu).mix (ray_controlled hq hs ht hv)).mix
    (ray_controlled hq hs ht (third_norm hu hv))

lemma ray_int (hs : 1 < s) (p : Probe d) (t : ℝ) (u : Space d) :
    Integrable p.f (ray s t u) := by
  rw [ray,integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((first hs).const_mul t).norm.mul_const ‖u‖).mono' (by fun_prop)
    (ae_of_all _ fun r => ?_)
  exact (p.bound _).trans_eq (norm_smul (t*r) u)

lemma fan_integral (hs : 1 < s) (p : Probe d) (t : ℝ) (u v : Space d) :
    (∫ x, p.f x ∂fan s t u v) =
      ((∫ x, p.f x ∂ray s t u) + (∫ x, p.f x ∂ray s t v))/4 +
        (∫ x, p.f x ∂ray s t (third u v))/2 := by
  have ha := ray_int hs p t u
  have hb := ray_int hs p t v
  have hi : Integrable p.f (half (ray s t u) (ray s t v)) :=
    (ha.add_measure hb).smul_measure (by finiteness)
  rw [fan,half_integral_of_integrable hi (ray_int hs p t _),half_integral_of_integrable ha hb]
  ring

lemma ray_line (p : Scalar) (he : ‖e‖ = 1) (s t : ℝ) (u : Space d) :
    (∫ x, (p.probe he).f x ∂ray s t u) = response p s (t*⟪u,e⟫) := by
  rw [ray,integral_map (by fun_prop) (by fun_prop)]
  unfold response
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [Scalar.probe,real_inner_smul_left]
  ring_nf

lemma fan_gap (hs : 1 < s) (p : Scalar) (he : ‖e‖ = 1) (t : ℝ) (u v : Space d) :
    gap (fan s t u v) (fan s t (-u) (-v)) (p.probe he).f =
      (contrast p s (t*⟪u,e⟫) + contrast p s (t*⟪v,e⟫))/4 +
        contrast p s (t*⟪third u v,e⟫)/2 := by
  rw [gap,fan_integral hs,fan_integral hs,third_neg]
  simp only [ray_line,inner_neg_left,mul_neg,contrast]
  ring

theorem fan_peak [NeZero d] (hs : 1 < s) (ht : 0 < t) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    peak (fan s t u v) (fan s t (-u) (-v)) ≤ 4*t := by
  have : Nonempty (sphere (0:Space d) 1) := ⟨⟨e0 d,by simp [norm_e0]⟩⟩
  refine ciSup_le fun e => ciSup_le fun p => ?_
  have he : ‖e.val‖ = 1 := by simp
  have hb {w : Space d} (hw : ‖w‖ ≤ 1) : |⟪w,e.val⟫| ≤ 1 := by
    exact (abs_real_inner_le_norm ..).trans (by simpa [he] using hw)
  have ha := contrast_error p hs ht (hb hu)
  have hc := contrast_error p hs ht (hb hv)
  have hd := contrast_error p hs ht (hb (third_norm hu hv))
  change |gap _ _ (p.probe he).f| ≤ _
  rw [fan_gap hs,abs_le]
  rw [abs_le] at ha hc hd
  rw [third,real_inner_smul_left,inner_add_left] at hd ⊢
  constructor <;> linarith

end Sharp

end TruthMines.CramerWold
