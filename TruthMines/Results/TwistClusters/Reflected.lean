module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Parameters
public import TruthMines.Results.TwistClusters.Crude
public import TruthMines.Results.TwistClusters.Translation

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line height_add)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Reflection at distance H/(2 log Q) from the axis -/

open HybridDensity.LogFree
open scoped ComplexConjugate

variable {d m r : ℕ} {F : Family d} {P : Cutoff} {S : Finset Twist}
  {H Q τ ν t v R B : ℝ}

def Axis (F : Family d) (P : Cutoff) (S : Finset Twist) (Q t H : ℝ) (m r : ℕ) (B : ℝ) :=
  ∀ v u : ℝ, ‖vec S (fun i => G F P Q u i (line (abscissa H Q) (t+v)))‖ ≤
    B * Q * (1+|v|)^r * (1+|u|)^m

private theorem conductor (h : Scale H Q) (hτ : 0 ≤ τ) (hν : τ < ν)
    (ht : |t| ≤ Q^τ) (hv : |v| ≤ Q^ν) {i : Twist} (hi : (i.q:ℝ) ≤ Q) (y : ℝ) :
    ((i.q:ℝ) * (1+|t+v+y|)) ^ ((d:ℝ)*(alpha H Q/2)) ≤
      3^d * Real.exp (conductorExponent d ν * H) * (1+|y|)^d := by
  have hQ : 1 ≤ Q := by linarith [h.large]
  have hp : 0 < Q := by linarith
  have h1 : 1 ≤ Q^ν := Real.one_le_rpow hQ (hτ.trans hν.le)
  have h2 : 1+|t+v| ≤ 3*Q^ν := by
    linarith [abs_add_le t v,ht.trans (Real.rpow_le_rpow_of_exponent_le hQ hν.le)]
  have h3 : (i.q:ℝ) * (1+|t+v+y|) ≤
      (3 * (1+|y|)) * Q^(1+ν) := by
    refine (mul_le_mul hi (height_add _ _) (by positivity) hp.le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (by positivity)) hp.le).trans ?_
    rw [Real.rpow_add hp,Real.rpow_one]
    exact le_of_eq (by ring)
  have ha := h.step
  refine (Real.rpow_le_rpow (by positivity) h3 (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have h4 : (3 * (1+|y|)) ^ ((d:ℝ)*(alpha H Q/2)) ≤
      (3 * (1+|y|)) ^ (d:ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y])
      (mul_le_of_le_one_right (by positivity) (by linarith [h.small]))
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  rw [mul_pow,← Real.rpow_mul hp.le,Real.rpow_def_of_pos hp]
  have he : Real.log Q * ((1+ν)*((d:ℝ)*(alpha H Q/2))) = conductorExponent d ν * H := by
    unfold conductorExponent
    linear_combination ((d:ℝ)*(1+ν)/2)*h.cancel
  rw [he]
  exact le_of_eq (by ring)

theorem reflected (hf : F.Admissible) (hr : reflects F R (1/2)) (hR : 1 ≤ R)
    (h : Scale H Q) (hτ : 0 ≤ τ) (hν : τ < ν) (ht : |t| ≤ Q^τ) (hv : |v| ≤ Q^ν)
    (hb : Budget F S Q) (hB : 0 ≤ B) (hbound : Axis F P S Q t H m r B) (u y : ℝ) :
    ‖vec S (fun i => G F P Q u i
      (line (abscissa H Q) (t+v) + line (-alpha H Q) y))‖ ≤
    (reflectionCost d ν R H * translationCost P m H * (B * Q * (1+|v|)^r * (1+|u|)^m)) * (1+|y|)^(d+r) := by
  let w := line (abscissa H Q) (t+v) + line (-alpha H Q) y
  let z := line (abscissa H Q) (t+(v+y))
  have ha := h.step
  have hw : w.re = 1/2-alpha H Q/2 := by simp [w,abscissa];ring
  have hz : 1 - conj w = z := by
    apply Complex.ext <;> simp [z,w,abscissa] <;> ring
  have he : z - (H/Real.log Q : ℝ) = w := by
    apply Complex.ext <;> simp [w,z,line,alpha] <;> ring
  have hq : 1 < Q := by linarith [h.large]
  have h0 : 0 < R := by linarith
  have h1 : 0 < Q := by linarith
  have hm := h.pos
  have hpos : 0 ≤ reflectionCost d ν R H := by unfold reflectionCost; positivity
  have hpos' : 0 ≤ translationCost P m H := by unfold translationCost; positivity
  have href (i : Twist) (hi : i ∈ S) :
      ‖G F P Q u i w‖ ≤ reflectionCost d ν R H * (1+|y|)^d *
        ‖F.L i z * M F P Q u i (z - (H / Real.log Q : ℝ))‖ := by
    have hr' := hr i (hb i hi).1 w (by linarith [h.small]) (by linarith)
    rw [hz,hw,sub_sub_cancel,show w.im = t+v+y by simp [w]] at hr'
    rw [G,Pi.mul_apply,norm_mul,norm_mul,he,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine hr'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (conductor (d := d) h hτ hν ht hv (hb i hi).2 y) h0.le).trans ?_
    unfold reflectionCost
    exact le_of_eq (by ring)
  have hm' := translate hf hq (s := z) (by simp [z,abscissa];linarith)
    (by positivity : 0 ≤ B * Q * (1+|v+y|)^r) hm.le u (hbound (v+y))
  refine (vec_mul_le (by positivity) href).trans ?_
  refine (mul_le_mul_of_nonneg_left hm' (by positivity)).trans ?_
  change _ * (B * Q * (1+|v+y|)^r * translationCost P m H * (1+|u|)^m) ≤ _
  refine le_trans (b := reflectionCost d ν R H * (1+|y|)^d *
    (B * Q * ((1+|v|)*(1+|y|))^r * translationCost P m H * (1+|u|)^m)) ?_ ?_
  · gcongr
    exact height_add _ _
  rw [mul_pow,pow_add]
  exact le_of_eq (by ring)

end TruthMines.Results.TwistClusters
