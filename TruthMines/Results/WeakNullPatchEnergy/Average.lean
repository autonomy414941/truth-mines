module

public import TruthMines.Results.WeakNullPatchEnergy.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Averaging out the uncontrolled longitudinal derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart Optical

private lemma row_error {φ ψ φ' ψ' k w f t f' q q₀ S B A : ℝ}
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 1) (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 1)
    (hdφ : |φ'| ≤ B) (hdψ : |ψ'| ≤ B)
    (hk : 0 ≤ k) (hk' : k ≤ A) (hw : |w| ≤ A) (hf : |f| ≤ A)
    (ht : |t - f' - k*q| ≤ A) (hq : |q - q₀| ≤ (1+S)/100) :
    |ψ * (φ*t + w*φ') - φ*q₀*(ψ*k) - φ*(ψ'*f + ψ*f')| ≤
      φ*(S/100)*(ψ*k) + (2+2*B)*A := by
  have hA := hk.trans hk'
  have hB := (abs_nonneg _).trans hdφ
  have hP := mul_nonneg hφ hψ
  have hP1 := (mul_le_of_le_one_left hψ hφ').trans hψ'
  rw [show ψ * (φ*t + w*φ') - φ*q₀*(ψ*k) - φ*(ψ'*f + ψ*f') =
    φ*ψ*(t - f' - k*q) + φ*ψ*k*(q-q₀) + ψ*(w*φ') - φ*(ψ'*f) by ring]
  have h1 : |φ*ψ*(t-f'-k*q)| ≤ A := by
    rw [abs_mul, abs_of_nonneg hP]
    exact (mul_le_of_le_one_left (abs_nonneg _) hP1).trans ht
  have h2 : |φ*ψ*k*(q-q₀)| ≤ φ*(S/100)*(ψ*k) + A := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hP hk)]
    refine (mul_le_mul_of_nonneg_left hq (mul_nonneg hP hk)).trans ?_
    linarith only [hA, (mul_le_of_le_one_left hk hP1).trans hk']
  have h3 : |ψ*(w*φ')| ≤ A*B := by
    rw [abs_mul, abs_of_nonneg hψ, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hψ').trans
      (mul_le_mul hw hdφ (abs_nonneg _) hA)
  have h4 : |φ*(ψ'*f)| ≤ B*A := by
    rw [abs_mul, abs_of_nonneg hφ, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hφ').trans
      (mul_le_mul hdψ hf (abs_nonneg _) hB)
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans
  exact le_of_eq (by ring)

variable {g : Optical} {Y : Chart} {d : Data g Y} {z : ℝ × Plane} {u B : ℝ}

namespace Window

variable (W : Window d)

/-- The longitudinal divergence subtracted from the averaged row. -/
def correction (i j : Plane) (z : ℝ × Plane) (u : ℝ) : ℝ :=
  deriv W.ζ u * frac Y i j (z.1,z.2,u) +
  W.ζ u * fderiv ℝ (frac Y i j) (z.1,z.2,u) U

lemma correction_cont (i j : Plane) (hz : z ∈ cut W.r) :
    ContinuousOn (W.correction i j z) (seg W.r) := by
  have hs : ContDiff ℝ ∞ (W.ζ : ℝ → ℝ) := W.ζ.contDiff
  intro u hu
  have hp := W.slab_of hz hu
  have hf := smooth_frac d.attach hp (d.unif _ hp) i j
  have h1 := hf.continuousAt.comp (f := fun s => (z.1,z.2,s))
    (along_u z.1 z.2 u).continuousAt
  have h2 := ((hf.fderiv_right (m := ∞) (by simp)).continuousAt.comp
    (f := fun s => (z.1,z.2,s)) (along_u z.1 z.2 u).continuousAt).clm_apply
      (continuousAt_const (y := U))
  exact (((hs.continuous_deriv (by simp)).continuousAt.mul h1).add
    (hs.continuous.continuousAt.mul h2)).continuousWithinAt

lemma correction_zero (i j : Plane) (hz : z ∈ cut W.r) :
    (∫ u in seg W.r, W.correction i j z u) = 0 := by
  let F (s : ℝ) := W.ζ s * frac Y i j (z.1,z.2,s)
  have hd : ∀ u ∈ seg W.r, HasDerivAt F (W.correction i j z u) u := by
    intro u hu
    have hp := W.slab_of hz hu
    have hf := ((smooth_frac d.attach hp (d.unif _ hp) i j).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun s => (z.1,z.2,s)) u (along_u z.1 z.2 u)
    exact (((W.ζ.contDiff (n := ⊤)).differentiable (by simp) u).hasDerivAt.mul hf)
  unfold seg
  rw [FTC (neg_le_self W.pos.le) hd (W.correction_cont i j hz)]
  simp [F, W.ζ_neg, W.ζ_pos]

def averageError (B : ℝ) (z : ℝ × Plane) :=
  (2 + 2*B) * ∫ u in seg W.r, d.restCost (z.1,z.2,u)

lemma restCost_cont_u (hz : z ∈ cut W.r) :
    ContinuousOn (fun u => d.restCost (z.1,z.2,u)) (seg W.r) :=
  d.restCost_cont.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hu => W.slab_of hz hu)

lemma matrix_near
    (hζ : ∀ u, |deriv W.ζ u| ≤ B) (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B)
    (hz : z ∈ cut W.r) {i j : Plane} (hi : i ∈ ({ex, ey} : Set Plane))
    (hj : j ∈ ({ex, ey} : Set Plane)) :
    |W.matrix i j z.1 z.2 - (W.η z.2 * W.mass z.1 z.2) * g.Q (z.1,z.2,0) i j| ≤
      (W.η z.2 * W.mass z.1 z.2) * g.size (z.1,z.2,0) / 100 + W.averageError B z := by
  let R (u : ℝ) := D j (W.row i z.1 u) z.2
  let M (u : ℝ) := W.ζ u * k Y (z.1,z.2,u)
  let F (u : ℝ) := W.correction i j z u
  let P := W.η z.2
  let S := g.size (z.1,z.2,0)
  let Q := g.Q (z.1,z.2,0) i j
  have hR : IntegrableOn R (seg W.r) :=
    (fixed_left (f := fun x u => D j (W.row i z.1 u) x) (W.row_cont i j hz.1) hz.2
    ).integrableOn_compact (seg_compact _)
  have hM : IntegrableOn M (seg W.r) :=
    (W.ζ.continuous.continuousOn.mul (W.k_cont hz)).integrableOn_compact (seg_compact _)
  have hF : IntegrableOn F (seg W.r) :=
    (W.correction_cont i j hz).integrableOn_compact (seg_compact _)
  have hA := (W.restCost_cont_u hz).integrableOn_compact (seg_compact _) (μ := volume)
  have hD := (hR.sub (hM.const_mul (P*Q))).sub (hF.const_mul P)
  have hE := (hM.const_mul (P * (S/100))).add (hA.const_mul (2+2*B))
  let R' := fun u => R u - P*Q*M u - P*F u
  let E := fun u => P*(S/100)*M u + (2+2*B)*d.restCost (z.1,z.2,u)
  have h : |∫ u in seg W.r, R' u| ≤ ∫ u in seg W.r, E u := by
    apply (norm_integral_le_integral_norm R').trans
    refine setIntegral_mono_on hD.norm hE (seg_compact _).measurableSet ?_
    intro u hu
    have hp := W.slab_of hz hu
    have hrest := d.rest_major hp
    have hai := axis_unit hi
    have haj := axis_unit hj
    change |D j (W.row i z.1 u) z.2 - _ - _| ≤ _
    rw [W.row_deriv i j hz hu]
    exact row_error W.η.nonneg W.η.le_one W.ζ.nonneg W.ζ.le_one (hη _ _ haj) (hζ _)
      (k_pos (d.unif _ hp)).le hrest.2.1 (hrest.2.2.1 i hai) (hrest.2.2.2.1 i j hai haj)
      (hrest.2.2.2.2 i j hai haj) (W.hx (z.1,z.2,u) ⟨hz.1,hz.2,hu⟩ i hi j hj)
  unfold R' E at h
  have hRM : IntegrableOn (fun u => R u - P*Q*M u) (seg W.r) := hR.sub (hM.const_mul _)
  rw [integral_sub hRM (hF.const_mul P),
    integral_sub hR (hM.const_mul _), integral_add (hM.const_mul _) (hA.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    show (∫ u in seg W.r, F u) = 0 from W.correction_zero i j hz, mul_zero, sub_zero] at h
  change |(∫ u in seg W.r, R u) - P * (∫ u in seg W.r, M u) * Q| ≤
    P * (∫ u in seg W.r, M u) * S / 100 + (2+2*B) * _
  rwa [show P * (∫ u in seg W.r, M u) * Q = P * Q * (∫ u in seg W.r, M u) by ring,
    show P * (∫ u in seg W.r, M u) * S / 100 = P * (S/100) * (∫ u in seg W.r, M u) by ring]

end Window
end TruthMines.Results.WeakNullPatchEnergy

