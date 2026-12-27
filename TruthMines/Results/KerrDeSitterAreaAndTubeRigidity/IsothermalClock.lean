module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # The oriented time coordinate for a positive separated speed

After removing the simple-root endpoint factors with the cosine variable,
the radial and angular speeds have positive lower and finite upper bounds
on the entire parameter line. Their primitive and its actual inverse give
both a genuine isothermal coordinate and quantitative distances to the rods. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background

structure Clock (f : ℝ→ℝ) (m M : ℝ) where
  time : ℝ≃oℝ
  zero : time 0=0
  derivative : ∀x, HasDerivAt time (f x)⁻¹ x
  inverseDerivative : ∀t, HasDerivAt time.symm (f (time.symm t)) t
  bounds : ∀ x y : ℝ, x≤y →
    (y-x)/M≤time y-time x ∧ time y-time x≤(y-x)/m

theorem clock_exists {f : ℝ→ℝ} {m M : ℝ} (h : Continuous f) (hm : 0<m)
    (bounds : ∀ x, m≤f x ∧ f x≤M) : Nonempty (Clock f m M) := by
  have pos (x : ℝ) : 0<f x := hm.trans_le (bounds x).1
  have hM : 0<M := (pos 0).trans_le (bounds 0).2
  let T := fun x : ℝ => ∫ t in (0:ℝ)..x, (f t)⁻¹
  have dh (x : ℝ) : HasDerivAt T (f x)⁻¹ x :=
    ((h.inv₀ (fun t=> (pos t).ne')).integral_hasStrictDerivAt 0 x).hasDerivAt
  have zero : T 0=0 := by simp [T]
  have mono : StrictMono T := strictMono_of_deriv_pos fun x=> (dh x).deriv ▸ inv_pos.mpr (pos x)
  have dif (x y : ℝ) (le : x≤y) : (y-x)/M≤T y-T x ∧ T y-T x≤(y-x)/m := by
    have lo (t : ℝ) : HasDerivAt (fun x=>T x-x/M) ((f t)⁻¹-M⁻¹) t := by
      simpa [div_eq_mul_inv] using (dh t).fun_sub ((hasDerivAt_id t).div_const M)
    have hi (t : ℝ) : HasDerivAt (fun x=>x/m-T x) (m⁻¹-(f t)⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const m).fun_sub (dh t)
    have l:=monotone_of_deriv_nonneg (fun t=>(lo t).differentiableAt)
      (fun t=>by rw [(lo t).deriv];exact sub_nonneg.mpr (inv_anti₀ (pos t) (bounds t).2))
    have r:=monotone_of_deriv_nonneg (fun t=>(hi t).differentiableAt)
      (fun t=>by rw [(hi t).deriv];exact sub_nonneg.mpr (inv_anti₀ hm (bounds t).1))
    have a:=l le; have b:=r le
    dsimp only at a b
    constructor <;> rw [sub_div] <;> linarith
  have onto : Function.Surjective T := by
    intro y
    apply mem_range_of_exists_le_of_exists_ge (continuous_iff_continuousAt.mpr fun x=>(dh x).continuousAt)
    · refine ⟨-(abs y*M),?_⟩
      have e:=(dif (-(abs y*M)) 0 (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) hM.le))).1
      rw [zero,zero_sub,neg_neg, mul_div_cancel_right₀ _ hM.ne'] at e
      linarith [neg_abs_le y]
    · refine ⟨abs y*M,?_⟩
      have e:=(dif 0 (abs y*M) (by positivity)).1
      rw [zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ hM.ne'] at e
      exact (le_abs_self y).trans e
  let F:=StrictMono.orderIsoOfSurjective T mono onto
  refine ⟨⟨F,zero,dh,?_,dif⟩⟩
  intro t
  have q:=HasDerivAt.of_local_left_inverse (f:=T) F.symm.continuous.continuousAt
    (dh (F.symm t)) (inv_ne_zero (pos _).ne') (Filter.Eventually.of_forall F.apply_symm_apply)
  simpa using q

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
