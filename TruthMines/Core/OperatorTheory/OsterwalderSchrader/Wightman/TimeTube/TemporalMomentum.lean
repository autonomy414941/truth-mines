module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Growth
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Laplace

/-!
# The joint actual temporal momentum distribution

After smearing against a full absolute spacetime test, the common
analytic family becomes a regulator on the Euclidean vector of all
time advances. The tested boundary is the actual joint time-shift
distribution of the absolute Wightman boundary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap FourierTransform

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

abbrev TemporalMomentum (k : ℕ) := EuclideanSpace ℝ (Fin k)

theorem absolute_volume_haar (n : ℕ) :
    (volume : Measure (AbsoluteTuple n)).IsAddHaarMeasure := by
  change (Measure.pi (fun _ : Fin n => (volume : Measure Euclidean4))).IsAddHaarMeasure
  infer_instance

attribute [local instance] absolute_volume_haar

def jointCutoff {k : ℕ} (z : Fin k→ℂ) (a : TemporalMomentum k) : Fin k→ℂ :=
  fun i=>z i-I*(a i:ℂ)

theorem jointCutoff_re {k : ℕ} (z : Fin k→ℂ) (a : TemporalMomentum k) (i : Fin k) :
    (jointCutoff z a i).re=(z i).re := by simp [jointCutoff,Complex.mul_re]

theorem jointCutoff_mem {k : ℕ} {z : Fin k→ℂ} (hz : z∈positiveProductTube k)
    (a : TemporalMomentum k) : jointCutoff z a∈positiveProductTube k := by
  intro i
  change 0 < (jointCutoff z a i).re
  rw [jointCutoff_re]
  exact hz i

theorem jointCutoff_continuous (k : ℕ) :
    Continuous (fun p : (Fin k→ℂ)×TemporalMomentum k=>jointCutoff p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold jointCutoff
  exact ((continuous_apply i).comp continuous_fst).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj i).continuous.comp continuous_snd)))

private theorem jointCutoff_norm {k : ℕ} (z : Fin k→ℂ) (a : TemporalMomentum k) :
    ‖jointCutoff z a‖≤‖z‖+‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  unfold jointCutoff
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  exact add_le_add (norm_le_pi_norm z i) (PiLp.norm_apply_le a i)

/-- Negative lift, so advancing the argument of the tested analytic
function changes the physical time by the positive parameter. -/
def jointTimeLift (k : ℕ) : (Fin k→ℝ)→L[ℝ]TemporalMomentum k :=
  -((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap)

theorem jointTimeLift_apply {k : ℕ} (v : Fin k→ℝ) (i : Fin k) :
    jointTimeLift k v i = -v i := by
  simp [jointTimeLift]

def jointTemporalShift (k : ℕ) (a : TemporalMomentum k) : Test (k+1)→L[ℂ]Test (k+1) :=
  SchwartzMap.compSubConstCLM ℂ (-(absoluteTimeLift k ((EuclideanSpace.equiv (Fin k) ℝ) a)))

def jointValue (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (z : Fin k→ℂ) (a : TemporalMomentum k) : ℂ :=
  testedPair (absoluteRegulator F k) f (jointCutoff z a)

theorem jointValue_shift (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (z : Fin k→ℂ) (a : TemporalMomentum k) :
    jointValue F k f z a = testedPair (absoluteRegulator F k) (jointTemporalShift k a f) z := by
  let v := (EuclideanSpace.equiv (Fin k) ℝ) a
  have he : rayCutoff z v (I*((-1:ℝ):ℂ)) = jointCutoff z a := by
    funext i
    change z i+I*((-1:ℝ):ℂ)*(a i:ℂ)=z i-I*(a i:ℂ)
    push_cast
    ring
  unfold jointValue
  rw [←he,testedPair_imag_advance]
  unfold testedPair
  congr 1
  funext x
  change (absoluteRegulator F k).value z x * f (x-(-1:ℝ) • absoluteTimeLift k v) =
    (absoluteRegulator F k).value z x * f (x-(-absoluteTimeLift k v))
  rw [neg_one_smul]

theorem jointValue_bound (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (z : Fin k→ℂ) (hz : z∈positiveProductTube k) (a : TemporalMomentum k) :
    ‖jointValue F k f z a‖ ≤
      ((absoluteRegulator F k).coefficient*
        (∫ x, (1+‖x‖)^(absoluteRegulator F k).spaceOrder*‖f x‖)) *
      (1+‖z‖)^(F.order*k)*(1+∑ i,(z i).re⁻¹)^(F.order*k)*(1+‖a‖)^(F.order*k) := by
  let K := absoluteRegulator F k
  let w := jointCutoff z a
  have hw := jointCutoff_mem hz a
  have h := testedPair_bound K f hw
  have he : ∑ i,(w i).re⁻¹=∑ i,(z i).re⁻¹ :=
    Finset.sum_congr rfl fun i _=>congrArg Inv.inv (jointCutoff_re z a i)
  have hn : 1+‖w‖ ≤ (1+‖z‖)*(1+‖a‖) := by
    nlinarith [jointCutoff_norm z a, mul_nonneg (norm_nonneg z) (norm_nonneg a)]
  have hI : 0≤∫ x, (1+‖x‖)^K.spaceOrder*‖f x‖ := integral_nonneg fun _=>by positivity
  have hC := K.coefficient_nonneg
  have hS : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
  change ‖testedPair K f w‖≤_
  rw [he] at h
  refine h.trans ?_
  change K.coefficient*(1+‖w‖)^(F.order*k)*(1+∑ i,(z i).re⁻¹)^(F.order*k)*
        (∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖) ≤ _
  calc
    _ ≤ K.coefficient*((1+‖z‖)*(1+‖a‖))^(F.order*k)*(1+∑ i,(z i).re⁻¹)^(F.order*k)*
        (∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- After full absolute spacetime smearing, the same regulator acts
on the actual Euclidean vector of all independent physical times. -/
def jointTimeRegulator (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1)) :
    Regulator k (TemporalMomentum k) where
  value := jointValue F k f
  lift := jointTimeLift k
  joint_cont := by
    exact (testedPair_continuousOn (absoluteRegulator F k) f).comp
      (jointCutoff_continuous k).continuousOn (fun p hp=>jointCutoff_mem hp.1 p.2)
  ray_hol a b v := by
    have he (t : ℂ) : jointCutoff (rayCutoff b v t) a = rayCutoff (jointCutoff b a) v t := by
      funext i
      simp only [jointCutoff,rayCutoff]
      ring
    change DifferentiableOn ℂ (fun t=>testedPair (absoluteRegulator F k) f (jointCutoff (rayCutoff b v t) a)) _
    simp_rw [he]
    exact (testedPair_hol (absoluteRegulator F k) f (jointCutoff b a) v).mono
      (fun t ht=>by
        change rayCutoff (jointCutoff b a) v t∈positiveProductTube k
        rw [←he]
        exact jointCutoff_mem ht a)
  advance b v s x := by
    unfold jointValue
    congr 1
    funext i
    have he : (x+s • jointTimeLift k v) i = x i+s*(-v i) := by
      simp [PiLp.add_apply,PiLp.smul_apply,jointTimeLift_apply]
    simp only [jointCutoff,rayCutoff,he,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  timeOrder := F.order*k
  spaceOrder := F.order*k
  coefficient := (absoluteRegulator F k).coefficient*
    (∫ x, (1+‖x‖)^(absoluteRegulator F k).spaceOrder*‖f x‖)
  coefficient_nonneg := mul_nonneg (absoluteRegulator F k).coefficient_nonneg
    (integral_nonneg fun _=>by positivity)
  bound := fun z hz a=>jointValue_bound F k f z hz a

theorem jointTime_multiplier (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    (v : Fin k→ℝ) (p : TemporalMomentum k) :
    transportMultiplier ((jointTimeRegulator F k f).lift v) p =
      ((2*Real.pi*∑ i, v i*p i:ℝ):ℂ) := by
  rw [transportMultiplier_apply]
  change ((-(2*Real.pi*inner ℝ p (jointTimeLift k v)):ℝ):ℂ)=_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ((-(2*Real.pi*∑ i, jointTimeLift k v i * star (p i)):ℝ):ℂ)=_
  simp only [jointTimeLift_apply,star_trivial,neg_mul,Finset.sum_neg_distrib]
  push_cast
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
