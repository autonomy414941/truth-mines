module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Volterra
public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactIntegral
public import TruthMines.Results.SubextremalKerrHorizonGluing.PathRestriction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Signed axial transfer at all subextremal spins

The two helicity transfer operators of Czimek's characteristic gluing
construction (arXiv:2610.35836, Lemmas 6.3--6.4) admit an explicit positive
inverse. For a general subextremal target the axial difference can have
either sign, in particular for zero spin or a spin reversal. Decompose
an arbitrary smooth profile as a difference of two strictly positive
profiles and use the inverse for both, reversing the rotation of the
second pair. All four nonnegative profiles have the required fourth-order
opposite-pole factors. No assumption of a positive final angular
momentum is made.

The integral is written with the substitution t=s² to remove the
fractional power in the published parameter integral.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.AxialTransfer

open Parametric

def axialOperator (σ : ℝ) (f : ℝ→ℝ) (z : ℝ) :=
  (1/2:ℝ)*(1-z^2)*deriv f z-(σ+z)*f z

def weighted (k : ℝ→ℝ) (z : ℝ) := Real.sqrt (1+z^2)*k z

def integrateProfile (g : ℝ→ℝ) (z : ℝ) :=
  ∫ s in (0:ℝ)..1,s^2*g (z*s^2)

def inverseProfile (k : ℝ→ℝ) (z : ℝ) :=
  integrateProfile (weighted k) z / (2*(1+z^2)*Real.sqrt (1+z^2))

def northProfile (k : ℝ→ℝ) (z : ℝ) := (1+z)^4*inverseProfile k z

def southProfile (k : ℝ→ℝ) (z : ℝ) := (1-z)^4*inverseProfile k z

lemma weighted_smooth {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (weighted k) := by
  unfold weighted
  exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x=>by positivity)).mul hk

lemma integrateProfile_smooth {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (integrateProfile g) := by
  let F (q : ℝ×ℝ) := q.2^2*g (q.1*q.2^2)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  let Q := paths hF.continuous
  have hQ : ContDiff ℝ ∞ Q := paths_smooth hF
  have h : ContDiff ℝ ∞ (fun w : Path ℝ=>evaluate (F:=ℝ) last (primitive w)) :=
    (evaluate (F:=ℝ) last).contDiff.comp (primitive (Y:=ℝ)).contDiff
  have he : (fun w : Path ℝ=>evaluate (F:=ℝ) last (primitive w)) ∘ Q =
      integrateProfile g := by
    funext z
    change (∫ s in (0:ℝ)..1, Q z (time s)) = integrateProfile g z
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    change F (z,(time s:ℝ)) = s^2*g (z*s^2)
    rw [coe_time hs]
  rw [← he]
  exact h.comp hQ

lemma inverseProfile_smooth {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (inverseProfile k) := by
  unfold inverseProfile
  exact (integrateProfile_smooth (weighted_smooth hk)).div
    (((contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))).mul
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x=>by positivity))))
    (fun x=>by positivity)

lemma integrateProfile_deriv {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    deriv (integrateProfile g) z=∫ s in (0:ℝ)..1,s^4*deriv g (z*s^2) := by
  let F (q : ℝ×ℝ) := q.2^2*g (q.1*q.2^2)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  rw [deriv,show integrateProfile g = (fun y=>∫ s in (0:ℝ)..1,F (y,s)) from rfl,
    integral_partial (F:=F) (fun t _=>(hF.contDiffAt.of_le (by simp))) 1]
  apply intervalIntegral.integral_congr
  intro s hs
  change deriv (fun y=>F (y,s)) z = _
  have hd : HasDerivAt (fun y=>s^2*g (y*s^2)) (s^4*deriv g (z*s^2)) z := by
    convert (((hg.differentiable (by simp) (z*s^2)).hasDerivAt.comp z
      ((hasDerivAt_id z).mul_const (s^2))).const_mul (s^2)) using 1
    · funext y; rfl
    · ring
  exact hd.deriv

lemma integrateProfile_balance {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    3*integrateProfile g z + 2*z*deriv (integrateProfile g) z = g z := by
  rw [integrateProfile_deriv hg,integrateProfile,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have h₁ : Continuous (fun s : ℝ=>3*(s^2*g (z*s^2))) := by fun_prop
  have h₂ : Continuous (fun s : ℝ=>(2*z)*(s^4*deriv g (z*s^2))) := by fun_prop
  rw [← intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  have hder (s : ℝ) :
      HasDerivAt (fun t : ℝ=>t^3*g (z*t^2))
        (3*(s^2*g (z*s^2))+(2*z)*(s^4*deriv g (z*s^2))) s := by
    have hinner := (hg.differentiable (by simp) (z*s^2)).hasDerivAt.comp s
      (((hasDerivAt_id s).pow 2).const_mul z)
    convert ((hasDerivAt_id s).pow 3).mul hinner using 1
    · funext t
      simp only [id,Pi.pow_apply,Pi.mul_apply,Function.comp_apply]
    · simp only [id,Pi.pow_apply,Function.comp_apply]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hder s)
    ((h₁.add h₂).intervalIntegrable _ _)]
  ring_nf

/-- The first order singular-looking inverse is regular at the equator;
its differential equation holds for every real latitude, including zero. -/
theorem inverseProfile_balance {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) (z : ℝ) :
    4*z*(1+z^2)*deriv (inverseProfile k) z + 6*(1+3*z^2)*inverseProfile k z=k z := by
  let g := weighted k
  let I := integrateProfile g
  let w := 1+z^2
  have hw : 0<w := by positivity
  have hs : 0<Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq : Real.sqrt w^2=w := Real.sq_sqrt hw.le
  have hI := integrateProfile_smooth (weighted_smooth hk)
  have hId := (hI.differentiable (by simp) z).hasDerivAt
  have hwd : HasDerivAt (fun x : ℝ=>1+x^2) (2*z) z := by
    convert ((hasDerivAt_id z).pow 2).const_add 1 using 1 <;> simp only [id,Pi.pow_apply,Pi.mul_apply,Function.comp_apply] <;> ring
  have hsd : HasDerivAt (fun x : ℝ=>Real.sqrt (1+x^2)) ((2*z)/(2*Real.sqrt w)) z :=
    hwd.sqrt hw.ne'
  have hDd := (hwd.const_mul 2).mul hsd
  have hDn : 2*(1+z^2)*Real.sqrt (1+z^2)≠0 := by positivity
  have hFd := hId.div hDd hDn
  have hFd' : HasDerivAt (inverseProfile k) _ z := hFd
  rw [hFd'.deriv]
  change 4*z*w*((deriv I z*(2*w*Real.sqrt w)-I z*
    (2*(2*z)*Real.sqrt w+2*w*((2*z)/(2*Real.sqrt w))))/(2*w*Real.sqrt w)^2)+
    6*(1+3*z^2)*(I z/(2*w*Real.sqrt w))=k z
  have hb := integrateProfile_balance (weighted_smooth hk) z
  change 3*I z+2*z*deriv I z=Real.sqrt w*k z at hb
  have hnum : 4*z*w*((deriv I z*(2*w*Real.sqrt w)-I z*
    (2*(2*z)*Real.sqrt w+2*w*((2*z)/(2*Real.sqrt w))))/(2*w*Real.sqrt w)^2)+
    6*(1+3*z^2)*(I z/(2*w*Real.sqrt w))=
      (3*I z+2*z*deriv I z)/Real.sqrt w := by
    have hrel : 1+3*z^2=w+2*z^2 := by dsimp [w]; ring
    generalize hS : Real.sqrt w=S at hsq hs ⊢
    rw [hrel,← hsq]
    field_simp [hs.ne']
    ring
  rw [hnum,hb,mul_div_cancel_left₀ _ hs.ne']

theorem inverseProfile_pos {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k)
    (hp : ∀ z∈Icc (-1:ℝ) 1,0<k z) {z : ℝ} (hz : z∈Icc (-1:ℝ) 1) :
    0 < inverseProfile k z := by
  have harg {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : z*s^2∈Icc (-1:ℝ) 1 := by
    have hh : |z*s^2|≤1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
      calc
        |z| * s^2 ≤ 1*s^2 := mul_le_mul_of_nonneg_right (abs_le.mpr hz) (sq_nonneg s)
        _≤1 := by simpa only [one_mul] using (pow_le_one₀ hs.1 hs.2 (n:=2))
    exact abs_le.mp hh
  unfold inverseProfile
  apply div_pos _ (by positivity)
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (show Continuous (fun s : ℝ=>s^2*weighted k (z*s^2)) by
      have h := (weighted_smooth hk).continuous
      fun_prop).continuousOn
  · intro s hs
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hp _ (harg (Ioc_subset_Icc_self hs))).le)
  · refine ⟨1/2,by norm_num,?_⟩
    exact mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (hp _ (harg (by norm_num))))

/-- The positive inverse produces exactly the intended axial profile
with the two correct opposite-pole fourth powers. -/
theorem positive_transfer {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) (z : ℝ) :
    axialOperator (-1) (northProfile k) z-axialOperator 1 (southProfile k) z=(1-z^2)*k z := by
  let F := inverseProfile k
  have hF := (inverseProfile_smooth hk).differentiable (by simp) z
  have hN : HasDerivAt (northProfile k) (4*(1+z)^3*F z+(1+z)^4*deriv F z) z := by
    convert (((hasDerivAt_id z).const_add 1).pow 4).mul hF.hasDerivAt using 1
    · funext x; rfl
    · simp only [id,Pi.pow_apply,F]; ring
  have hS : HasDerivAt (southProfile k) (-4*(1-z)^3*F z+(1-z)^4*deriv F z) z := by
    convert (((hasDerivAt_id z).const_sub 1).pow 4).mul hF.hasDerivAt using 1
    · funext x; rfl
    · simp only [id,Pi.pow_apply,F]; ring
  rw [axialOperator,axialOperator,hN.deriv,hS.deriv,northProfile,southProfile]
  have hb := inverseProfile_balance hk z
  dsimp [F]
  linear_combination (norm:=ring_nf) (1-z^2)*hb

/-- Every smooth axial difference, of either sign and including zero,
is achieved as a signed sum of two strictly positive helicity pairs.
This extends the positivity-restricted inverse to the full spin range. -/
theorem signed_transfer (k : ℝ→ℝ) (hk : ContDiff ℝ ∞ k) :
    ∃ (kPlus kMinus : ℝ→ℝ), ContDiff ℝ ∞ kPlus ∧ ContDiff ℝ ∞ kMinus ∧
      (∀ z∈Icc (-1:ℝ) 1,0 < inverseProfile kPlus z ∧ 0 < inverseProfile kMinus z) ∧
      ∀ z, (axialOperator (-1) (northProfile kPlus) z-axialOperator 1 (southProfile kPlus) z)-
        (axialOperator (-1) (northProfile kMinus) z-axialOperator 1 (southProfile kMinus) z) =
        (1-z^2)*k z := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn hk.continuous.continuousOn
  let c := |C|+1
  let p := fun z=>k z+c
  let n := fun (_ : ℝ)=>c
  have hp : ContDiff ℝ ∞ p := hk.add contDiff_const
  have hn : ContDiff ℝ ∞ n := contDiff_const
  have hpp (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : 0<p z := by
    have hh := hC z hz
    rw [Real.norm_eq_abs] at hh
    dsimp [p,c]
    linarith [neg_abs_le (k z),le_abs_self C]
  have hnp (z : ℝ) (_ : z∈Icc (-1:ℝ) 1) : 0<n z := by dsimp [n,c]; positivity
  refine ⟨p,n,hp,hn,fun z hz=>⟨inverseProfile_pos hp hpp hz,inverseProfile_pos hn hnp hz⟩,?_⟩
  intro z
  rw [positive_transfer hp,positive_transfer hn]
  dsimp [p,n]
  ring

end TruthMines.SubextremalKerrHorizonGluing.AxialTransfer
