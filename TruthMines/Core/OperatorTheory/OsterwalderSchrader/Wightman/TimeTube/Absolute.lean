module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Boundary
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Algebra
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Group.Prod

/-!
# The actual absolute spacetime chart for the OS II time tube

The input is the analytic and polynomial-growth data of OS II
(4.6), before taking its tempered distribution boundary. It is not
an assumption of the conclusion of the OS reconstruction theorem.
Time gaps are successive later-minus-earlier physical times, and
the negative imaginary regulator produces positive time momenta.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap NNReal

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

abbrev SpatialGap := EuclideanSpace ℝ (Fin 3)
abbrev AbsoluteTuple (n : ℕ) := Fin n → Euclidean4
theorem absolute_volume_haar (n : ℕ) :
    (volume : Measure (AbsoluteTuple n)).IsAddHaarMeasure := by
  change (Measure.pi (fun _ : Fin n => (volume : Measure Euclidean4))).IsAddHaarMeasure
  infer_instance

abbrev RelativeVariables (k : ℕ) := (Fin k → ℝ) × (Fin k → SpatialGap)

def timeGaps {k : ℕ} (x : AbsoluteTuple (k+1)) : Fin k → ℂ :=
  fun i => ((x i.succ 0-x i.castSucc 0:ℝ):ℂ)

def spaceGaps {k : ℕ} (x : AbsoluteTuple (k+1)) : Fin k → SpatialGap :=
  fun i => WithLp.toLp 2 fun j : Fin 3 => x i.succ j.succ-x i.castSucc j.succ

/-- Genuine joint holomorphy on the multitime tube, with the
linear-in-arity polynomial order in OS II (4.6). The original
Euclidean-to-holomorphic continuation is a separate theorem. -/
structure TimeTubeFamily where
  eval : (k : ℕ) → (Fin k → ℂ) → (Fin k → SpatialGap) → ℂ
  time_hol : ∀ k x, DifferentiableOn ℂ (fun z => eval k z x) (positiveProductTube k)
  joint_cont : ∀ k, ContinuousOn (fun p : (Fin k → ℂ) × (Fin k → SpatialGap) =>
    eval k p.1 p.2) (positiveProductTube k ×ˢ (univ : Set (Fin k → SpatialGap)))
  order : ℕ
  amplitude : ℝ
  rate : ℝ
  amplitude_pos : 0 < amplitude
  rate_nonneg : 0 ≤ rate
  bound : ∀ k z, z ∈ positiveProductTube k → ∀ x,
    ‖eval k z x‖ ≤ amplitude * Real.exp (rate*(k:ℝ)^2) *
      (((1+‖x‖) * (1+∑ j, ‖z j‖) * (1+∑ j, (z j).re⁻¹))^(order*k))

-- The genuinely joint analytic input is satisfiable even at order zero.
example : TimeTubeFamily where
  eval := fun _ _ _ => 1
  time_hol := fun _ _ => differentiableOn_const _
  joint_cont := fun _ => continuousOn_const
  order := 0
  amplitude := 1
  rate := 0
  amplitude_pos := zero_lt_one
  rate_nonneg := le_rfl
  bound := by intro k z hz x; simp

def absoluteGapLift (k : ℕ) : (Fin k→ℝ)→ₗ[ℝ]AbsoluteTuple (k+1) where
  toFun := fun v j => WithLp.toLp 2 (Fin.cons (-Fin.partialSum v j) (0:Fin 3→ℝ))
  map_add' v w := by
    funext j
    ext i
    refine Fin.cases ?_ (fun s => ?_) i
    · simp only [Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp,Fin.cons_zero,Fin.partialSum,List.sum_take_ofFn,Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp,Fin.cons_succ,Pi.zero_apply,add_zero]
  map_smul' c v := by
    funext j
    ext i
    refine Fin.cases ?_ (fun s => ?_) i
    · simp only [Pi.smul_apply,PiLp.smul_apply,WithLp.ofLp_toLp,Fin.cons_zero,Fin.partialSum,List.sum_take_ofFn,smul_eq_mul,
        RingHom.id_apply]
      rw [mul_neg,Finset.mul_sum]
    · simp only [Pi.smul_apply,PiLp.smul_apply,WithLp.ofLp_toLp,Fin.cons_succ,Pi.zero_apply,smul_zero]

def absoluteGapRead (k : ℕ) : AbsoluteTuple (k+1)→ₗ[ℝ]RelativeVariables k where
  toFun := fun X => (fun i => -(X i.succ 0-X i.castSucc 0),spaceGaps X)
  map_add' X Y := by
    apply Prod.ext
    · funext j
      simp only [Prod.fst_add,Pi.add_apply,PiLp.add_apply]
      ring
    · funext j
      ext s
      simp only [Prod.snd_add,spaceGaps,Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp]
      ring
  map_smul' c X := by
    apply Prod.ext
    · funext j
      change -(c * X j.succ 0 - c * X j.castSucc 0)=c * (-(X j.succ 0-X j.castSucc 0))
      ring
    · funext j
      ext s
      change c * X j.succ s.succ-c * X j.castSucc s.succ=c * (X j.succ s.succ-X j.castSucc s.succ)
      ring

/-- The negative prefix-sum lift advances the signed (earlier-minus-later)
time gaps. Its negative is the positive physical time translation. -/
def absoluteTimeLift (k : ℕ) : (Fin k→ℝ)→L[ℝ]AbsoluteTuple (k+1) :=
  (absoluteGapLift k).toContinuousLinearMap

def absoluteRead (k : ℕ) : AbsoluteTuple (k+1)→L[ℝ]RelativeVariables k :=
  (absoluteGapRead k).toContinuousLinearMap

theorem absolute_read_lift (k : ℕ) (v : Fin k→ℝ) :
    absoluteRead k (absoluteTimeLift k v)=(v,0) := by
  apply Prod.ext
  · funext i
    change -(-Fin.partialSum v i.succ-(-Fin.partialSum v i.castSucc))=v i
    rw [Fin.partialSum_succ]
    ring
  · funext i
    ext j
    change (0:ℝ)-(0:ℝ)=0
    exact sub_self _

private theorem absolute_gap_read_norm (k : ℕ) : ‖absoluteRead k‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro X
  change ‖((fun i : Fin k=>-(X i.succ 0-X i.castSucc 0)),spaceGaps X)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (by linarith [
      (PiLp.norm_apply_le (X i.succ) 0).trans (norm_le_pi_norm X i.succ),
      (PiLp.norm_apply_le (X i.castSucc) 0).trans (norm_le_pi_norm X i.castSucc)])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    let u := X i.succ - X i.castSucc
    have hp : ‖spaceGaps X i‖ ≤ ‖u‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
      change (∑ t : Fin 3, ‖u t.succ‖^2) ≤ ‖u 0‖^2+∑ t : Fin 3,‖u t.succ‖^2
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (hp.trans (norm_sub_le _ _)).trans
      (by linarith [norm_le_pi_norm X i.succ,norm_le_pi_norm X i.castSucc])

theorem absolute_constant_gap_lift_norm (k : ℕ) :
    ‖absoluteTimeLift k (fun _=>1)‖ ≤ (k:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  let a := Fin.partialSum (fun _ : Fin k=>(1:ℝ)) j
  change ‖(WithLp.toLp 2 (Fin.cons (-a) (0 : Fin 3→ℝ)) : Euclidean4)‖ ≤ _
  have ha0 : 0 ≤ a := by simp [a,Fin.partialSum]
  have hNorm : ‖(WithLp.toLp 2 (Fin.cons (-a) (0 : Fin 3→ℝ)) : Euclidean4)‖=a := by
    apply (sq_eq_sq₀ (norm_nonneg _) ha0).mp
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [abs_of_nonneg ha0]
  rw [hNorm]
  simpa [a,Fin.partialSum,List.sum_take_ofFn] using
    (show (((Finset.univ : Finset (Fin k)).filter fun i=>i.val<j.val).card:ℝ) ≤ (k:ℝ) from
      by exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin _))))

def shiftedTimes {k : ℕ} (z : Fin k→ℂ) (w : RelativeVariables k) : Fin k→ℂ :=
  fun i => z i+I*(w.1 i:ℂ)

private theorem shiftedTimes_re {k : ℕ} (z : Fin k→ℂ) (w : RelativeVariables k) (i : Fin k) :
    (shiftedTimes z w i).re=(z i).re := by simp [shiftedTimes,Complex.mul_re]

theorem shiftedTimes_maps {k : ℕ} {z : Fin k→ℂ} (hz : z∈positiveProductTube k)
    (w : RelativeVariables k) : shiftedTimes z w∈positiveProductTube k := by
  intro i
  change 0 < (shiftedTimes z w i).re
  rw [shiftedTimes_re]
  exact hz i

theorem shiftedTimes_continuous (k : ℕ) :
    Continuous (fun p : (Fin k→ℂ)×RelativeVariables k => shiftedTimes p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold shiftedTimes
  exact ((continuous_apply i).comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))

def absoluteValue (F : TimeTubeFamily) (k : ℕ) (z : Fin k→ℂ) (x : AbsoluteTuple (k+1)) : ℂ :=
  F.eval k (shiftedTimes z (absoluteRead k x)) (absoluteRead k x).2

theorem absoluteValue_bound (F : TimeTubeFamily) (k : ℕ)
    (z : Fin k→ℂ) (hz : z∈positiveProductTube k) (x : AbsoluteTuple (k+1)) :
    ‖absoluteValue F k z x‖ ≤
      (F.amplitude*Real.exp (F.rate*(k:ℝ)^2)*(2*(1+2*(k:ℝ)))^(F.order*k)) *
        (1+‖z‖)^(F.order*k) * (1+∑ i, (z i).re⁻¹)^(F.order*k) *
        (1+‖x‖)^(2*(F.order*k)) := by
  let w := absoluteRead k x
  let q := shiftedTimes z w
  let p := F.order*k
  have hq : q∈positiveProductTube k := shiftedTimes_maps hz w
  have hread : ‖w‖ ≤ 2*‖x‖ :=
    ((absoluteRead k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (absolute_gap_read_norm k) (norm_nonneg _))
  have hspace : 1+‖w.2‖ ≤ 2*(1+‖x‖) := by linarith [norm_snd_le w]
  have htime (i : Fin k) : ‖w.1 i‖ ≤ 2*‖x‖ :=
    ((norm_le_pi_norm w.1 i).trans (norm_fst_le w)).trans hread
  have hsum : ∑ i,‖q i‖ ≤ (k:ℝ)*(‖z‖+2*‖x‖) := by
    calc
      _ ≤ ∑ _i : Fin k, (‖z‖+2*‖x‖) := by
        apply Finset.sum_le_sum
        intro i _
        unfold q shiftedTimes
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
        exact add_le_add (norm_le_pi_norm z i) (htime i)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hprod : 1≤(1+‖z‖)*(1+‖x‖) := by nlinarith [norm_nonneg z,norm_nonneg x,mul_nonneg (norm_nonneg z) (norm_nonneg x)]
  have hsum' : 1+∑ i,‖q i‖ ≤ (1+2*(k:ℝ))*((1+‖z‖)*(1+‖x‖)) := by
    have h0 : ‖z‖+2*‖x‖ ≤ 2*((1+‖z‖)*(1+‖x‖)) := by
      nlinarith [norm_nonneg z,norm_nonneg x,mul_nonneg (norm_nonneg z) (norm_nonneg x)]
    calc
      _ ≤ 1+(k:ℝ)*(2*((1+‖z‖)*(1+‖x‖))) :=
        add_le_add_right (hsum.trans (mul_le_mul_of_nonneg_left h0 (by positivity))) 1
      _ ≤ _ := by nlinarith only [hprod]
  have hR : ∑ i, (q i).re⁻¹ = ∑ i, (z i).re⁻¹ := Finset.sum_congr rfl fun i _ =>
    congrArg Inv.inv (shiftedTimes_re z w i)
  have hR0 : 0≤∑ i, (z i).re⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le
  have hBase :
      ((1+‖w.2‖)*(1+∑ i,‖q i‖)*(1+∑ i,(q i).re⁻¹)) ≤
        (2*(1+2*(k:ℝ)))*(1+‖z‖)*(1+∑ i,(z i).re⁻¹)*(1+‖x‖)^2 := by
    rw [hR]
    calc
      _ ≤ (2*(1+‖x‖))*((1+2*(k:ℝ))*((1+‖z‖)*(1+‖x‖)))*(1+∑ i,(z i).re⁻¹) := by
        gcongr
      _ = _ := by ring
  have hPow := pow_le_pow_left₀ (by rw [hR]; positivity : 0≤
      (1+‖w.2‖)*(1+∑ i,‖q i‖)*(1+∑ i,(q i).re⁻¹)) hBase p
  change ‖F.eval k q w.2‖ ≤ _
  refine (F.bound k q hq w.2).trans ?_
  refine (mul_le_mul_of_nonneg_left hPow (by positivity [F.amplitude_pos])).trans_eq ?_
  dsimp [p]
  simp only [mul_pow,pow_mul]
  ring

/-- The real positive cutoff is tested on the entire actual absolute
spacetime tuple; the generic regulator is only the shared analytic
calculus for this concrete map. -/
def absoluteRegulator (F : TimeTubeFamily) (k : ℕ) : Regulator k (AbsoluteTuple (k+1)) where
  value := absoluteValue F k
  lift := absoluteTimeLift k
  joint_cont := by
    let A (p : (Fin k→ℂ)×AbsoluteTuple (k+1)) :=
      (shiftedTimes p.1 (absoluteRead k p.2), (absoluteRead k p.2).2)
    have hA : Continuous A :=
      ((shiftedTimes_continuous k).comp (continuous_fst.prodMk
        ((absoluteRead k).continuous.comp continuous_snd))).prodMk
        (continuous_snd.comp ((absoluteRead k).continuous.comp continuous_snd))
    exact (F.joint_cont k).comp hA.continuousOn
      (fun p hp=>⟨shiftedTimes_maps hp.1 _,mem_univ _⟩)
  ray_hol x b v := by
    let w := absoluteRead k x
    have h : Differentiable ℂ (fun z => shiftedTimes (rayCutoff b v z) w) := by
      apply differentiable_pi.mpr
      intro i
      unfold shiftedTimes rayCutoff
      exact ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))).add (differentiable_const _)
    exact (F.time_hol k w.2).comp h.differentiableOn (fun z hz=>shiftedTimes_maps hz w)
  advance b v s x := by
    unfold absoluteValue
    have hD : absoluteRead k (x+s • absoluteTimeLift k v)=absoluteRead k x+s • (v,0) := by
      rw [map_add,map_smul,absolute_read_lift]
    rw [hD]
    have hQ : (absoluteRead k x+s•(v,0)).2=(absoluteRead k x).2 := by simp
    rw [hQ]
    congr 1
    funext i
    have ht : (absoluteRead k x+s • (v,0)).1 i=(absoluteRead k x).1 i+s*v i := rfl
    simp only [shiftedTimes,rayCutoff,ht,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  timeOrder := F.order*k
  spaceOrder := 2*(F.order*k)
  coefficient := F.amplitude*Real.exp (F.rate*(k:ℝ)^2)*(2*(1+2*(k:ℝ)))^(F.order*k)
  coefficient_nonneg := by positivity [F.amplitude_pos]
  bound := fun z hz x => absoluteValue_bound F k z hz x

theorem absoluteRegulatedValue_apply (F : TimeTubeFamily) {k : ℕ}
    (q : Fin k→ℂ) (x : AbsoluteTuple (k+1)) :
    (absoluteRegulator F k).value q x =
      F.eval k (fun i => q i-I*timeGaps x i) (spaceGaps x) := by
  change F.eval k (shiftedTimes q ((fun i => -(x i.succ 0-x i.castSucc 0)),spaceGaps x)) (spaceGaps x)=_
  congr 1
  funext i
  simp only [shiftedTimes,timeGaps,Complex.ofReal_neg]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
