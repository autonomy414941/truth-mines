module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticCovariance
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.SpectralTestIntegration

/-!
# The actual four-dimensional suffix regulator

Only the gap crossing the specified prefix/suffix cut changes under
translation of the suffix. Freeze the other positive time cutoffs and
apply the polynomially controlled Fourier transport theorem to the
genuine four-dimensional translation variable.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap BigOperators FourierTransform InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

local notation "E4" => Euclidean4

attribute [local instance] absolute_volume_haar

private abbrev σ (m n : ℕ) (a : E4) : AbsoluteTuple (m+n) :=
  Fin.append (0 : Fin m→E4) (fun _ : Fin n=>a)

private theorem suffix_slot (m n : ℕ) (a : E4) (i : Fin (m+n)) :
    σ m n a i=if i.val<m then 0 else a := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [Fin.append_left,j.isLt]
  · intro j
    simp [Fin.append_right]

private abbrev cutIndex (p q : ℕ) : Fin (p+1+q) := ⟨p,by omega⟩

private theorem suffix_timeGaps (p q : ℕ) (x : AbsoluteTuple (p+1+(q+1))) (a : E4)
    (i : Fin (p+1+q)) :
    timeGaps (x+σ (p+1) (q+1) a) i=
      timeGaps x i+(if i=cutIndex p q then (a 0:ℂ) else 0) := by
  classical
  simp only [timeGaps,Pi.add_apply,suffix_slot,PiLp.add_apply,Fin.val_succ,Fin.val_castSucc]
  by_cases hi : i.val=p
  · have h : i=cutIndex p q := Fin.ext hi
    simp [h]
    ring
  · have h : i≠cutIndex p q := fun e=>hi (congrArg Fin.val e)
    by_cases hj : i.val<p
    · simp [show i.val+1<p+1 by omega,show i.val<p+1 by omega,h]
    · simp [show ¬i.val+1<p+1 by omega,show ¬i.val<p+1 by omega,h]

private theorem suffix_spaceGaps (p q : ℕ) (x : AbsoluteTuple (p+1+(q+1))) (a : E4)
    (i : Fin (p+1+q)) :
    spaceGaps (x+σ (p+1) (q+1) a) i=
      spaceGaps x i+(if i=cutIndex p q then spatialPart a else 0) := by
  classical
  ext j
  simp only [spaceGaps,WithLp.ofLp_toLp,Pi.add_apply,PiLp.add_apply,suffix_slot,Fin.val_succ,Fin.val_castSucc]
  by_cases hi : i.val=p
  · have h : i=cutIndex p q := Fin.ext hi
    simp [h,spatialPart]
    ring
  · have h : i≠cutIndex p q := fun e=>hi (congrArg Fin.val e)
    by_cases hj : i.val<p
    · simp [show i.val+1<p+1 by omega,show i.val<p+1 by omega,h]
    · simp [show ¬i.val+1<p+1 by omega,show ¬i.val<p+1 by omega,h]

private def positiveSuffixPair (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (z : Fin (p+1+q)→ℂ) (a : E4) : ℂ :=
  testedPair (absoluteRegulator F (p+1+q)) (suffixTranslation (p+1) (q+1) a f) z

private theorem positiveSuffixPair_eq (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (z : Fin (p+1+q)→ℂ) (a : E4) :
    positiveSuffixPair F p q f z a=
      ∫ x,(absoluteRegulator F (p+1+q)).value z (x+σ (p+1) (q+1) a)*f x := by
  unfold positiveSuffixPair testedPair
  let c := σ (p+1) (q+1) a
  let G x := (absoluteRegulator F (p+1+q)).value z x * (suffixTranslation (p+1) (q+1) a f) x
  change (∫ x,G x)=_
  rw [←integral_add_right_eq_self G c]
  apply integral_congr_ae
  filter_upwards with x
  change _ * f ((x+c)-c)=_ * f x
  rw [add_sub_cancel_right]

private theorem shiftedPair_cont (p q : ℕ) (K : Regulator (p+1+q) (AbsoluteTuple (p+1+q+1)))
    (f : Test (p+1+(q+1))) :
    ContinuousOn (fun z : (Fin (p+1+q)→ℂ)×E4=>∫ x,K.value z.1 (x+σ (p+1) (q+1) z.2)*f x)
      (positiveProductTube (p+1+q)×ˢ(univ:Set E4)) := by
  let k := p+1+q
  let U := positiveProductTube k×ˢ(univ:Set E4)
  intro w hw
  obtain ⟨d,R,hd,hR,hB⟩ := local_cutoff_bounds hw.1
  let A := ‖w.2‖+1
  let C := K.coefficient*(1+R)^K.timeOrder*(1+(k:ℝ)*d⁻¹)^K.timeOrder*(1+A)^K.spaceOrder
  let V (z : (Fin k→ℂ)×E4) (x : AbsoluteTuple (k+1)) := K.value z.1 (x+σ (p+1) (q+1) z.2)*f x
  have hC : 0≤C := by dsimp [C,A]; positivity [K.coefficient_nonneg]
  have hA : ∀ᶠ z : (Fin k→ℂ)×E4 in 𝓝[U] w, ‖z.2‖≤A := by
    have hc : Continuous (fun z : (Fin k→ℂ)×E4=>‖z.2‖) := continuous_norm.comp continuous_snd
    have hh : ∀ᶠ z : (Fin k→ℂ)×E4 in 𝓝 w, ‖z.2‖<A :=
      (hc.continuousAt (x:=w)).tendsto.eventually (Iio_mem_nhds (by dsimp [A]; linarith))
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun z hz=>hz.le
  have hF : Tendsto (fun z : (Fin k→ℂ)×E4=>z.1) (𝓝[U] w) (𝓝 w.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hMeas : ∀ᶠ z in 𝓝[U] w, AEStronglyMeasurable (V z) volume := by
    filter_upwards [self_mem_nhdsWithin (s:=U)] with z hz
    exact (((K.value_continuous hz.1).comp (continuous_id.add continuous_const)).mul f.continuous).aestronglyMeasurable
  have hBound : ∀ᶠ z in 𝓝[U] w, ∀ᵐ x : AbsoluteTuple (k+1) ∂volume,
      ‖V z x‖≤C*((1+‖x‖)^K.spaceOrder*‖f x‖) := by
    filter_upwards [self_mem_nhdsWithin (s:=U),hF.eventually hB,hA] with z hz hzB hzA
    apply Eventually.of_forall
    intro x
    have hN : 1+‖x+σ (p+1) (q+1) z.2‖≤(1+‖x‖)*(1+A) := by
      have hsh := suffix_shift_norm (p+1) (q+1) z.2
      nlinarith [norm_add_le x (σ (p+1) (q+1) z.2),hsh,hzA,norm_nonneg x,
        mul_nonneg (norm_nonneg x) (show 0≤A by dsimp [A]; positivity)]
    unfold V
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (K.uniform_bound hd hzB.2 hzB.1 _) (norm_nonneg _)).trans ?_
    let C0 := K.coefficient*(1+R)^K.timeOrder*(1+(k:ℝ)*d⁻¹)^K.timeOrder
    have hc0 : 0≤C0 := by unfold C0; positivity [K.coefficient_nonneg]
    calc
      _≤C0*((1+‖x‖)*(1+A))^K.spaceOrder*‖f x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN _) hc0) (norm_nonneg _)
      _=_ := by unfold C C0; rw [mul_pow]; ring
  have hLim : ∀ᵐ x : AbsoluteTuple (k+1) ∂volume, Tendsto (fun z=>V z x)
      (𝓝[U] w) (𝓝 (V w x)) := by
    apply Eventually.of_forall
    intro x
    have hQ : ContinuousOn (fun z : (Fin k→ℂ)×E4=>K.value z.1 (x+σ (p+1) (q+1) z.2)) U :=
      K.joint_cont.comp (continuous_fst.prodMk
        (continuous_const.add ((suffix_shift_continuous (p+1) (q+1)).comp continuous_snd))).continuousOn
          (fun z hz=>⟨hz.1,mem_univ _⟩)
    exact (hQ w hw).mul_const (f x)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun x=>C*((1+‖x‖)^K.spaceOrder*‖f x‖)) hMeas hBound
    ((weightedSchwartz_integrable K.spaceOrder f).const_mul C) hLim
  exact ht

private theorem positiveSuffixPair_cont (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1))) :
    ContinuousOn (fun z : (Fin (p+1+q)→ℂ)×E4=>positiveSuffixPair F p q f z.1 z.2)
      (positiveProductTube (p+1+q)×ˢ(univ:Set E4)) := by
  simp_rw [positiveSuffixPair_eq]
  exact shiftedPair_cont p q (absoluteRegulator F (p+1+q)) f

theorem suffix_pair_continuous (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (s : Fin (p+1+q)→ℝ) (hs : s∈positiveRealCutoffs (p+1+q)) :
    Continuous (fun a=>absolutePair F (p+1+q) s (suffixTranslation (p+1) (q+1) a f)) := by
  have hh := (positiveSuffixPair_cont F p q f).comp
    ((continuous_const : Continuous (fun _ : E4=>realVectorCutoff s)).prodMk continuous_id).continuousOn
    (fun a (_ : a∈(univ:Set E4))=>⟨realVectorCutoff_mem hs,mem_univ a⟩)
  rw [continuousOn_univ] at hh
  simpa only [Function.comp_def,id_eq,positiveSuffixPair,←absolutePair_eq] using hh

private theorem positiveSuffixPair_bound (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (z : Fin (p+1+q)→ℂ) (hz : z∈positiveProductTube (p+1+q)) (a : E4) :
    ‖positiveSuffixPair F p q f z a‖ ≤
      ((absoluteRegulator F (p+1+q)).coefficient*
        (∫ x,(1+‖x‖)^(absoluteRegulator F (p+1+q)).spaceOrder*‖f x‖))*
      (1+‖z‖)^(absoluteRegulator F (p+1+q)).timeOrder*
      (1+∑ i,(z i).re⁻¹)^(absoluteRegulator F (p+1+q)).timeOrder*
      (1+‖a‖)^(absoluteRegulator F (p+1+q)).spaceOrder := by
  let K := absoluteRegulator F (p+1+q)
  let C := K.coefficient*(1+‖z‖)^K.timeOrder*(1+∑ i,(z i).re⁻¹)^K.timeOrder*(1+‖a‖)^K.spaceOrder
  let P x := K.value z (x+σ (p+1) (q+1) a)*f x
  have hP : ∀ x, ‖P x‖≤C*((1+‖x‖)^K.spaceOrder*‖f x‖) := by
    intro x
    have hN : 1+‖x+σ (p+1) (q+1) a‖≤(1+‖x‖)*(1+‖a‖) := by
      nlinarith [norm_add_le x (σ (p+1) (q+1) a),suffix_shift_norm (p+1) (q+1) a,
        mul_nonneg (norm_nonneg x) (norm_nonneg a)]
    unfold P
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (K.bound z hz _) (norm_nonneg _)).trans ?_
    calc
      _ ≤ K.coefficient*(1+‖z‖)^K.timeOrder*(1+∑ i,(z i).re⁻¹)^K.timeOrder*
          ((1+‖x‖)*(1+‖a‖))^K.spaceOrder*‖f x‖ := by
        have hZ : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hN _) (by positivity [K.coefficient_nonneg])) (norm_nonneg _)
      _ = _ := by unfold C; rw [mul_pow]; ring
  have hI := (weightedSchwartz_integrable K.spaceOrder f).const_mul C
  have hPi : Integrable P := hI.mono'
    (((K.value_continuous hz).comp (continuous_id.add continuous_const)).mul f.continuous).aestronglyMeasurable
    (Eventually.of_forall hP)
  rw [positiveSuffixPair_eq]
  calc
    _ ≤ ∫ x,‖P x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x,C*((1+‖x‖)^K.spaceOrder*‖f x‖) := integral_mono hPi.norm hI hP
    _ = _ := by rw [integral_const_mul]; unfold C; ring

private def insertCutoff (p q : ℕ) (b : Fin (p+1+q)→ℂ) (z : Fin 1→ℂ) : Fin (p+1+q)→ℂ :=
  Function.update b (cutIndex p q) (z 0)

private theorem insert_mem (p q : ℕ) {b : Fin (p+1+q)→ℂ} (hb : b∈positiveProductTube (p+1+q))
    {z : Fin 1→ℂ} (hz : z∈positiveProductTube 1) :
    insertCutoff p q b z∈positiveProductTube (p+1+q) := by
  classical
  intro i
  by_cases hi : i=cutIndex p q
  · simpa [insertCutoff,hi] using hz (0:Fin 1)
  · simpa [insertCutoff,Function.update_of_ne hi] using hb i

private theorem insert_continuous (p q : ℕ) (b : Fin (p+1+q)→ℂ) :
    Continuous (insertCutoff p q b) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : i=cutIndex p q
  · simpa [insertCutoff,hi] using (continuous_apply (0:Fin 1) : Continuous (fun x : Fin 1→ℂ=>x 0))
  · simpa [insertCutoff,Function.update_of_ne hi] using (continuous_const : Continuous (fun _ : Fin 1→ℂ=>b i))

private def oneTimeLift : (Fin 1→ℝ)→L[ℝ]E4 :=
  -((ContinuousLinearMap.proj (0:Fin 1)).smulRight (timeVector 1))

private theorem oneTimeLift_time (v : Fin 1→ℝ) : oneTimeLift v 0= -v 0 := by
  simp [oneTimeLift,timeVector,EuclideanSpace.single]

private theorem oneTimeLift_space (v : Fin 1→ℝ) : spatialPart (oneTimeLift v)=0 := by
  ext i
  simp [oneTimeLift,spatialPart,timeVector,EuclideanSpace.single]

private theorem insert_ray (p q : ℕ) (b : Fin (p+1+q)→ℂ) (z : Fin 1→ℂ) (v : Fin 1→ℝ) (t : ℂ) :
    insertCutoff p q b (rayCutoff z v t)=
      rayCutoff (insertCutoff p q b z) (Pi.single (cutIndex p q) (v 0)) t := by
  classical
  funext i
  by_cases hi : i=cutIndex p q
  · simp [insertCutoff,rayCutoff,hi]
  · simp [insertCutoff,rayCutoff,hi]

private theorem suffixPair_advance (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) (z : Fin 1→ℂ) (v : Fin 1→ℝ) (s : ℝ) (a : E4) :
    positiveSuffixPair F p q f (insertCutoff p q b (rayCutoff z v (I*(s:ℂ)))) a=
      positiveSuffixPair F p q f (insertCutoff p q b z) (a+s•oneTimeLift v) := by
  classical
  rw [positiveSuffixPair_eq,positiveSuffixPair_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [absoluteRegulatedValue_apply,absoluteRegulatedValue_apply]
  congr 2
  · funext i
    rw [suffix_timeGaps,suffix_timeGaps]
    by_cases hi : i=cutIndex p q
    · simp [insertCutoff,rayCutoff,hi,PiLp.add_apply,PiLp.smul_apply,oneTimeLift_time]
      ring
    · simp [insertCutoff,hi]
  · funext i
    rw [suffix_spaceGaps,suffix_spaceGaps,spatialPart_add,spatialPart_smul,oneTimeLift_space,smul_zero,add_zero]

private def suffixCoefficient (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) : ℝ :=
  ((absoluteRegulator F (p+1+q)).coefficient*
      (∫ x,(1+‖x‖)^(absoluteRegulator F (p+1+q)).spaceOrder*‖f x‖))*
    (1+‖b‖)^(absoluteRegulator F (p+1+q)).timeOrder*
    (1+∑ i,(b i).re⁻¹)^(absoluteRegulator F (p+1+q)).timeOrder

private theorem suffixCoefficient_nonneg (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) (hb : b∈positiveProductTube (p+1+q)) :
    0≤suffixCoefficient F p q f b := by
  have hsum : 0≤∑ i,(b i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hb i).le
  unfold suffixCoefficient
  have hI : 0≤∫ x,(1+‖x‖)^(absoluteRegulator F (p+1+q)).spaceOrder*‖f x‖ :=
    integral_nonneg fun x=>by positivity
  positivity [(absoluteRegulator F (p+1+q)).coefficient_nonneg]

private theorem suffixRegulator_bound (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) (hb : b∈positiveProductTube (p+1+q)) (z : Fin 1→ℂ)
    (hz : z∈positiveProductTube 1) (a : E4) :
    ‖positiveSuffixPair F p q f (insertCutoff p q b z) a‖≤
      suffixCoefficient F p q f b*(1+‖z‖)^(absoluteRegulator F (p+1+q)).timeOrder*
      (1+∑ i,(z i).re⁻¹)^(absoluteRegulator F (p+1+q)).timeOrder*
      (1+‖a‖)^(absoluteRegulator F (p+1+q)).spaceOrder := by
  classical
  let K := absoluteRegulator F (p+1+q)
  let w := insertCutoff p q b z
  have hNorm : ‖w‖≤‖b‖+‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    by_cases hi : i=cutIndex p q
    · simpa [w,insertCutoff,hi] using (norm_le_pi_norm z 0).trans (le_add_of_nonneg_left (norm_nonneg b))
    · simpa [w,insertCutoff,Function.update_of_ne hi] using
        (norm_le_pi_norm b i).trans (le_add_of_nonneg_right (norm_nonneg z))
  have hsum : ∑ i,(w i).re⁻¹ ≤ (∑ i,(b i).re⁻¹)+∑ i,(z i).re⁻¹ := by
    calc
      _ ≤ ∑ i : Fin (p+1+q), ((b i).re⁻¹ + if i=cutIndex p q then (z 0).re⁻¹ else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i=cutIndex p q
        · have hp : 0<(b i).re := hb i
          have hn := inv_nonneg.mpr hp.le
          simp [w,insertCutoff,hi] at *
          linarith
        · simp [w,insertCutoff,hi]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hB : 0≤∑ i,(b i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hb i).le
  have hZ : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
  have hN : 1+‖w‖≤(1+‖b‖)*(1+‖z‖) := by
    nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg z)]
  have hS : 1+∑ i,(w i).re⁻¹≤(1+∑ i,(b i).re⁻¹)*(1+∑ i,(z i).re⁻¹) := by
    nlinarith [mul_nonneg hB hZ]
  refine (positiveSuffixPair_bound F p q f w (insert_mem p q hb hz) a).trans ?_
  calc
    _ ≤ (K.coefficient*(∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖))*
        ((1+‖b‖)*(1+‖z‖))^K.timeOrder*
        ((1+∑ i,(b i).re⁻¹)*(1+∑ i,(z i).re⁻¹))^K.timeOrder*
        (1+‖a‖)^K.spaceOrder := by
      have hI : 0≤∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖ := integral_nonneg fun _=>by positivity
      have C0 : 0≤K.coefficient*(∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖) :=
        mul_nonneg K.coefficient_nonneg hI
      have hW : 0≤∑ i,(w i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr ((insert_mem p q hb hz) i).le
      have H1 := pow_le_pow_left₀ (by positivity : 0≤1+‖w‖) hN K.timeOrder
      have H2 := pow_le_pow_left₀ (by linarith : 0≤1+∑ i,(w i).re⁻¹) hS K.timeOrder
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left H1 C0) H2 (by positivity) (by positivity [C0]))
        (by positivity)
    _ = _ := by unfold suffixCoefficient; simp only [mul_pow,K]; ring


private theorem suffixPair_ray_hol (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) (hb : b∈positiveProductTube (p+1+q)) (a : E4) (z : Fin 1→ℂ) (v : Fin 1→ℝ) :
    DifferentiableOn ℂ (fun t=>positiveSuffixPair F p q f (insertCutoff p q b (rayCutoff z v t)) a)
      (rayEnd z v) := by
  unfold positiveSuffixPair
  simp_rw [insert_ray]
  exact (testedPair_hol (absoluteRegulator F (p+1+q)) (suffixTranslation (p+1) (q+1) a f)
    (insertCutoff p q b z) (Pi.single (cutIndex p q) (v 0))).mono
    (fun t ht=>by
      change rayCutoff (insertCutoff p q b z) (Pi.single (cutIndex p q) (v 0)) t∈positiveProductTube _
      rw [←insert_ray]
      exact insert_mem p q hb ht)

private theorem insert_comp_cont (p q : ℕ) (b : Fin (p+1+q)→ℂ) (hb : b∈positiveProductTube (p+1+q))
    (G : ((Fin (p+1+q)→ℂ)×E4)→ℂ)
    (hG : ContinuousOn G (positiveProductTube (p+1+q)×ˢ(univ:Set E4))) :
    ContinuousOn (fun w : (Fin 1→ℂ)×E4=>G (insertCutoff p q b w.1,w.2))
      (positiveProductTube 1×ˢ(univ:Set E4)) := by
  let P (w : (Fin 1→ℂ)×E4) := (insertCutoff p q b w.1,w.2)
  have hP : Continuous P :=
    ((insert_continuous p q b).comp continuous_fst).prodMk continuous_snd
  have hM : MapsTo P (positiveProductTube 1×ˢ(univ:Set E4))
      (positiveProductTube (p+1+q)×ˢ(univ:Set E4)) :=
    fun w hw=>⟨insert_mem p q hb hw.1,mem_univ _⟩
  exact hG.comp hP.continuousOn hM

private theorem suffixPair_joint_cont (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) (hb : b∈positiveProductTube (p+1+q)) :
    ContinuousOn (fun w : (Fin 1→ℂ)×E4=>positiveSuffixPair F p q f (insertCutoff p q b w.1) w.2)
      (positiveProductTube 1×ˢ(univ:Set E4)) :=
  insert_comp_cont p q b hb _ (positiveSuffixPair_cont F p q f)

private def suffixRegulator (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (b : Fin (p+1+q)→ℂ) (hb : b∈positiveProductTube (p+1+q)) : Regulator 1 E4 where
  value z a := positiveSuffixPair F p q f (insertCutoff p q b z) a
  lift := oneTimeLift
  joint_cont := suffixPair_joint_cont F p q f b hb
  ray_hol := suffixPair_ray_hol F p q f b hb
  advance z v s a := suffixPair_advance F p q f b z v s a
  timeOrder := (absoluteRegulator F (p+1+q)).timeOrder
  spaceOrder := (absoluteRegulator F (p+1+q)).spaceOrder
  coefficient := suffixCoefficient F p q f b
  coefficient_nonneg := suffixCoefficient_nonneg F p q f b hb
  bound := suffixRegulator_bound F p q f b hb

/-- The genuine suffix coefficient at every independent positive cutoff
has no compact strictly negative time-momentum packet. -/
theorem suffix_negative_at_cutoff (F : TimeTubeFamily) (p q : ℕ) (f : Test (p+1+(q+1)))
    (s : Fin (p+1+q)→ℝ) (hs : s∈positiveRealCutoffs (p+1+q))
    (g : 𝓢(E4,ℂ)) (hg : HasCompactSupport (g:E4→ℂ))
    (δ : ℝ) (hδ : 0<δ) (hneg : ∀ a∈tsupport (g:E4→ℂ), a 0≤-δ) :
    (∫ a,absolutePair F (p+1+q) s (suffixTranslation (p+1) (q+1) a f)*(𝓕 g) a)=0 := by
  let b := realVectorCutoff s
  let K := suffixRegulator F p q f b (realVectorCutoff_mem hs)
  let c : Fin 1→ℂ := fun _=> (s (cutIndex p q):ℂ)
  let v : Fin 1→ℝ := fun _=>1
  have hc : c∈positiveProductTube 1 := by intro i; exact hs (cutIndex p q)
  have hv : ∀ i,0≤v i := fun _=>zero_le_one
  have hmul (a : E4) : transportMultiplier (K.lift v) a=((2*Real.pi*a 0:ℝ):ℂ) := by
    rw [transportMultiplier_apply]
    change ((-(2*Real.pi*inner ℝ a (oneTimeLift v)):ℝ):ℂ)=_
    rw [real_inner_comm]
    simp [oneTimeLift,v,timeVector,EuclideanSpace.inner_single_left]
  have hn (a : E4) (ha : a∈tsupport (g:E4→ℂ)) :
      (transportMultiplier (K.lift v) a).re≤-(2*Real.pi*δ) := by
    rw [hmul,ofReal_re]
    linarith [mul_le_mul_of_nonneg_left (hneg a ha) (by positivity : 0≤2*Real.pi)]
  have hZ := negative_packet_zero_at_cutoff K c hc v hv g hg (by positivity : 0<2*Real.pi*δ) hn
  have hi : insertCutoff p q b c=b := by
    classical
    funext i
    by_cases he : i=cutIndex p q
    · simp [insertCutoff,b,c,he,realVectorCutoff]
    · simp [insertCutoff,Function.update_of_ne he]
  unfold testedPair at hZ
  change (∫ a,positiveSuffixPair F p q f (insertCutoff p q b c) a*(𝓕 g) a)=0 at hZ
  rw [hi] at hZ
  change (∫ a,positiveSuffixPair F p q f (realVectorCutoff s) a*(𝓕 g) a)=0 at hZ
  simpa only [positiveSuffixPair,←absolutePair_eq] using hZ

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
