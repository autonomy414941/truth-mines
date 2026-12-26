/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularJacobiDeformation
public import TruthMines.Core.Probability.FreeProbability.HermitianCayleyCauchy

/-! # Exact logarithmic factorization with complex charge

The deformed Verblunsky product identifies the characteristic
polynomial at the distinguished point. For a non-real charge,
an equality of products alone is insufficient: principal logarithms
must be compared along an actual path with no winding discrepancy.
Here the finite Szegő recurrence on the real segment from zero to one
gives that comparison on the entire nonexceptional spectral domain.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial Matrix Complex Real Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem infinite_unitCircle : Set.Infinite {z : ℂ | Complex.normSq z=1} := by
  have hinj : Function.Injective (fun x : ℝ=>un1Entry (scalarCayleyChart x)) := by
    intro x y h
    rw [scalarCayleyChart_entry,scalarCayleyChart_entry] at h
    have hx : (1-Complex.I*(x:ℂ))≠0 := by
      intro he
      have hh := congrArg Complex.re he
      simp [Complex.mul_re] at hh
    have hy : (1-Complex.I*(y:ℂ))≠0 := by
      intro he
      have hh := congrArg Complex.re he
      simp [Complex.mul_re] at hh
    have he := (div_eq_div_iff hx hy).mp h
    have hh := congrArg Complex.im he
    simp [Complex.mul_re,Complex.mul_im] at hh
    linarith
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨x,rfl⟩
    simp [Complex.normSq_eq_norm_sq,un1Entry_norm])

private theorem szego_reverse_circle {n : ℕ} (d : CircleData n) (k : Fin n)
    (z : ℂ) (hz : Complex.normSq z=1) :
    (starReverse (circleOP d k.succ)).eval z=
      (starReverse (circleOP d k.castSucc)).eval z-
      verblunsky d k*z*(circleOP d k.castSucc).eval z := by
  have hp : (circleOP d k.succ).eval z=
      z*(circleOP d k.castSucc).eval z-
        star (verblunsky d k)*(starReverse (circleOP d k.castSucc)).eval z := by
    rw [circleOP_szego']
    simp
  rw [starReverse_eval _ _ hz,starReverse_eval _ _ hz,hp,
    (circleOP_spec d k.succ).2.1,(circleOP_spec d k.castSucc).2.1,star_sub,star_mul,star_mul,star_star,
    starReverse_eval _ _ hz,star_mul,star_pow,star_star]
  rw [(circleOP_spec d k.castSucc).2.1]
  simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]
  have h1 : star z*z=1 := by rw [mul_comm,Complex.star_def,Complex.mul_conj,hz,Complex.ofReal_one]
  have hpow : z^k.val*(star z)^k.val=1 := by rw [← mul_pow,mul_comm,h1,one_pow]
  calc
    _=z^k.val*star ((circleOP d k.castSucc).eval z)*(star z*z)-
      verblunsky d k*z*(circleOP d k.castSucc).eval z*(z^k.val*(star z)^k.val) := by ring
    _=_ := by rw [h1,hpow,mul_one,mul_one]

/-- The reversed Szegő recurrence is a polynomial identity, not just
an equality at the final support nodes. -/
theorem circleOP_reverse_recurrence {n : ℕ} (d : CircleData n) (k : Fin n) :
    starReverse (circleOP d k.succ)=
      starReverse (circleOP d k.castSucc)-C (verblunsky d k)*X*circleOP d k.castSucc := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply infinite_unitCircle.mono
  intro z hz
  change Complex.normSq z=1 at hz
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact szego_reverse_circle d k z hz

theorem circleOP_reverse_last {n : ℕ} (d : CircleData n) :
    starReverse (circleOP d (Fin.last n))=∏ i, (1-C (star (d.z i))*X) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply infinite_unitCircle.mono
  intro z hz
  change Complex.normSq z=1 at hz
  rw [starReverse_eval _ _ hz,(circleOP_spec d (Fin.last n)).2.1,circleOP_last,supportPolynomial]
  simp only [Fin.val_last,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_one,map_prod,star_sub]
  rw [show z^n=∏ _ : Fin n,z by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_sub,Complex.star_def,Complex.mul_conj,hz,Complex.ofReal_one]
  ring

private def monicValue {m : ℕ} (d : CircleData m) (k : Fin (m+1)) (r : ℝ) : ℂ :=
  (circleOP d k).eval (r:ℂ)

private def reverseValue {m : ℕ} (d : CircleData m) (k : Fin (m+1)) (r : ℝ) : ℂ :=
  (starReverse (circleOP d k)).eval (r:ℂ)

private theorem continuous_monicValue {m : ℕ} (d : CircleData m) (k : Fin (m+1)) :
    Continuous (monicValue d k) :=
  (circleOP d k).continuous.comp Complex.continuous_ofReal

private theorem continuous_reverseValue {m : ℕ} (d : CircleData m) (k : Fin (m+1)) :
    Continuous (reverseValue d k) :=
  (starReverse (circleOP d k)).continuous.comp Complex.continuous_ofReal

private theorem monic_zero {m : ℕ} (d : CircleData m) (r : ℝ) : monicValue d 0 r=1 := by
  simp [monicValue,circleOP_zero]

private theorem reverse_zero {m : ℕ} (d : CircleData m) (r : ℝ) : reverseValue d 0 r=1 := by
  simp [reverseValue,circleOP_zero,starReverse]

private theorem monic_step {m : ℕ} (d : CircleData m) (k : Fin m) (r : ℝ) :
    monicValue d k.succ r=
      (r:ℂ)*monicValue d k.castSucc r-star (verblunsky d k)*reverseValue d k.castSucc r := by
  simp [monicValue,reverseValue,circleOP_szego' d k]

private theorem reverse_step {m : ℕ} (d : CircleData m) (k : Fin m) (r : ℝ) :
    reverseValue d k.succ r=
      reverseValue d k.castSucc r-verblunsky d k*(r:ℂ)*monicValue d k.castSucc r := by
  simp [monicValue,reverseValue,circleOP_reverse_recurrence d k]

private theorem recurrence_norm_difference (a u v : ℂ) :
    Complex.normSq (v-a*u)-Complex.normSq (u-star a*v)=
      (1-Complex.normSq a)*(Complex.normSq v-Complex.normSq u) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem scaled_norm_le (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (u v : ℂ)
    (h : Complex.normSq u≤Complex.normSq v) :
    Complex.normSq ((r:ℂ)*u)≤Complex.normSq v := by
  rw [map_mul,Complex.normSq_ofReal]
  have hr2 : r*r≤1 := by nlinarith [hr.1,hr.2,mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  exact (mul_le_of_le_one_left (Complex.normSq_nonneg u) hr2).trans h

/-- In the interior recurrence the reversed value never vanishes on
the closed radial segment, and dominates the ordinary value. -/
private theorem interior_reverse_good {n : ℕ} (d : CircleData (n+1)) (r : ℝ)
    (hr : r∈Icc (0:ℝ) 1) (k : Fin (n+1)) :
    Complex.normSq (monicValue d k.castSucc r)≤Complex.normSq (reverseValue d k.castSucc r) ∧
      reverseValue d k.castSucc r≠0 := by
  induction k using Fin.induction with
  | zero =>
    simpa [monic_zero,reverse_zero]
  | succ k ih =>
    let j : Fin (n+1) := k.castSucc
    let a := verblunsky d j
    let u := monicValue d j.castSucc r
    let v := reverseValue d j.castSucc r
    have hineq : Complex.normSq u≤Complex.normSq v := ih.1
    have hv : v≠0 := ih.2
    have ha : Complex.normSq a<1 := verblunsky_normSq_inner d j (by simp [j];omega)
    have hscaled := scaled_norm_le r hr u v hineq
    change Complex.normSq (monicValue d j.succ r)≤Complex.normSq (reverseValue d j.succ r) ∧ _
    rw [monic_step,reverse_step]
    change Complex.normSq ((r:ℂ)*u-star a*v)≤Complex.normSq (v-a*(r:ℂ)*u) ∧
      v-a*(r:ℂ)*u≠0
    have hdiff := recurrence_norm_difference a ((r:ℂ)*u) v
    simp only [mul_assoc] at hdiff ⊢
    constructor
    · linarith only [hdiff,mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hscaled)]
    · intro he
      have heq : v=a*((r:ℂ)*u) := by simpa only [mul_assoc] using sub_eq_zero.mp he
      have hnorm := congrArg Complex.normSq heq
      rw [map_mul] at hnorm
      have hvp : 0<Complex.normSq v := Complex.normSq_pos.mpr hv
      exact (ne_of_lt ((mul_le_mul_of_nonneg_left hscaled (Complex.normSq_nonneg a)).trans_lt
        (mul_lt_of_lt_one_left hvp ha))) hnorm.symm

private theorem radial_node_ne_one (z : ℂ) (hz : Complex.normSq z=1) (hn : z≠1) (r : ℝ)
    (hr : r∈Icc (0:ℝ) 1) : star z*(r:ℂ)≠1 := by
  intro he
  have hh := congrArg Complex.normSq he
  rw [map_mul,Complex.star_def,Complex.normSq_conj,hz,one_mul,Complex.normSq_ofReal,Complex.normSq_one] at hh
  have hr1 : r=1 := by nlinarith [hr.1,hr.2]
  rw [hr1,Complex.ofReal_one,mul_one] at he
  exact hn (by simpa using congrArg star he)

private theorem rightHalf_one_sub (w : ℂ) (hw : Complex.normSq w≤1) (hne : w≠1) :
    0<(1-w).re := by
  simp only [Complex.sub_re,Complex.one_re]
  rw [Complex.normSq_apply] at hw
  by_contra h
  push_neg at h
  have hRe : w.re=1 := by nlinarith [sq_nonneg w.im,sq_nonneg (w.re-1)]
  have hIm : w.im=0 := by nlinarith
  apply hne
  exact Complex.ext (by simpa using hRe) (by simpa using hIm)

private theorem terminal_reverse_good {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    reverseValue d (Fin.last (n+1)) r≠0 := by
  rw [reverseValue,circleOP_reverse_last,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (Ne.symm (radial_node_ne_one _ (d.unit i) (h1 i) r hr)))

private theorem all_reverse_good {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (k : Fin (n+2)) :
    reverseValue d k r≠0 :=
  Fin.lastCases (terminal_reverse_good d h1 r hr) (fun i=>(interior_reverse_good d r hr i).2) k

/-- The kth exact reversed-polynomial factor along the radial segment. -/
private def jacobiRadialFactor {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) (r : ℝ) : ℂ :=
  1-verblunsky d k*(r:ℂ)*monicValue d k.castSucc r/reverseValue d k.castSucc r

private theorem factor_ratio {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) (r : ℝ)
    (hr : r∈Icc (0:ℝ) 1) :
    jacobiRadialFactor d k r=reverseValue d k.succ r/reverseValue d k.castSucc r := by
  rw [jacobiRadialFactor,reverse_step,sub_div,div_self (interior_reverse_good d r hr k).2]

private theorem jacobiRadialFactor_rightHalf {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1)
    (k : Fin (n+1)) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    0<(jacobiRadialFactor d k r).re := by
  let v := reverseValue d k.castSucc r
  let u := monicValue d k.castSucc r
  let a := verblunsky d k
  have hv : v≠0 := (interior_reverse_good d r hr k).2
  have hu : Complex.normSq u≤Complex.normSq v := (interior_reverse_good d r hr k).1
  have ha : Complex.normSq a≤1 := by
    rcases lt_or_ge (k.val+1) (n+1) with h | h
    · exact (verblunsky_normSq_inner d k h).le
    · exact (verblunsky_admissible d).terminal k h |>.le
  change 0<(1-a*(r:ℂ)*u/v).re
  apply rightHalf_one_sub
  · rw [mul_assoc a (r:ℂ) u,Complex.normSq_div,map_mul]
    have hh := scaled_norm_le r hr u v hu
    apply (div_le_iff₀ (Complex.normSq_pos.mpr hv)).2
    exact (mul_le_mul_of_nonneg_left hh (Complex.normSq_nonneg a)).trans
      (mul_le_of_le_one_left (Complex.normSq_nonneg v) ha)
  · intro he
    have hf : jacobiRadialFactor d k r=0 := by unfold jacobiRadialFactor;change 1-a*(r:ℂ)*u/v=0;rw [he,sub_self]
    rw [factor_ratio d k r hr,div_eq_zero_iff] at hf
    exact hf.elim (all_reverse_good d h1 r hr k.succ) hv

private theorem prod_fin_div_step {m : ℕ} (f : Fin (m+1)→ℂ) (hf : ∀ i,f i≠0) :
    (∏ i : Fin m,f i.succ/f i.castSucc)=f (Fin.last m)/f 0 := by
  induction m with
  | zero => simp [div_self (hf 0)]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    change f 1/f 0*(∏ i : Fin m,f i.succ.succ/f i.castSucc.succ)=_
    rw [ih (fun i=>f i.succ) (fun i=>hf i.succ)]
    field_simp [hf 0,hf 1] <;> rfl

private theorem jacobiRadialFactor_prod {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    (∏ k,jacobiRadialFactor d k r)=∏ i,(1-star (d.z i)*(r:ℂ)) := by
  simp_rw [factor_ratio d _ r hr]
  rw [prod_fin_div_step _ (all_reverse_good d h1 r hr),reverse_zero,div_one,
    reverseValue,circleOP_reverse_last,Polynomial.eval_prod]
  simp

private theorem continuousOn_radialFactor {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) :
    ContinuousOn (jacobiRadialFactor d k) (Icc (0:ℝ) 1) := by
  unfold jacobiRadialFactor
  exact continuousOn_const.sub (((continuous_const.mul Complex.continuous_ofReal).mul
    (continuous_monicValue d k.castSucc)).continuousOn.div
    (continuous_reverseValue d k.castSucc).continuousOn
    (fun r hr=>(interior_reverse_good d r hr k).2))

private theorem log_sum_exp_eq {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    Complex.exp ((∑ k,Complex.log (jacobiRadialFactor d k r))-
      ∑ i,Complex.log (1-star (d.z i)*(r:ℂ)))=1 := by
  rw [Complex.exp_sub,Complex.exp_sum,Complex.exp_sum]
  have hA (k : Fin (n+1)) : jacobiRadialFactor d k r≠0 := by
    intro h
    have hp := jacobiRadialFactor_rightHalf d h1 k r hr
    simp [h] at hp
  have hB (i : Fin (n+1)) : 1-star (d.z i)*(r:ℂ)≠0 :=
    sub_ne_zero.mpr (Ne.symm (radial_node_ne_one _ (d.unit i) (h1 i) r hr))
  have heA (k : Fin (n+1)) := Complex.exp_log (hA k)
  have heB (i : Fin (n+1)) := Complex.exp_log (hB i)
  simp_rw [heA,heB]
  rw [jacobiRadialFactor_prod d h1 r hr]
  exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _=>hB i))

/-- Continuous complex logarithm sums with identical exponential and
initial value cannot differ by a nonzero multiple of \(2\pi i\)
along the connected segment. -/
private theorem exp_one_on_segment (D : ℝ→ℂ) (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (h0 : D 0=0) (hexp : ∀ r∈Icc (0:ℝ) 1,Complex.exp (D r)=1)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : D r=0 := by
  let f : ℝ→ℝ := fun t=>(D t).im/(2*Real.pi)
  have hf : ContinuousOn f (Icc (0:ℝ) 1) :=
    (Complex.continuous_im.comp_continuousOn hD).div_const _
  have hF0 : f 0=0 := by simp [f,h0]
  have hInt : ∀ t∈Icc (0:ℝ) 1,∃ k : ℤ,f t=(k:ℝ) := by
    intro t ht
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (hexp t ht)
    refine ⟨k,?_⟩
    unfold f
    rw [hk]
    simp [Complex.mul_im,Complex.mul_re]
    field_simp [Real.pi_ne_zero]
  have hi := (isPreconnected_Icc (a:=(0:ℝ)) (b:=1)).image f hf
  have hord := hi.ordConnected
  have himage0 : (0:ℝ)∈f '' Icc (0:ℝ) 1 := ⟨0,by simp,hF0⟩
  obtain ⟨k,hk⟩ := hInt r hr
  have hkimage : (k:ℝ)∈f '' Icc (0:ℝ) 1 := ⟨r,hr,hk⟩
  have hk0 : k=0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hk1 : (k:ℝ)≤(-1:ℝ) := by exact_mod_cast (show k≤ -1 by omega)
      have hmid : (-1/2:ℝ)∈f '' Icc (0:ℝ) 1 := hord.out hkimage himage0 (by constructor <;> linarith)
      obtain ⟨t,ht,he⟩ := hmid
      obtain ⟨j,hj⟩ := hInt t ht
      have hh : (2*j:ℤ)= -1 := by exact_mod_cast (show (2:ℝ)*(j:ℝ)= -1 by rw [← hj,he];norm_num)
      omega
    · have hk1 : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
      have hmid : (1/2:ℝ)∈f '' Icc (0:ℝ) 1 := hord.out himage0 hkimage (by constructor <;> linarith)
      obtain ⟨t,ht,he⟩ := hmid
      obtain ⟨j,hj⟩ := hInt t ht
      have hh : (2*j:ℤ)=1 := by exact_mod_cast (show (2:ℝ)*(j:ℝ)=1 by rw [← hj,he];norm_num)
      omega
  have hfzero : f r=0 := by simpa [hk0] using hk
  have him : (D r).im=0 := (div_eq_zero_iff.mp hfzero).resolve_right (by positivity)
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi (x:=D r) (y:=0) <;>
    simp [him,Real.pi_pos.le,Real.pi_pos,hexp r hr]

/-- Genuine equality of the individual principal logarithm sums,
valid for arbitrary finite spectral data avoiding the distinguished
point. This is stronger than a principal logarithm of the determinant. -/
private theorem jacobiRadialFactor_log_sum {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    ∑ k,Complex.log (jacobiRadialFactor d k r)=
      ∑ i,Complex.log (1-star (d.z i)*(r:ℂ)) := by
  let D : ℝ→ℂ := fun t=>(∑ k,Complex.log (jacobiRadialFactor d k t))-
    ∑ i,Complex.log (1-star (d.z i)*(t:ℂ))
  have hD : ContinuousOn D (Icc (0:ℝ) 1) := by
    apply ContinuousOn.sub
    · apply continuousOn_finset_sum
      intro k _
      exact (continuousOn_radialFactor d k).clog
        (fun t ht=>Complex.mem_slitPlane_iff.mpr (Or.inl (jacobiRadialFactor_rightHalf d h1 k t ht)))
    · apply continuousOn_finset_sum
      intro i _
      have hc : Continuous (fun t : ℝ=>1-star (d.z i)*(t:ℂ)) := by fun_prop
      apply hc.continuousOn.clog
      intro t ht
      apply Complex.mem_slitPlane_iff.mpr
      left
      apply rightHalf_one_sub
      · rw [map_mul,Complex.star_def,Complex.normSq_conj,d.unit i,one_mul,Complex.normSq_ofReal]
        nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
      · exact radial_node_ne_one _ (d.unit i) (h1 i) t ht
  have h0 : D 0=0 := by simp [D,jacobiRadialFactor]
  exact sub_eq_zero.mp (exp_one_on_segment D hD h0 (log_sum_exp_eq d h1) r hr)

private theorem deformAux_of_phaseSequence (n : ℕ) (q a : Fin (n+1)→ℂ)
    (hstep : ∀ i : Fin n,q i.succ=jacobiPhaseStep (q i.castSucc) (q i.castSucc*star (a i.castSucc))) :
    jacobiDeformAux n (q 0) a=fun i=>q i*star (a i) := by
  induction n with
  | zero =>
    funext i
    have hi : i=0 := Fin.eq_zero i
    subst i
    rfl
  | succ n ih =>
    have hstepTail (i : Fin n) :
        q i.succ.succ=jacobiPhaseStep (q i.castSucc.succ) (q i.castSucc.succ*star (a i.castSucc.succ)) :=
      hstep i.succ
    funext i
    refine Fin.cases ?_ (fun i=>?_) i
    · rfl
    · simp only [jacobiDeformAux,Fin.cons_succ]
      have hnext : q (0 : Fin (n+1)).succ=jacobiPhaseStep (q 0) (q 0*star (a 0)) := hstep 0
      rw [← hnext]
      exact congrFun (ih (fun j=>q j.succ) (fun j=>a j.succ) hstepTail) i

private theorem reverse_at_one {m : ℕ} (d : CircleData m) (k : Fin (m+1)) :
    reverseValue d k 1=star (monicValue d k 1) := by
  unfold reverseValue monicValue
  rw [Complex.ofReal_one,starReverse_eval _ _ (by simp),one_pow,one_mul]

private theorem monic_at_one_ne_zero {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) :
    monicValue d k.castSucc 1≠0 := by
  have h := (interior_reverse_good d 1 (by simp) k).2
  rw [reverse_at_one] at h
  exact fun he=>h (by simp [he])

private def supportPhase {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) : ℂ :=
  star (monicValue d k.castSucc 1)/monicValue d k.castSucc 1

private theorem supportPhase_step {n : ℕ} (d : CircleData (n+1)) (i : Fin n) :
    supportPhase d i.succ=
      jacobiPhaseStep (supportPhase d i.castSucc)
        (supportPhase d i.castSucc*star (verblunsky d i.castSucc)) := by
  let k : Fin (n+1) := i.castSucc
  let a := verblunsky d k
  let p := monicValue d k.castSucc 1
  let q := supportPhase d k
  let g := q*star a
  have hp : p≠0 := monic_at_one_ne_zero d k
  have hnew : monicValue d k.succ 1=p*(1-g) := by
    rw [monic_step,reverse_at_one,Complex.ofReal_one,one_mul]
    change p-star a*star p=p*(1-g)
    unfold g q supportPhase
    change p-star a*star p=p*(1-(star p/p)*star a)
    field_simp [hp] <;> ring
  have hnon : 1-g≠0 := by
    intro he
    have h := monic_at_one_ne_zero d i.succ
    change monicValue d k.succ 1≠0 at h
    exact h (by rw [hnew,he,mul_zero])
  change star (monicValue d k.succ 1)/monicValue d k.succ 1=jacobiPhaseStep q g
  rw [hnew,star_mul]
  unfold jacobiPhaseStep q supportPhase
  change star (1-g)*star p/(p*(1-g))=(star p/p)*star (1-g)/(1-g)
  field_simp [hp,hnon] <;> ring

/-- The native deformed coordinates coincide with the phase of the
actual intermediate monic polynomial at the distinguished point. -/
private theorem deformedVerblunsky_actual {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) :
    deformedVerblunskyParameters (verblunsky d) k=
      star (monicValue d k.castSucc 1)/monicValue d k.castSucc 1*star (verblunsky d k) := by
  have hq : supportPhase d 0=1 := by simp [supportPhase,monic_zero]
  have h := deformAux_of_phaseSequence n (supportPhase d) (verblunsky d) (supportPhase_step d)
  rw [hq] at h
  exact congrFun h k

private theorem jacobiRadialFactor_at_one {n : ℕ} (d : CircleData (n+1)) (k : Fin (n+1)) :
    jacobiRadialFactor d k 1=1-star (deformedVerblunskyParameters (verblunsky d) k) := by
  rw [jacobiRadialFactor,deformedVerblunsky_actual,reverse_at_one,Complex.ofReal_one,mul_one]
  simp only [star_mul,star_div,star_star]
  ring

/-- Exact equality of the principal log sums of the actual deformed
Verblunsky factors and individual spectral factors at the distinguished
point. The equality includes the imaginary parts as real numbers, not
merely modulo the period of the complex exponential. -/
theorem deformedVerblunsky_log_sum {n : ℕ} (d : CircleData (n+1)) (h1 : ∀ i,d.z i≠1) :
    ∑ k,Complex.log (1-star (deformedVerblunskyParameters (verblunsky d) k))=
      ∑ i,Complex.log (1-star (d.z i)) := by
  have h := jacobiRadialFactor_log_sum d h1 1 (by simp)
  simp only [jacobiRadialFactor_at_one,Complex.ofReal_one,mul_one] at h
  exact h

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
