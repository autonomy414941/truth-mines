module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Regulator
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Topology.Hom.ContinuousEval

/-!
# The common-ray tempered boundary

All independent real cutoffs are controlled by one Taylor expansion in
the common positive direction. Its remainder weight cancels the tube
singularity with only linear derivative order, irrespective of the
number of time variables. A convex-cube comparison gives the actual
joint limit, not just a collection of fixed-ray boundary values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators Interval SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

section Taylor

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private def taylorRay (e t : ℝ) : ℝ := 1+t*(e-1)

private theorem taylorRay_pos {e t : ℝ} (he : 0<e) (ht : t∈Icc (0:ℝ) 1) :
    0<taylorRay e t := by
  unfold taylorRay
  rcases eq_or_lt_of_le ht.2 with rfl|ht'
  · simp [he]
  · nlinarith [mul_nonneg ht.1 he.le]

private theorem taylorRay_le_one {e t : ℝ} (he : e≤1) (ht : 0≤t) :
    taylorRay e t ≤ 1 := by
  unfold taylorRay
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr he)]

private def rayRemainder (f : ℝ→H) (p : ℕ) (e t : ℝ) : H :=
  ((1-t)^p) • iteratedFDeriv ℝ (p+1) f (taylorRay e t) (fun _ => e-1)

private def rayTaylorPolynomial (f : ℝ→H) (p : ℕ) (e : ℝ) : H :=
  ∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ j f 1 (fun _ => e-1)

private theorem rayRemainder_bound {f : ℝ→H} {p : ℕ} {C : ℝ} (hC : 0≤C)
    (hf : ∀ s∈Ioc (0:ℝ) 1,‖iteratedFDeriv ℝ (p+1) f s‖≤C*(s⁻¹)^p)
    {e t : ℝ} (he : e∈Ioc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    ‖rayRemainder f p e t‖≤C := by
  let s := taylorRay e t
  have hs : s∈Ioc (0:ℝ) 1 := ⟨taylorRay_pos he.1 ht,taylorRay_le_one he.2 ht.1⟩
  have hb : 0≤1-t := sub_nonneg.mpr ht.2
  have hts : 1-t≤s := by
    dsimp [s,taylorRay]
    nlinarith [mul_nonneg ht.1 he.1.le]
  have hDir : ‖e-1‖≤1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
  have hPow : (∏ _i : Fin (p+1),‖e-1‖)≤1 := by
    rw [Finset.prod_const,Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hDir
  have hh := (iteratedFDeriv ℝ (p+1) f s).le_opNorm (fun _ => e-1)
  have h₁ : ‖iteratedFDeriv ℝ (p+1) f s (fun _ => e-1)‖≤C*s⁻¹^p :=
    hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hPow).trans (hf _ hs))
  unfold rayRemainder
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hb _)]
  refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hb _)).trans ?_
  change (1-t)^p*(C*s⁻¹^p)≤C
  rw [mul_left_comm,←mul_pow]
  refine mul_le_of_le_one_right hC ?_
  exact pow_le_one₀ (mul_nonneg hb (inv_nonneg.mpr hs.1.le))
    (by rw [←div_eq_mul_inv]; exact (div_le_one₀ hs.1).mpr hts)

private theorem rayTaylor_at {f : ℝ→H} {p : ℕ}
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {e : ℝ} (he : 0<e) :
    f e=rayTaylorPolynomial f p e+(p.factorial:ℝ)⁻¹ • (∫ t in (0:ℝ)..1,rayRemainder f p e t) := by
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ (p+1:ℕ) f (1+t • (e-1)) := hF _ (taylorRay_pos he ht)
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (x:=1) (y:=e-1) (n:=p) hD
  rw [show 1+(e-1)=e by ring] at h
  exact h

/-- Uniform Taylor estimate with the singular power canceled by its remainder weight. -/
private theorem polynomial_ray_taylor_uniform_bound (f : ℝ→H) (p : ℕ)
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {C : ℝ} (hC : 0≤C)
    (hf : ∀ s∈Ioc (0:ℝ) 1,‖iteratedFDeriv ℝ (p+1) f s‖≤C*(s⁻¹)^p)
    (e : ℝ) (he : e∈Ioc (0:ℝ) 1) :
    ‖f e‖ ≤
      (∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j f 1‖) + (p.factorial:ℝ)⁻¹*C := by
  have hP : ‖rayTaylorPolynomial f p e‖ ≤
      ∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j f 1‖ := by
    unfold rayTaylorPolynomial
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j.factorial:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hDir : ‖e-1‖≤1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
    have hprod : (∏ _i : Fin j, ‖e-1‖)≤1 := by
      rw [Finset.prod_const,Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hDir
    exact ((iteratedFDeriv ℝ j f 1).le_opNorm (fun _ => e-1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hprod)
  have hI : ‖∫ t in (0:ℝ)..1,rayRemainder f p e t‖ ≤ C := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (fun t ht => rayRemainder_bound hC hf he
        (by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
    simpa using h
  rw [rayTaylor_at hF he.1]
  refine (norm_add_le _ _).trans (add_le_add hP ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(p.factorial:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure]

def positiveRealCutoffs (k : ℕ) : Set (Fin k → ℝ) := {s | ∀ i, 0<s i}

def smallCutoffCube (k : ℕ) : Set (Fin k → ℝ) := {s | ∀ i, s i ∈ Ioc (0:ℝ) (1/2)}

abbrev iteratedTimeTests {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ)) (j : ℕ) : 𝓢(E,ℂ) :=
  LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢(E,ℂ) (fun _ : Fin j => K.lift (fun _ => 1)) f

private def commonRay {k : ℕ} (K : Regulator k E) (s : Fin k → ℝ) (f : 𝓢(E,ℂ)) (t : ℝ) :=
  testedPair K f (rayCutoff (realVectorCutoff s) (fun _ => 1) (t:ℂ))

private theorem commonRay_cutoff {k : ℕ} (s : Fin k → ℝ) (t : ℝ) :
    rayCutoff (realVectorCutoff s) (fun _ => 1) (t:ℂ) = realVectorCutoff (fun i => s i+t) := by
  funext i
  simp [rayCutoff,realVectorCutoff]

private theorem commonRay_deriv {k : ℕ} (K : Regulator k E) (s : Fin k → ℝ)
    (hs : ∀ i, 0<s i) (f : 𝓢(E,ℂ)) {t : ℝ} (ht : 0<t) :
    HasDerivAt (commonRay K s f)
      (I*commonRay K s (timeGradient (K.lift (fun _ => 1)) f) t) t := by
  apply testedPair_derivative
  rw [commonRay_cutoff]
  exact realVectorCutoff_mem (fun i => add_pos (hs i) ht)

private theorem commonRay_smooth {k : ℕ} (K : Regulator k E) (s : Fin k → ℝ)
    (hs : ∀ i,0<s i) (f : 𝓢(E,ℂ)) (p : ℕ) (t : ℝ) (ht : 0≤t) :
    ContDiffAt ℝ (p+1:ℕ) (commonRay K s f) t := by
  let v : Fin k → ℝ := fun _ => 1
  have hz : (t:ℂ) ∈ rayEnd (realVectorCutoff s) v := by
    change rayCutoff (realVectorCutoff s) (fun _ => 1) (t:ℂ) ∈ positiveProductTube k
    rw [commonRay_cutoff]
    exact realVectorCutoff_mem (fun i => add_pos_of_pos_of_nonneg (hs i) ht)
  have hA := (testedPair_hol K f (realVectorCutoff s) v).analyticAt
    ((rayEnd_open (realVectorCutoff s) v).mem_nhds hz)
  have hD := hA.contDiffAt (n:=(p+1:ℕ))
  exact (hD.restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt

private theorem commonRay_iteratedDeriv {k : ℕ} (K : Regulator k E) (s : Fin k → ℝ)
    (hs : ∀ i,0<s i) (f : 𝓢(E,ℂ)) (j : ℕ) :
    ∀ t>0, iteratedDeriv j (commonRay K s f) t = I^j * commonRay K s (iteratedTimeTests K f j) t := by
  induction j with
  | zero => simp [iteratedTimeTests]
  | succ j ih =>
    intro t ht
    have hN : (fun v => I^j * commonRay K s (iteratedTimeTests K f j) v) =ᶠ[𝓝 t]
        iteratedDeriv j (commonRay K s f) := by
      filter_upwards [Ioi_mem_nhds ht] with v hv
      exact (ih v hv).symm
    have h := ((commonRay_deriv K s hs (iteratedTimeTests K f j) ht).const_mul (I^j)).congr_of_eventuallyEq hN.symm
    have hj : iteratedTimeTests K f (j+1) =
        timeGradient (K.lift (fun _ => 1)) (iteratedTimeTests K f j) := rfl
    simpa only [iteratedDeriv_succ,hj,pow_succ,mul_assoc] using h.deriv

def cutoffCoefficient {k : ℕ} (K : Regulator k E) : ℝ :=
  K.coefficient * 3^K.timeOrder * (1+(k:ℝ))^K.timeOrder

private theorem commonRay_bound {k : ℕ} (K : Regulator k E) (s : Fin k → ℝ)
    (hs : s ∈ smallCutoffCube k) (f : 𝓢(E,ℂ)) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖commonRay K s f t‖ ≤ cutoffCoefficient K * (t⁻¹)^K.timeOrder *
      (∫ x, (1+‖x‖)^K.spaceOrder * ‖f x‖) := by
  let z := realVectorCutoff (fun i => s i+t)
  have hz : z ∈ positiveProductTube k :=
    realVectorCutoff_mem fun i => add_pos (hs i).1 ht.1
  have hZ i : t ≤ (z i).re := by
    change t ≤ s i+t
    linarith [(hs i).1]
  have hn : ‖z‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).2
    intro i
    change ‖((s i+t:ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by linarith [(hs i).1,ht.1])]
    linarith [(hs i).2,ht.2]
  have hsum : ∑ i, (z i).re⁻¹ ≤ (k:ℝ)*t⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin k, t⁻¹ := Finset.sum_le_sum fun i _ => inv_anti₀ ht.1 (hZ i)
      _ = _ := by simp [nsmul_eq_mul]
  have hsum0 : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le
  have htInv : 1≤t⁻¹ := by rw [one_le_inv₀ ht.1]; exact ht.2
  have hK := K.coefficient_nonneg
  have hL : 0≤∫ x, (1+‖x‖)^K.spaceOrder * ‖f x‖ :=
    integral_nonneg (fun _ => by positivity)
  change ‖testedPair K f (rayCutoff (realVectorCutoff s) (fun _ => 1) (t:ℂ))‖ ≤ _
  rw [commonRay_cutoff]
  refine (testedPair_bound K f hz).trans ?_
  unfold cutoffCoefficient
  rw [mul_assoc (K.coefficient * 3^K.timeOrder),←mul_pow]
  gcongr <;> linarith

/-- Uniform bound on the entire small positive cutoff cube using a
single common-ray expansion and only the first p+1 time derivatives. -/
theorem cube_bound_of_weights {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ))
    {J : ℝ} (hJ : 0≤J) (hWeight : ∀ j≤K.timeOrder+1,
      (∫ x, (1+‖x‖)^K.spaceOrder * ‖iteratedTimeTests K f j x‖) ≤ J)
    (s : Fin k → ℝ) (hs : s ∈ smallCutoffCube k) :
    ‖testedPair K f (realVectorCutoff s)‖ ≤
      ((K.timeOrder+2:ℕ):ℝ)*cutoffCoefficient K*J := by
  let p := K.timeOrder
  let D := cutoffCoefficient K * J
  have hD : 0≤D := by dsimp [D,cutoffCoefficient]; positivity [K.coefficient_nonneg]
  have hS (i : Fin k) : 0<s i := (hs i).1
  have hDerv (j : ℕ) (hj : j≤p+1) (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ j (commonRay K s f) t‖≤D*(t⁻¹)^p := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, commonRay_iteratedDeriv K s hS f j t ht.1,
      norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
    refine (commonRay_bound K s hs (iteratedTimeTests K f j) t ht).trans ?_
    calc
      _ ≤ cutoffCoefficient K*(t⁻¹)^p*J :=
        mul_le_mul_of_nonneg_left (hWeight j hj) (by dsimp [cutoffCoefficient,p]; positivity [K.coefficient_nonneg, ht.1])
      _ = _ := by dsimp [D,p]; ring
  have hE (e : ℝ) (he : e∈Ioc (0:ℝ) 1) : ‖commonRay K s f e‖≤((p+2:ℕ):ℝ)*D := by
    refine (polynomial_ray_taylor_uniform_bound (commonRay K s f) p
      (fun t ht => commonRay_smooth K s hS f p t ht.le) hD (hDerv (p+1) le_rfl) e he).trans ?_
    have hF (j : ℕ) : (j.factorial:ℝ)⁻¹≤1 := by
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1≤j.factorial from Nat.factorial_pos j)
    have hOne (j : ℕ) (hj : j ∈ Finset.range (p+1)) :
        ‖iteratedFDeriv ℝ j (commonRay K s f) 1‖≤D := by
      simpa using hDerv j (by have := Finset.mem_range.mp hj; omega) 1 ⟨zero_lt_one,le_rfl⟩
    calc
      _ ≤ (∑ _j ∈ Finset.range (p+1), D) + D := by
        apply add_le_add
        · exact Finset.sum_le_sum fun j hj =>
            (mul_le_of_le_one_left (norm_nonneg _) (hF j)).trans (hOne j hj)
        · exact mul_le_of_le_one_left hD (hF p)
      _ = _ := by simp [nsmul_eq_mul]; push_cast; ring
  have hT : Tendsto (commonRay K s f) (𝓝[>] (0:ℝ))
      (𝓝 (testedPair K f (realVectorCutoff s))) := by
    have h := ((commonRay_smooth K s hS f 0 0 le_rfl).continuousAt.tendsto)
    simpa [commonRay,rayCutoff_zero] using h.mono_left nhdsWithin_le_nhds
  have hV : ‖testedPair K f (realVectorCutoff s)‖≤((p+2:ℕ):ℝ)*D := by
    apply le_of_tendsto hT.norm
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with e he he'
    exact hE e ⟨he,he'.le⟩
  exact hV.trans_eq (by dsimp [D,p]; ring)

theorem weightedSchwartzL1_continuous_bound (p : ℕ) :
    ∃ b : 𝓢(E,ℂ)→ℝ, Continuous b ∧ b 0=0 ∧
      ∀ f, (∫ w,(1+‖w‖)^p*‖f w‖)≤b f := by
  let μ : Measure (E) := volume
  let L := μ.integrablePower
  let C := (2:ℝ)^L*(∫ w,(1+‖w‖)^(-(L:ℝ)) ∂μ)
  let Q (d : ℕ) (f : 𝓢(E,ℂ)) :=
    SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ (d+L) 0 f
  let b (f : 𝓢(E,ℂ)) := (2:ℝ)^(p-1)*(C*Q 0 f+C*Q p f)
  have hQ (d : ℕ) : Continuous (Q d) :=
    ((schwartz_withSeminorms ℂ (E) ℂ).continuous_seminorm (0,0)).add
      ((schwartz_withSeminorms ℂ (E) ℂ).continuous_seminorm (d+L,0))
  have hI (d : ℕ) (f : 𝓢(E,ℂ)) :
      (∫ w,‖w‖^d*‖f w‖ ∂μ)≤C*Q d f := by
    simpa only [C,Q,L,norm_iteratedFDeriv_zero] using f.integral_pow_mul_iteratedFDeriv_le ℂ μ d 0
  refine ⟨b,continuous_const.mul ((continuous_const.mul (hQ 0)).add (continuous_const.mul (hQ p))),?_,?_⟩
  · simp [b,Q]
  · intro f
    have hJ₀ : Integrable (fun w => ‖f w‖) μ := f.integrable.norm
    have hJ₁ : Integrable (fun w => ‖w‖^p*‖f w‖) μ := f.integrable_pow_mul μ p
    have hJ : Integrable (fun w => (1+‖w‖)^p*‖f w‖) μ :=
      weightedSchwartz_integrable p f
    calc
      (∫ w,(1+‖w‖)^p*‖f w‖) ≤ ∫ w, (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖) ∂μ := by
        apply integral_mono hJ ((hJ₀.add hJ₁).const_mul _)
        intro w
        have hw := mul_le_mul_of_nonneg_right (add_pow_le (zero_le_one : (0:ℝ)≤1) (norm_nonneg w) p)
          (norm_nonneg (f w))
        change (1+‖w‖)^p*‖f w‖ ≤ (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖)
        refine (hw.trans_eq ?_)
        rw [one_pow]
        ring
      _ = (2:ℝ)^(p-1)*((∫ w,‖w‖^(0:ℕ)*‖f w‖ ∂μ)+(∫ w,‖w‖^p*‖f w‖ ∂μ)) := by
        rw [integral_const_mul,integral_add hJ₀ hJ₁]
        simp only [pow_zero,one_mul]
      _ ≤ b f := mul_le_mul_of_nonneg_left (add_le_add (hI 0 f) (hI p f)) (by positivity)

/-- A fixed continuous seminorm bound valid at all independent small
cutoffs. It controls the genuine joint limit and moving test pairings. -/
theorem cube_uniform_bound {k : ℕ} (K : Regulator k E) :
    ∃ B : 𝓢(E,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ f s, s∈smallCutoffCube k → ‖testedPair K f (realVectorCutoff s)‖≤B f := by
  obtain ⟨b,hbc,hb0,hb⟩ := weightedSchwartzL1_continuous_bound K.spaceOrder (E:=E)
  let p := K.timeOrder
  let J (f : 𝓢(E,ℂ)) := ∑ j ∈ Finset.range (p+2), b (iteratedTimeTests K f j)
  have htc (j : ℕ) : Continuous (fun f : 𝓢(E,ℂ) => iteratedTimeTests K f j) :=
    (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢(E,ℂ) (fun _ : Fin j => K.lift (fun _ => 1))).continuous
  have ht0 (j : ℕ) : iteratedTimeTests K (0:𝓢(E,ℂ)) j=0 :=
    map_zero (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢(E,ℂ) (fun _ : Fin j => K.lift (fun _ => 1)))
  have hbN (f : 𝓢(E,ℂ)) : 0≤b f := (integral_nonneg (fun _ => by positivity)).trans (hb f)
  have hJ0 (f : 𝓢(E,ℂ)) : 0≤J f := Finset.sum_nonneg fun _ _ => hbN _
  let B (f : 𝓢(E,ℂ)) := ((p+2:ℕ):ℝ)*cutoffCoefficient K*J f
  refine ⟨B, continuous_const.mul (continuous_finsetSum _ (fun j _ => hbc.comp (htc j))),
    by simp only [B,J,ht0,hb0,Finset.sum_const_zero,mul_zero], ?_⟩
  intro f s hs
  apply cube_bound_of_weights K f (hJ0 f) _ s hs
  intro j hj
  exact (hb (iteratedTimeTests K f j)).trans
    (Finset.single_le_sum (fun j _ => hbN _) (Finset.mem_range.mpr (by omega)))

private theorem direction_continuous {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ)) :
    Continuous (fun v : Fin k→ℝ => timeGradient (K.lift v) f) := by
  classical
  have heq (v : Fin k→ℝ) : (∑ i : Fin k, v i • (Pi.single i (1:ℝ)))=v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_apply,h,Ne.symm h]
    · simp
  have hVec (v : Fin k→ℝ) : K.lift v=∑ i : Fin k,v i • K.lift (Pi.single i 1) := by
    calc
      K.lift v=K.lift (∑ i : Fin k, v i • Pi.single i (1:ℝ)) := congrArg K.lift (heq v).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  have e : (fun v : Fin k→ℝ => timeGradient (K.lift v) f)=
      fun v => ∑ i : Fin k,v i • timeGradient (K.lift (Pi.single i 1)) f := by
    funext v
    ext w
    simp only [timeGradient,SchwartzMap.lineDerivOpCLM_eq,ContinuousLinearMap.comp_apply,SchwartzMap.evalCLM_apply_apply,
      SchwartzMap.fderivCLM_apply,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
    rw [hVec v,map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul ..)
  rw [e]
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

private theorem gradient_at_zero {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ)) :
    timeGradient (K.lift (0:Fin k→ℝ)) f=0 := by
  ext w
  simp [timeGradient,SchwartzMap.lineDerivOpCLM_eq,SchwartzMap.evalCLM_apply_apply]

private theorem cube_comparison {k : ℕ} (K : Regulator k E) (B : 𝓢(E,ℂ)→ℝ)
    (hB : ∀ f e,e∈smallCutoffCube k → ‖testedPair K f (realVectorCutoff e)‖≤B f)
    (f : 𝓢(E,ℂ)) {e u : Fin k→ℝ} (he : e∈smallCutoffCube k) (hu : u∈smallCutoffCube k) :
    ‖testedPair K f (realVectorCutoff u)-
      testedPair K f (realVectorCutoff e)‖ ≤ B (timeGradient (K.lift (u-e)) f) := by
  let v := u-e
  let g := timeGradient (K.lift v) f
  let a (s : ℝ) : Fin k→ℝ := fun i => e i+s*(v i)
  have ha (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : a s∈smallCutoffCube k := by
    intro i
    have hc := (convex_Ioc (𝕜:=ℝ) (0:ℝ) (1/2)) (he i) (hu i)
      (show 0≤1-s from sub_nonneg.mpr hs.2) hs.1 (show 1-s+s=1 by ring)
    have hEq : (1-s) • e i+s • u i=a s i := by
      simp only [smul_eq_mul,a,v,Pi.sub_apply]
      ring
    rwa [hEq] at hc
  let b := realVectorCutoff e
  let J (s : ℝ) := testedPair K f (rayCutoff b v (s:ℂ))
  let J' (s : ℝ) := I*testedPair K g (rayCutoff b v (s:ℂ))
  have hz (s : ℝ) : rayCutoff b v (s:ℂ)=realVectorCutoff (a s) := by
    funext i
    simp [b,rayCutoff,realVectorCutoff,a,v]
  have hJ (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivWithinAt J (J' s) (Icc 0 1) s := by
    have hp : rayCutoff b v (s:ℂ)∈positiveProductTube k := by
      rw [hz]
      exact realVectorCutoff_mem (fun i => (ha s hs i).1)
    exact (testedPair_derivative K b v f s hp).hasDerivWithinAt
  have hJ' (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖J' s‖≤B g := by
    unfold J'
    rw [norm_mul,Complex.norm_I,one_mul,hz]
    exact hB g _ (ha s hs)
  have he0 : a 0=e := by funext i; simp [a]
  have hu1 : a 1=u := by funext i; simp [a,v]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hJ hJ' (convex_Icc (0:ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa only [J,hz,he0,hu1,sub_zero,norm_one,mul_one,g,v] using h

theorem positiveCutoffs_neBot (k : ℕ) :
    (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)).NeBot := by
  have hD : Tendsto (fun s : ℝ => fun _ : Fin k => s) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun s : ℝ => fun _ : Fin k => s) := continuous_pi fun _ => continuous_id
      exact (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with s hs
      exact fun _ => hs
  exact hD.neBot

theorem smallCutoff_eventually (k : ℕ) :
    ∀ᶠ e in 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ), e∈smallCutoffCube k := by
  let Q : Set (Fin k→ℝ) := ⋂ i,{e | e i<1/2}
  have hQ : IsOpen Q := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hQ₀ : (0:Fin k→ℝ)∈Q := mem_iInter.mpr (fun _ => by norm_num)
  filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k) (a:=(0:Fin k→ℝ)),
    nhdsWithin_le_nhds (hQ.mem_nhds hQ₀)] with e he hqe
  exact fun i => ⟨he i,(mem_iInter.mp hqe i).le⟩

theorem joint_boundary {k : ℕ} (K : Regulator k E) :
    ∃ W : 𝓢(E,ℂ)→L[ℂ]ℂ, ∀ f,
      Tendsto (fun e : Fin k→ℝ => testedPair K f (realVectorCutoff e))
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W f)) := by
  let N := 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)
  haveI : N.NeBot := positiveCutoffs_neBot k
  have hSmall : ∀ᶠ e in N, e∈smallCutoffCube k := smallCutoff_eventually k
  obtain ⟨B,hBc,hB0,hB⟩ := cube_uniform_bound K
  let U (f : 𝓢(E,ℂ)) (e : Fin k→ℝ) := testedPair K f (realVectorCutoff e)
  have hLim (f : 𝓢(E,ℂ)) : ∃ w : ℂ, Tendsto (U f) N (𝓝 w) := by
    apply cauchy_map_iff_exists_tendsto.mp
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    let L (v : Fin k→ℝ) := B (timeGradient (K.lift v) f)
    have hLc : Continuous L := hBc.comp (direction_continuous K f)
    have hL0 : L 0=0 := by unfold L; rw [gradient_at_zero,hB0]
    have h₀ : N≤𝓝 (0:Fin k→ℝ) := nhdsWithin_le_nhds
    have hd : Tendsto (fun p : (Fin k→ℝ)×(Fin k→ℝ) => p.1-p.2) (N×ˢ N) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_fst.mono_right h₀).sub (tendsto_snd.mono_right h₀)
    have hV : Tendsto (fun p : (Fin k→ℝ)×(Fin k→ℝ) => L (p.1-p.2)) (N×ˢ N) (𝓝 0) := by
      simpa only [hL0,Function.comp_def] using ((hLc.continuousAt (x:=0)).tendsto.comp hd)
    filter_upwards [tendsto_fst.eventually hSmall,tendsto_snd.eventually hSmall,
      hV.eventually (gt_mem_nhds hε)] with p hp hq hL
    rw [dist_eq_norm]
    exact (cube_comparison K B hB f hq hp).trans_lt hL
  choose W hW using hLim
  have hAdd (f g : 𝓢(E,ℂ)) : W (f+g)=W f+W g := by
    apply tendsto_nhds_unique (hW (f+g))
    apply ((hW f).add (hW g)).congr'
    filter_upwards [hSmall] with e he
    have hp : realVectorCutoff e∈positiveProductTube k := realVectorCutoff_mem (fun i => (he i).1)
    change testedPair K f _+testedPair K g _=testedPair K (f+g) _
    unfold testedPair
    rw [←integral_add (testedPair_integrable K f hp) (testedPair_integrable K g hp)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_add])
  have hSmul (c : ℂ) (f : 𝓢(E,ℂ)) : W (c•f)=c•W f := by
    apply tendsto_nhds_unique (hW (c•f))
    apply ((hW f).const_smul c).congr'
    filter_upwards with e
    change c*testedPair K f _=testedPair K (c•f) _
    unfold testedPair
    rw [←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [SchwartzMap.smul_apply,smul_eq_mul]; ring)
  let L : 𝓢(E,ℂ)→ₗ[ℂ]ℂ := ⟨⟨W,hAdd⟩,hSmul⟩
  have hBd (f : 𝓢(E,ℂ)) : ‖L f‖≤B f :=
    le_of_tendsto (hW f).norm (hSmall.mono fun e he => hB f e he)
  have hNorm : Tendsto (fun f => ‖L f‖) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hBd (by simpa only [hB0] using (hBc.continuousAt (x:=0)).tendsto)
  have hC : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,L.map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact hNorm
  exact ⟨⟨L,hC⟩,hW⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
