module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.SmoothMean
public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.DualMultiplier
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Montgomery's primitive Dirichlet fourth-moment upper bound

On a logarithmic strip about the critical line, the fourth moment at a
fixed positive conductor is bounded by a constant times
φ(q) T (1 + log(q(1+T)))^4. The proof combines the exact smooth AFE for the
square, the mean majorants of the short and long contour blocks, conjugation
of the dual archimedean factor, and dyadic height summation. The weighted
family bound is a corollary.

Reference: H. L. Montgomery, *Topics in Multiplicative Number Theory*
(1971), Chapter 10, Theorem 10.1; H. E. Richert, *Lectures on Sieve Methods*
(1976), (6.2). This is an unconditional classical bound without an
epsilon loss; no assertion of conductor-optimality or moment asymptotics
is made. It supplies a classical mean-value input for zero-density work.
-/

@[expose] public section

open Complex Finset MeasureTheory Filter

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open DirichletAFE DirichletCharacter

/-- The actual fourth-moment integrand is integrable on every compact
height interval on the central strip, including conductor one. -/
theorem integrable_dirichlet_fourth_moment {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : σ<1) (T : ℝ) :
    IntegrableOn (fun t : ℝ=>‖LFunction χ ((σ:ℂ)+(t:ℂ)*I)‖^4) (Set.Icc (-T) T) := by
  have hc : Continuous (fun t:ℝ=>LFunction χ ((σ:ℂ)+(t:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : (σ:ℂ)+(t:ℂ)*I ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      simp at hr
      linarith
    exact ContinuousAt.comp (f:=fun x:ℝ=>(σ:ℂ)+(x:ℂ)*I) (g:=LFunction χ)
      (χ.differentiableAt_LFunction _ (Or.inl hn)).continuousAt
      (by fun_prop : Continuous (fun x:ℝ=>(σ:ℂ)+(x:ℂ)*I)).continuousAt
  exact (hc.norm.pow 4).continuousOn.integrableOn_Icc

open Classical in
/-- Sum of the actual primitive-character fourth moments over a height set. -/
noncomputable def primitiveMomentOn {q : ℕ} [NeZero q] (σ : ℝ) (E : Set ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∫ t in E, ‖LFunction χ ((σ:ℂ)+(t:ℂ)*I)‖^4

/-- Totalization at q=0 is used only to write modulus family sums; all
moment theorems concern strictly positive conductors. -/
noncomputable def primitiveFourthMoment (q : ℕ) (σ T : ℝ) : ℝ :=
  if h:q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    primitiveMomentOn (q:=q) σ (Set.Icc (-T) T)

theorem primitiveFourthMoment_eq {q : ℕ} [NeZero q] (σ T : ℝ) :
    primitiveFourthMoment q σ T = primitiveMomentOn (q:=q) σ (Set.Icc (-T) T) := by
  simp [primitiveFourthMoment,NeZero.ne q]

private def heightShell (U : ℝ) : Set ℝ :=
  Set.Icc (-U) U ∩ {t | U/2≤1+|t|}

private theorem heightShell_measurable (U : ℝ) : MeasurableSet (heightShell U) :=
  isClosed_Icc.measurableSet.inter
    (isClosed_le continuous_const (continuous_const.add continuous_abs)).measurableSet

private theorem momentOn_mono {q : ℕ} [NeZero q] {σ : ℝ} (hσ:σ<1)
    {E F : Set ℝ} {T : ℝ} (hF:F⊆Set.Icc (-T) T) (hEF:E⊆F) :
    primitiveMomentOn (q:=q) σ E≤primitiveMomentOn (q:=q) σ F := by
  unfold primitiveMomentOn
  exact sum_le_sum fun χ _=>setIntegral_mono_set
    ((integrable_dirichlet_fourth_moment χ hσ T).mono_set hF)
    (Eventually.of_forall fun _=>by positivity) hEF.eventuallySubset

private theorem exists_shell_fourth_moment_bound (B:ℝ) (hB:0<B) :
    ∃ C:ℝ,0<C ∧ ∀ {q U:ℕ} [NeZero q], 0<U → ∀ (σ:ℝ),
      1/4≤σ → σ≤3/4 →
      |σ-1/2|≤B/(1+Real.log ((2*q*U:ℕ):ℝ)) →
      primitiveMomentOn (q:=q) σ (heightShell U)≤
        C*(q.totient:ℝ)*U*(1+Real.log ((2*q*U:ℕ):ℝ))^4 := by
  classical
  obtain ⟨C,hC,hM⟩ := exists_smooth_square_mean_majorant B hB
  obtain ⟨D,hD,hD'⟩ := exists_dualMultiplier_bound B hB
  refine ⟨2*C*(1+D^4),by positivity,?_⟩
  intro q U _ hU σ hσ hσ' hstrip
  let E := Set.Icc (-(U:ℝ)) U
  let F := heightShell (U:ℝ)
  obtain ⟨G,hG0,hGi,hGp,hGm⟩ := hM (q:=q) hU σ hσ hσ' hstrip
  have hdualstrip : |(1-σ)-1/2|≤B/(1+Real.log ((2*q*U:ℕ):ℝ)) := by
    rw [show 1-σ-1/2=-(σ-1/2) by ring,abs_neg]
    exact hstrip
  obtain ⟨Gd,hGd0,hGdi,hGdp,hGdm⟩ :=
    hM (q:=q) hU (1-σ) (by linarith) (by linarith) hdualstrip
  let H (χ:DirichletCharacter ℂ q) (t:ℝ) := 2*(G χ t+D^4*Gd χ⁻¹ (-t))
  have hinterval : -(U:ℝ)≤U := by linarith [show (0:ℝ)≤U by positivity]
  have hF : F⊆E := Set.inter_subset_left
  have hH0 (χ:DirichletCharacter ℂ q) (t:ℝ) : 0≤H χ t :=
    mul_nonneg (by norm_num) (add_nonneg (hG0 χ t) (mul_nonneg (by positivity) (hGd0 _ _)))
  have hGdneg (χ:DirichletCharacter ℂ q) : IntegrableOn (fun t:ℝ=>Gd χ (-t)) E := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hinterval).mpr (hGdi χ)
    have hn := (IntervalIntegrable.iff_comp_neg (f:=Gd χ) (by finiteness)).mp hi
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hinterval).mp (by simpa only [neg_neg] using hn.symm)
  have hHi (χ:DirichletCharacter ℂ q) : IntegrableOn (H χ) E :=
    ((hGi χ).add ((hGdneg χ⁻¹).const_mul (D^4))).const_mul 2
  have hpoint (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) (t:ℝ) (ht:t∈F) :
      ‖LFunction χ ((σ:ℂ)+(t:ℂ)*I)‖^4≤H χ t := by
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    let x : ℂ := ∑' n:ℕ,smoothTerm χ s 2 n
    let y : ℂ := ∑' n:ℕ,smoothTerm χ⁻¹ (1-s) 2 n
    let d : ℂ := dualMultiplier χ s
    have ht0 : |t|≤U := abs_le.mpr ht.1
    have ht1 : (U:ℝ)/2≤1+|t| := ht.2
    have hs : 0<s.re := by simp [s]; linarith
    have hs' : s.re<1 := by simp [s]; linarith
    have he : (LFunction χ s)^2=x+d^2*y :=
      (smooth_approximate_functional_equation hχ hs hs' 2).2.2
    have hdual : 1-s=((1-σ:ℝ):ℂ)+((-t:ℝ):ℂ)*I := by unfold s; push_cast; ring
    have hx : ‖x‖^2≤G χ t := hGp χ t ht0 ht1
    have hy : ‖y‖^2≤Gd χ⁻¹ (-t) := by
      unfold y
      rw [hdual]
      exact hGdp χ⁻¹ (-t) (by simpa only [abs_neg] using ht0) (by simpa only [abs_neg] using ht1)
    have hd : ‖d‖≤D := hD' hU χ hχ σ t hσ hσ' hstrip ht0
    change ‖LFunction χ s‖^4≤H χ t
    calc
      _ = ‖(LFunction χ s)^2‖^2 := by rw [norm_pow]; ring
      _ = ‖x+d^2*y‖^2 := by rw [he]
      _ ≤ (‖x‖+‖d^2*y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ 2*(‖x‖^2+‖d^2*y‖^2) := by nlinarith [sq_nonneg (‖x‖-‖d^2*y‖)]
      _ ≤ H χ t := by
        rw [norm_mul,norm_pow,mul_pow]
        have hdm : (‖d‖^2)^2≤D^4 := by
          rw [← pow_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) hd 4
        unfold H
        exact mul_le_mul_of_nonneg_left (add_le_add hx
          (mul_le_mul hdm hy (by positivity) (by positivity))) (by norm_num)
  have hmono : primitiveMomentOn (q:=q) σ F≤
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,H χ t := by
    unfold primitiveMomentOn
    refine sum_le_sum fun χ hχ=>?_
    have hχ' := (mem_filter.mp hχ).2
    calc
      _ ≤ ∫ t in F,H χ t :=
          setIntegral_mono_on ((integrable_dirichlet_fourth_moment χ (by linarith) U).mono_set hF)
            ((hHi χ).mono_set hF) (heightShell_measurable _) (hpoint χ hχ')
      _ ≤ _ := setIntegral_mono_set (hHi χ) (Eventually.of_forall (hH0 χ)) hF.eventuallySubset
  have htime (χ:DirichletCharacter ℂ q) : (∫ t in E,Gd χ (-t))=∫ t in E,Gd χ t := by
    unfold E
    simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hinterval,
      intervalIntegral.integral_comp_neg,neg_neg]
  have hinv : (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,Gd χ⁻¹ (-t))=
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,Gd χ t := by
    simp_rw [htime]
    refine sum_bij' (fun χ _=>χ⁻¹) (fun χ _=>χ⁻¹) ?_ ?_ (fun _ _=>inv_inv _) (fun _ _=>inv_inv _) (fun _ _=>rfl)
    all_goals
      intro χ hχ
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [DirichletCharacter.isPrimitive_def,conductor_inv]
      exact (mem_filter.mp hχ).2
  have hint (χ:DirichletCharacter ℂ q) : (∫ t in E,H χ t)=
      2*((∫ t in E,G χ t)+D^4*(∫ t in E,Gd χ⁻¹ (-t))) := by
    unfold H
    rw [integral_const_mul,integral_add (hGi χ) ((hGdneg χ⁻¹).const_mul (D^4)),integral_const_mul]
  change primitiveMomentOn (q:=q) σ F≤_
  refine hmono.trans ?_
  simp_rw [hint]
  rw [← mul_sum,sum_add_distrib,← mul_sum,hinv]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hGm (mul_le_mul_of_nonneg_left hGdm (by positivity : 0≤D^4))) (by norm_num : 0≤(2:ℝ))
  refine hm.trans_eq ?_
  ring

private theorem momentOn_double_le {q : ℕ} [NeZero q] {σ : ℝ} (hσ:σ<1)
    {U : ℝ} (hU:0≤U) :
    primitiveMomentOn (q:=q) σ (Set.Icc (-(2*U)) (2*U))≤
      primitiveMomentOn (q:=q) σ (Set.Icc (-U) U)+primitiveMomentOn (q:=q) σ (heightShell (2*U)) := by
  let E := Set.Icc (-(2*U)) (2*U)
  let F := Set.Icc (-U) U
  let G := E\F
  have hFE : F⊆E := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hGE : G⊆E := Set.sdiff_subset
  have hGshell : G⊆heightShell (2*U) := by
    intro t ht
    refine ⟨ht.1,?_⟩
    have he : ¬|t|≤U := fun h=>ht.2 (abs_le.mp h)
    change 2*U/2≤1+|t|
    linarith [lt_of_not_ge he]
  have hdis : Disjoint F G := Set.disjoint_left.mpr fun t ht ht'=>ht'.2 ht
  have hcover : F∪G=E := Set.union_sdiff_cancel hFE
  classical
  unfold primitiveMomentOn
  rw [← sum_add_distrib]
  refine sum_le_sum fun χ _=>?_
  have hfi : IntegrableOn (fun t:ℝ=>‖LFunction χ ((σ:ℂ)+(t:ℂ)*I)‖^4) E :=
    integrable_dirichlet_fourth_moment χ hσ (2*U)
  change (∫ t in E, _)≤(∫ t in F,_)+(∫ t in heightShell (2*U),_)
  rw [← hcover,setIntegral_union hdis (measurableSet_Icc.diff measurableSet_Icc)
      (hfi.mono_set hFE) (hfi.mono_set hGE)]
  exact add_le_add le_rfl (setIntegral_mono_set (hfi.mono_set Set.inter_subset_left)
    (Eventually.of_forall fun _=>by positivity) hGshell.eventuallySubset)

/-- Montgomery's classical uniform primitive Dirichlet fourth-moment
upper bound on the logarithmic strip, including all positive moduli
and heights at least one. -/
theorem montgomery_primitive_fourth_moment (B : ℝ) (hB : 0<B) :
    ∃ C:ℝ,0<C ∧ ∀ (q:ℕ) (σ T:ℝ), 1≤q→1≤T→1/4≤σ→σ≤3/4→
      |σ-1/2|≤B/(1+Real.log ((q:ℝ)*(1+T)))→
      primitiveFourthMoment q σ T≤
        C*(q.totient:ℝ)*T*(1+Real.log ((q:ℝ)*(1+T)))^4 := by
  obtain ⟨C,hC,hShell⟩ := exists_shell_fourth_moment_bound (4*B) (by positivity)
  refine ⟨1024*C,by positivity,?_⟩
  intro q σ T hq hT hσ hσ' hstrip
  let _ : NeZero q := ⟨by omega⟩
  let U (j:ℕ) : ℕ := 2^j
  let L (j:ℕ) : ℝ := 1+Real.log ((2*q*U j:ℕ):ℝ)
  have hU0 (j:ℕ) : 0<U j := by unfold U; positivity
  have hN0 (j:ℕ) : 0<2*q*U j := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) (hU0 j)
  have hL1 (j:ℕ) : 1≤L j := by
    unfold L
    have h : (1:ℝ)≤((2*q*U j:ℕ):ℝ) := by exact_mod_cast hN0 j
    linarith [Real.log_nonneg h]
  have hUs (j:ℕ) : U (j+1)=2*U j := by unfold U; rw [pow_succ,mul_comm]
  have hLmono (j:ℕ) : L j≤L (j+1) := by
    unfold L
    have hh : 2*q*U j≤2*q*U (j+1) := by
      rw [hUs]
      exact Nat.mul_le_mul_left _ (by omega)
    exact add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hN0 j) (by exact_mod_cast hh))
  have hdyadic (j:ℕ) : |σ-1/2|≤4*B/L j →
      primitiveMomentOn (q:=q) σ (Set.Icc (-(U j:ℝ)) (U j:ℝ))≤
        2*C*(q.totient:ℝ)*U j*(L j)^4 := by
    induction j with
    | zero =>
      intro h
      have he : heightShell (U 0:ℝ)=Set.Icc (-(U 0:ℝ)) (U 0:ℝ) := by
        ext t
        simp only [heightShell,Set.mem_inter_iff,Set.mem_ofPred_eq,U,pow_zero,Nat.cast_one]
        exact ⟨And.left,fun ht=>⟨ht,by linarith [abs_nonneg t]⟩⟩
      rw [← he]
      refine (hShell (q:=q) (U:=U 0) (hU0 0) σ hσ hσ' h).trans ?_
      change C*(q.totient:ℝ)*U 0*L 0^4≤2*C*(q.totient:ℝ)*U 0*L 0^4
      gcongr
      linarith
    | succ j ih =>
      intro h
      have hp : |σ-1/2|≤4*B/L j := h.trans
        (div_le_div_of_nonneg_left (by positivity) (by linarith [hL1 j]) (hLmono j))
      have hinner := ih hp
      have houter := hShell (q:=q) (U:=U (j+1)) (hU0 (j+1)) σ hσ hσ' h
      have hsplit := momentOn_double_le (q:=q) (σ:=σ) (by linarith) (U:=(U j:ℝ)) (by positivity)
      have he : (2*(U j:ℝ))=(U (j+1):ℝ) := by rw [hUs,Nat.cast_mul]; norm_num
      rw [he] at hsplit
      refine (hsplit.trans (add_le_add hinner houter)).trans ?_
      change 2*C*(q.totient:ℝ)*U j*(L j)^4+C*(q.totient:ℝ)*U (j+1)*(L (j+1))^4≤_
      calc
        _ ≤ 2*C*(q.totient:ℝ)*U j*(L (j+1))^4+C*(q.totient:ℝ)*U (j+1)*(L (j+1))^4 := by
              gcongr
              exact hLmono j
        _ = _ := by rw [hUs,Nat.cast_mul]; norm_num; ring
  have hex : ∃ j:ℕ,T≤(U j:ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_ge T
    exact ⟨n,hn.trans (by exact_mod_cast n.lt_two_pow_self.le)⟩
  let j := Nat.find hex
  have hj : T≤(U j:ℝ) := Nat.find_spec hex
  have hj2 : (U j:ℝ)≤2*T := by
    by_cases hj0:j=0
    · rw [hj0]; norm_num [U]; linarith
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hk' : k<Nat.find hex := by change k<j; omega
      have hn : ¬T≤(U k:ℝ) := Nat.find_min hex hk'
      rw [hk,hUs,Nat.cast_mul]
      norm_num
      linarith
  let X:ℝ := (q:ℝ)*(1+T)
  have hX1 : 1≤X := by
    unfold X
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    nlinarith [mul_nonneg (show 0≤(q:ℝ)-1 by linarith) (show 0≤T by linarith)]
  have hLX : 1≤1+Real.log X := by linarith [Real.log_nonneg hX1]
  have hLbound : L j≤4*(1+Real.log X) := by
    unfold L
    have hNbound : ((2*q*U j:ℕ):ℝ)≤4*X := by
      unfold X
      push_cast
      nlinarith [mul_nonneg ((show (0:ℝ)≤q by positivity)) (show 0≤2*T-(U j:ℝ) by linarith)]
    have hlog := Real.log_le_log (by exact_mod_cast hN0 j) hNbound
    rw [Real.log_mul (by norm_num) (by linarith : X≠0)] at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),Real.log_nonneg hX1]
  have hstripJ : |σ-1/2|≤4*B/L j := by
    refine hstrip.trans ((div_le_div_iff₀ (by linarith [hLX]) (by linarith [hL1 j])).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hLbound hB.le]
  rw [primitiveFourthMoment_eq]
  have hm := hdyadic j hstripJ
  calc
    _ ≤ primitiveMomentOn (q:=q) σ (Set.Icc (-(U j:ℝ)) (U j:ℝ)) :=
        momentOn_mono (T:=U j) (by linarith) (by rfl) (Set.Icc_subset_Icc (by linarith) hj)
    _ ≤ _ := hm.trans (show _≤_ by
      calc
        _ ≤ 2*C*(q.totient:ℝ)*(2*T)*(4*(1+Real.log X))^4 := by
            gcongr
        _ = _ := by unfold X; ring)

/-- Weighted family corollary of the fixed-conductor Montgomery theorem. -/
theorem montgomery_hybrid_fourth_moment (B : ℝ) (hB : 0<B) :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (σ T:ℝ),1≤Q→1≤T→1/4≤σ→σ≤3/4→
      |σ-1/2|≤B/(1+Real.log ((Q:ℝ)*(1+T)))→
      (∑ q∈Icc 1 Q,((q:ℝ)/q.totient)*primitiveFourthMoment q σ T)≤
        C*(Q:ℝ)^2*T*(1+Real.log ((Q:ℝ)*(1+T)))^4 := by
  obtain ⟨C,hC,hM⟩ := montgomery_primitive_fourth_moment B hB
  refine ⟨C,hC,?_⟩
  intro Q σ T hQ hT hσ hσ' hstrip
  let L (q:ℕ) := 1+Real.log ((q:ℝ)*(1+T))
  have hL (q:ℕ) (hq:1≤q) : 1≤L q := by
    unfold L
    have hq' : (1:ℝ)≤q := by exact_mod_cast hq
    have h : (1:ℝ)≤q*(1+T) := one_le_mul_of_one_le_of_one_le hq' (by linarith)
    linarith [Real.log_nonneg h]
  have hpoint (q:ℕ) (hq:q∈Icc 1 Q) : ((q:ℝ)/q.totient)*primitiveFourthMoment q σ T≤
      C*(q:ℝ)*T*(L Q)^4 := by
    have hh := mem_Icc.mp hq
    have hLle : L q≤L Q := by
      unfold L
      exact add_le_add le_rfl (Real.log_le_log (mul_pos (by exact_mod_cast hh.1) (by linarith))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hh.2) (by linarith)))
    have hstrip' : |σ-1/2|≤B/L q := hstrip.trans
      (div_le_div_of_nonneg_left hB.le (by linarith [hL q hh.1]) hLle)
    have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.2 hh.1
    calc
      _ ≤ ((q:ℝ)/q.totient)*(C*(q.totient:ℝ)*T*(L q)^4) :=
          mul_le_mul_of_nonneg_left (hM q σ T hh.1 hT hσ hσ' hstrip') (by positivity)
      _ = C*(q:ℝ)*T*(L q)^4 := by field_simp
      _ ≤ _ := by gcongr; linarith [hL q hh.1]
  calc
    _ ≤ ∑ q∈Icc 1 Q,C*(q:ℝ)*T*(L Q)^4 := sum_le_sum hpoint
    _ ≤ ∑ q∈Icc 1 Q,C*(Q:ℝ)*T*(L Q)^4 := by
      refine sum_le_sum fun q hq=>?_
      gcongr
      exact_mod_cast (mem_Icc.mp hq).2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      unfold L
      ring

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
