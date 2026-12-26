module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundPrincipal

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. `R_π`-Even Subspaces `SphereEvenH`, `SphereEvenMeanZeroH`, `SphereEvenL2H` -/
lemma convex_openBox2 : Convex ℝ openBox2 :=
  (convex_Ioo (-2 : ℝ) 2).prod (convex_Ioo (-2 : ℝ) 2)

lemma zero_mem_openBox2 : ((0 : ℝ), (0 : ℝ)) ∈ openBox2 :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

lemma eq_at_origin_on_openBox2_of_pderiv_zero {f : Pt2 → ℝ}
    (hf : ∀ p ∈ openBox2, DifferentiableAt ℝ f p)
    (hX : ∀ p ∈ openBox2, pderivX f p = 0)
    (hY : ∀ p ∈ openBox2, pderivY f p = 0) :
    ∀ p ∈ openBox2, f p = f (0, 0) := by
  have hdiffOn : DifferentiableOn ℝ f openBox2 :=
    fun q hq => (hf q hq).differentiableWithinAt
  have hfd0 : ∀ q ∈ openBox2, fderivWithin ℝ f openBox2 q = 0 := by
    intro q hq
    rw [fderivWithin_of_isOpen isOpen_openBox2 hq]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_pt2_apply, hX q hq, hY q hq]
    simp
  intro p hp
  exact convex_openBox2.is_const_of_fderivWithin_eq_zero hdiffOn hfd0 hp zero_mem_openBox2

lemma sum_killVec_mul_killChart (g : Pt2 → ℝ) (b : Bool) (p : Pt2) :
    (∑ j : Fin 3, killVecX b j p * killChart b j g p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivX g p) ∧
    (∑ j : Fin 3, killVecY b j p * killChart b j g p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivY g p) := by
  cases b <;>
    (simp only [Fin.sum_univ_three]
     dsimp [killChart, killVecX, killVecY, poleSign, normSq2]
     constructor <;> ring)

lemma sphereLapH_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (sphereLapH r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (sphereLapH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma oneSubSphereLapCLM_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (oneSubSphereLapCLM r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (oneSubSphereLapCLM s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma evalChartH_sphereIncl {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH r hr (sphereIncl s r hrs u) b p = evalChartH s (hr.trans hrs) u b p := by
  have hs : ([] : List Bool).length + 2 ≤ s := by simp; omega
  by_cases hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · rw [evalChartH_eq_box r hr _ b hp, evalChartH_eq_box s (hr.trans hrs) u b hp]
    refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (evalIterPDerivCLM r [] hr b p hp).comp (sphereIncl s r hrs))
      (L₂ := evalIterPDerivCLM s [] hs b p hp) fun f => ?_)) u
    simp
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle
      exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have htr_mem : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    unfold evalChartH
    simp only [hp, ↓reduceDIte]
    refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (evalIterPDerivCLM r [] hr (!b) (stereoTransition2 p) htr_mem).comp (sphereIncl s r hrs))
      (L₂ := evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_mem) fun f => ?_)) u
    simp

lemma inner_sphereLapH_zero_self (u : SphereH 2) :
    inner ℝ (sphereLapH 0 u) (sphereIncl 2 0 (by omega) u) =
      -∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) u)‖ ^ 2 := by
  let Φ₁ : SphereH 2 → ℝ := fun w => inner ℝ (sphereLapH 0 w) (sphereIncl 2 0 (by omega) w)
  let Φ₂ : SphereH 2 → ℝ := fun w =>
    -∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) w)‖ ^ 2
  refine congrFun (eq_of_smoothToSphereH_eq
    ((sphereLapH 0).continuous.inner (sphereIncl 2 0 _).continuous)
    ((continuous_finsetSum _ fun j _ =>
      (continuous_norm.comp ((killLH j 0).comp (sphereIncl 2 1 _)).continuous).pow 2).neg)
    fun f => ?_) u
  dsimp [Φ₁, Φ₂]
  simp only [sphereLapH_smooth, sphereIncl_smooth, killLH_smooth, inner_smoothToSphereH,
    norm_sq_smoothToSphereH, sphereSobolevInner, sphereLap_apply]
  trans ∑ j : Fin 3, sphereIntegral (killL j (killL j f) * f)
  · change sphereIntegralLM ((∑ j : Fin 3, killL j (killL j f)) * f) = _
    have hmul : (∑ j : Fin 3, killL j (killL j f)) * f =
        ∑ j : Fin 3, (killL j (killL j f) * f) := Finset.sum_mul _ _ _
    rw [hmul, map_sum]; rfl
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => sphereIntegral_killL_mul j (killL j f) f

/-- Restricted Laplacian `Δ_γ : SphereEvenMeanZeroH (s + 2) →L[ℝ] SphereEvenMeanZeroH s`. -/
def sphereLapMeanZeroCLM (s : ℕ) :
    SphereEvenMeanZeroH (s + 2) →L[ℝ] SphereEvenMeanZeroH s :=
  (((sphereLapEvenH s).comp (SphereEvenMeanZeroSubmodule (s + 2)).subtypeL)).codRestrict
    (SphereEvenMeanZeroSubmodule s) fun u => by
      rw [mem_sphereEvenMeanZeroSubmodule_iff]
      exact l2PairOneCLM_sphereLapH s u.1.1

lemma ker_sphereLapMeanZeroCLM (s : ℕ) (u : SphereEvenMeanZeroH (s + 2))
    (hu : sphereLapMeanZeroCLM s u = 0) : u = 0 := by
  have hlap_s : sphereLapH s u.1.1 = 0 := by
    have h1 := congrArg (fun x : SphereEvenMeanZeroH s => x.1.1) hu
    simpa [sphereLapMeanZeroCLM] using h1
  let v2 : SphereH 2 := sphereIncl (s + 2) 2 (by omega) u.1.1
  have hlap_2 : sphereLapH 0 v2 = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (sphereLapH_comp_incl s 0 (Nat.zero_le s))) u.1.1
    dsimp [v2] at hc ⊢
    rw [hc, hlap_s, map_zero]
  let v4 : SphereH 4 := (oneSubSphereLapEquiv 2).symm v2
  have hv4_incl : sphereIncl 4 2 (by omega) v4 = v2 := by
    apply (oneSubSphereLapEquiv 0).injective
    simp only [oneSubSphereLapEquiv_apply]
    have hc := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega))) v4
    dsimp at hc
    rw [hc, ← oneSubSphereLapEquiv_apply 2 v4, (oneSubSphereLapEquiv 2).apply_symm_apply]
    simp [oneSubSphereLapCLM, hlap_2]
  let v3 : SphereH 3 := sphereIncl 4 3 (by omega) v4
  have hv3_to_2 : sphereIncl 3 2 (by omega) v3 = v2 := by
    dsimp [v3]
    rw [← ContinuousLinearMap.comp_apply, sphereIncl_comp, hv4_incl]
  have hv3_to_1 : sphereIncl 3 1 (by omega) v3 = sphereIncl 2 1 (by omega) v2 := by
    rw [← hv3_to_2, ← ContinuousLinearMap.comp_apply (sphereIncl 2 1 _) (sphereIncl 3 2 _),
        sphereIncl_comp]
  have hkill_zero : ∀ j : Fin 3, killLH j 2 v3 = 0 := by
    have hen := inner_sphereLapH_zero_self v2
    rw [hlap_2, inner_zero_left] at hen
    have hsum0 : ∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2 = 0 := by
      linarith
    intro j
    have hj_sq : ‖killLH j 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2 = 0 :=
      le_antisymm
        (by
          rw [← hsum0]
          exact Finset.single_le_sum
            (f := fun i : Fin 3 => ‖killLH i 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j))
        (sq_nonneg _)
    have hj0 : killLH j 0 (sphereIncl 2 1 (by omega) v2) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
    apply sphereIncl_injective 2 0 (by omega)
    rw [map_zero]
    have hcomm := congrFun (congrArg DFunLike.coe (killLH_comp_sphereIncl j 2 0 (by omega))) v3
    dsimp at hcomm
    rw [← hcomm, hv3_to_1, hj0]
  let F : Bool → Pt2 → ℝ := evalChartH 3 (by omega) v3
  have hF_cd : ∀ b : Bool, ContDiffOn ℝ (1 : WithTop ℕ∞) (F b) openBox2 :=
    fun b => contDiffOn_evalChartH_openBox2 (k := 1) (s := 3) (by omega) v3 b
  have hF_diff : ∀ (b : Bool), ∀ p ∈ openBox2, DifferentiableAt ℝ (F b) p := fun b p hp =>
    ((hF_cd b).contDiffAt (isOpen_openBox2.mem_nhds hp)).differentiableAt one_ne_zero
  have hF_const : ∀ (b : Bool), ∀ p ∈ openBox2, F b p = F b (0, 0) := by
    intro b
    refine eq_at_origin_on_openBox2_of_pderiv_zero (hF_diff b) (fun p hp => ?_) (fun p hp => ?_)
    · have hk : ∀ j : Fin 3, killChart b j (F b) p = 0 := fun j => by
        rw [← evalChartH_killLH_eq_killChart (by omega : 2 ≤ 2) j v3 b hp, hkill_zero j]
        have h0 : (0 : SphereH 2) = smoothToSphereH 2 0 := (smoothToSphereH_zero 2).symm
        rw [h0, evalChartH_smooth]; rfl
      have hsum := (sum_killVec_mul_killChart (F b) b p).1
      simp only [hk, mul_zero, Finset.sum_const_zero] at hsum
      have hpos : 0 < (1 + normSq2 p) ^ 2 / 4 := by
        have h1 := one_add_normSq2_pos p; positivity
      nlinarith
    · have hk : ∀ j : Fin 3, killChart b j (F b) p = 0 := fun j => by
        rw [← evalChartH_killLH_eq_killChart (by omega : 2 ≤ 2) j v3 b hp, hkill_zero j]
        have h0 : (0 : SphereH 2) = smoothToSphereH 2 0 := (smoothToSphereH_zero 2).symm
        rw [h0, evalChartH_smooth]; rfl
      have hsum := (sum_killVec_mul_killChart (F b) b p).2
      simp only [hk, mul_zero, Finset.sum_const_zero] at hsum
      have hpos : 0 < (1 + normSq2 p) ^ 2 / 4 := by
        have h1 := one_add_normSq2_pos p; positivity
      nlinarith
  let c : ℝ := F true (0, 0)
  have hfalse_c : F false (0, 0) = c := by
    have hp10_box : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have htr10 : stereoTransition2 (1, 0) = (1, 0) := by
      ext <;> simp [stereoTransition2, normSq2]
    have hnorm10 : normSq2 (1, 0) = 1 := by simp [normSq2]
    have htr := evalChartH_transition 3 (by omega) v3 (p := (1, 0))
      (by rw [hnorm10]; norm_num) (by rw [hnorm10]; norm_num)
    rw [htr10] at htr
    calc F false (0, 0) = F false (1, 0) := (hF_const false (1, 0) hp10_box).symm
      _ = F true (1, 0) := htr
      _ = c := hF_const true (1, 0) hp10_box
  have hv3_eq : v3 = c • smoothToSphereH 3 1 := by
    apply sub_eq_zero.mp
    refine eq_zero_of_evalChartH_eq_zero (by omega : 2 ≤ 3) fun b p hp2 => ?_
    have hp_open : p ∈ openBox2 := stereoDisk2_four_subset_openBox2 (by change normSq2 p < 4; linarith)
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := openBox2_subset_box2 hp_open
    rw [evalChartH_eq_box 3 (by omega) _ b hp_box, map_sub, map_smul,
        ← evalChartH_eq_box 3 (by omega) v3 b hp_box,
        ← evalChartH_eq_box 3 (by omega) (smoothToSphereH 3 1) b hp_box,
        evalChartH_smooth]
    change F b p - c * 1 = 0
    rw [mul_one, hF_const b p hp_open]
    cases b
    · rw [hfalse_c, sub_self]
    · exact sub_self c
  have hv2_eq : v2 = c • smoothToSphereH 2 1 := by
    rw [← hv3_to_2, hv3_eq, map_smul, sphereIncl_smooth]
  have hc0 : c = 0 := by
    have hpair : l2PairOneCLM 2 v2 = 0 := by
      dsimp [v2]
      have hi := congrFun (congrArg DFunLike.coe
        (l2PairOneCLM_comp_incl (s + 2) 2 (by omega))) u.1.1
      dsimp at hi
      rw [hi]; exact u.2
    rw [hv2_eq, map_smul, l2PairOneCLM_smooth, smul_eq_mul] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (ne_of_gt sphereIntegral_one_pos)
  rw [hc0, zero_smul] at hv2_eq
  exact Subtype.ext (Subtype.ext (sphereIncl_injective (s + 2) 2 (by omega)
    (by simpa [v2] using hv2_eq)))

/-- **Round-Sphere Laplacian Isomorphism on `SphereEvenMeanZeroH`**:
`Δ_γ : SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s` is a topological linear isomorphism
for every `s ∈ ℕ`. -/
def sphereLapMeanZeroEquiv (s : ℕ) :
    SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s :=
  let negLap : SphereEvenMeanZeroH (s + 2) →L[ℝ] SphereEvenMeanZeroH s :=
    -sphereLapMeanZeroCLM s
  have hdecomp : negLap = (oneSubSphereLapMeanZeroEquiv s).toContinuousLinearMap +
      (-sphereEvenMeanZeroIncl (s + 2) s (by omega)) := by
    ext u
    change -(sphereLapH s u.1.1) = oneSubSphereLapCLM s u.1.1 + -(sphereIncl (s + 2) s _ u.1.1)
    simp [oneSubSphereLapCLM]
    abel
  have hneg_equiv : SphereEvenMeanZeroH (s + 2) ≃L[ℝ] SphereEvenMeanZeroH s :=
    continuousLinearEquivOfCompactPerturbation (oneSubSphereLapMeanZeroEquiv s) hdecomp
      (isCompactOperator_sphereEvenMeanZeroIncl (by omega : s < s + 2)).neg
      (fun u hu => ker_sphereLapMeanZeroCLM s u (neg_eq_zero.mp hu))
  smulContinuousLinearEquiv (-1 : ℝ) (by norm_num) hneg_equiv

@[simp] lemma sphereLapMeanZeroEquiv_apply (s : ℕ) (u : SphereEvenMeanZeroH (s + 2)) :
    sphereLapMeanZeroEquiv s u = sphereLapMeanZeroCLM s u := by
  ext
  change (-1 : ℝ) • (-(sphereLapH s u.1.1)) = sphereLapH s u.1.1
  simp

/-! #### Spin-2 Tracefree Hessian, `biharmonicSpin2L2Equiv`, and `preNeckTorsionEquiv` -/

/-- Three-dimensional Levi-Civita symbol `ε_{a b c} ∈ {-1, 0, 1}` on `Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  (((a.val : ℝ) - (b.val : ℝ)) * ((b.val : ℝ) - (c.val : ℝ)) * ((c.val : ℝ) - (a.val : ℝ))) / 2

/-- Ambient `SO(3)` tangential gradient `D_a f = ∑_{b, c} ε_{a b c} ω_b L_c f` on `SmoothSphereFn`. -/
def tangentialGradL (a : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  ∑ b : Fin 3, ∑ c : Fin 3,
    leviCivita3 a b c • ((LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega b)).comp (killL c))

/-- Ambient `SO(3)` tangential gradient `D_a : SphereH (s + 1) →L[ℝ] SphereH s`. -/
def tangentialGradLH (a : Fin 3) (s : ℕ) : SphereH (s + 1) →L[ℝ] SphereH s :=
  ∑ b : Fin 3, ∑ c : Fin 3,
    leviCivita3 a b c • ((mulSmoothCLM (SmoothSphereFn.sphereOmega b) s).comp (killLH c s))

@[simp] lemma tangentialGradLH_smooth (a : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    tangentialGradLH a s (smoothToSphereH (s + 1) f) =
      smoothToSphereH s (tangentialGradL a f) := by
  unfold tangentialGradLH tangentialGradL
  change _ = smoothToSphereHLM s _
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [smoothToSphereH_smul]

/-- Global `SO(3)` tracefree Hessian component `S_{a b}(f) = W_f(L_a, L_b)` on `SmoothSphereFn`. -/
def tracefreeHessL (a b : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  (1 / 2 : ℝ) • ((killL a).comp (killL b) + (killL b).comp (killL a)) -
    (1 / 2 : ℝ) •
      ((LinearMap.mulLeft ℝ
        ((if a = b then (1 : SmoothSphereFn) else 0) -
          SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b)).comp sphereLap) +
    (1 / 2 : ℝ) •
      ((LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega a)).comp (tangentialGradL b) +
       (LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega b)).comp (tangentialGradL a))

/-- Global `SO(3)` tracefree Hessian component `S_{a b} : SphereH (s + 2) →L[ℝ] SphereH s`. -/
def tracefreeHessLH (a b : Fin 3) (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) • ((killLH a s).comp (killLH b (s + 1)) + (killLH b s).comp (killLH a (s + 1))) -
    (1 / 2 : ℝ) •
      ((mulSmoothCLM
        ((if a = b then (1 : SmoothSphereFn) else 0) -
          SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b) s).comp (sphereLapH s)) +
    (1 / 2 : ℝ) •
      ((mulSmoothCLM (SmoothSphereFn.sphereOmega a) s).comp
        ((tangentialGradLH b s).comp (sphereIncl (s + 2) (s + 1) (by omega))) +
       (mulSmoothCLM (SmoothSphereFn.sphereOmega b) s).comp
        ((tangentialGradLH a s).comp (sphereIncl (s + 2) (s + 1) (by omega))))

@[simp] lemma tracefreeHessLH_smooth (a b : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    tracefreeHessLH a b s (smoothToSphereH (s + 2) f) =
      smoothToSphereH s (tracefreeHessL a b f) := by
  simp only [tracefreeHessLH, tracefreeHessL, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, sphereIncl_smooth, sphereLapH_smooth,
    tangentialGradLH_smooth, killLH_smooth, mulSmoothCLM_smooth, smoothToSphereH_add,
    smoothToSphereH_sub, smoothToSphereH_smul]

/-- Denominator-free planar tracefree Hessian components `(1 + r²) H_1(g)` and `(1 + r²) H_2(g)`. -/
def planarHess1 (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  (1 + normSq2 p) * ((1 / 2 : ℝ) * (pderivX (pderivX g) p - pderivY (pderivY g) p)) +
    2 * p.1 * pderivX g p - 2 * p.2 * pderivY g p

def planarHess2 (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  (1 + normSq2 p) * pderivX (pderivY g) p + 2 * p.1 * pderivY g p + 2 * p.2 * pderivX g p

/-- Pointwise chart expression for `tracefreeHessL a b` applied to any `g : Pt2 → ℝ`. -/
def tracefreeHessChart (c : Bool) (a b : Fin 3) (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  let D_fn : Fin 3 → ℝ := fun i =>
    ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * (SmoothSphereFn.sphereOmega j).chart c p * killChart c k g p
  (1 / 2 : ℝ) * (killChart c a (killChart c b g) p + killChart c b (killChart c a g) p) -
    (1 / 2 : ℝ) *
      ((if a = b then (1 : ℝ) else 0) -
        (SmoothSphereFn.sphereOmega a).chart c p * (SmoothSphereFn.sphereOmega b).chart c p) *
      (∑ j : Fin 3, killChart c j (killChart c j g) p) +
    (1 / 2 : ℝ) *
      ((SmoothSphereFn.sphereOmega a).chart c p * D_fn b +
       (SmoothSphereFn.sphereOmega b).chart c p * D_fn a)

lemma tracefreeHessL_chart_eq (a b : Fin 3) (f : SmoothSphereFn) (c : Bool) (p : Pt2) :
    (tracefreeHessL a b f).chart c p = tracefreeHessChart c a b (f.chart c) p := by
  have hchart_L : ∀ j : Fin 3, (killL j f).chart c = killChart c j (f.chart c) := fun _ => rfl
  dsimp only [tracefreeHessL, tracefreeHessChart, tangentialGradL]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
    SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.sum_chart,
    sphereLap_apply, killL_chart, hchart_L]
  split_ifs <;> simp [Fin.sum_univ_three] <;> ring

lemma pderivX_congr_nhds {f₁ f₂ : Pt2 → ℝ} {p : Pt2} (h : f₁ =ᶠ[𝓝 p] f₂) :
    pderivX f₁ p = pderivX f₂ p := by
  simp only [pderivX, h.fderiv_eq]

lemma pderivY_congr_nhds {f₁ f₂ : Pt2 → ℝ} {p : Pt2} (h : f₁ =ᶠ[𝓝 p] f₂) :
    pderivY f₁ p = pderivY f₂ p := by
  simp only [pderivY, h.fderiv_eq]

lemma pderivY_pderivX_eq_of_contDiffOn {g : Pt2 → ℝ}
    (hg : ContDiffOn ℝ (2 : WithTop ℕ∞) g openBox2) {p : Pt2} (hp : p ∈ openBox2) :
    pderivY (pderivX g) p = pderivX (pderivY g) p := by
  have hopen := isOpen_openBox2
  have hg2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g p := hg.contDiffAt (hopen.mem_nhds hp)
  have hf1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p := by
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ g) p :=
      hg2.fderiv_right (m := (1 : ℕ)) (by norm_num)
    exact (hcd1.differentiableAt one_ne_zero).hasFDerivAt
  have hX : pderivX (pderivY g) p = (fderiv ℝ (fderiv ℝ g) p (1, 0)) (0, 1) := by
    have hpy : pderivY g = fun q => fderiv ℝ g q (0, 1) := rfl
    rw [hpy]; unfold pderivX
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  have hY : pderivY (pderivX g) p = (fderiv ℝ (fderiv ℝ g) p (0, 1)) (1, 0) := by
    have hpx : pderivX g = fun q => fderiv ℝ g q (1, 0) := rfl
    rw [hpx]; unfold pderivY
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  rw [hX, hY]
  exact (hg2.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))).symm

lemma pderiv_killVec_single (c : Bool) (j : Fin 3) (p : Pt2) :
    pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) ∧
    pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) ∧
    pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) ∧
    pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) := by
  have hd_xy : pderivX (fun q : Pt2 => q.1 * q.2) p = p.2 ∧
      pderivY (fun q : Pt2 => q.1 * q.2) p = p.1 :=
    ⟨by rw [pderivX_mul differentiableAt_fst differentiableAt_snd]; simp,
     by rw [pderivY_mul differentiableAt_fst differentiableAt_snd]; simp⟩
  have hd_mxy : pderivX (fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2)) p = -p.2 ∧
      pderivY (fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2)) p = -p.1 :=
    ⟨by rw [pderivX_mul (differentiableAt_const _) (differentiableAt_fst.fun_mul differentiableAt_snd), hd_xy.1]; simp,
     by rw [pderivY_mul (differentiableAt_const _) (differentiableAt_fst.fun_mul differentiableAt_snd), hd_xy.2]; simp⟩
  have hd_quad : ∀ s0 s1 : ℝ,
      pderivX (fun q : Pt2 => s0 * (q.1 * q.1 - q.2 * q.2 + s1)) p = 2 * s0 * p.1 ∧
      pderivY (fun q : Pt2 => s0 * (q.1 * q.1 - q.2 * q.2 + s1)) p = -2 * s0 * p.2 := by
    intro s0 s1
    have hx2 : DifferentiableAt ℝ (fun q : Pt2 => q.1 * q.1) p :=
      differentiableAt_fst.fun_mul differentiableAt_fst
    have hy2 : DifferentiableAt ℝ (fun q : Pt2 => q.2 * q.2) p :=
      differentiableAt_snd.fun_mul differentiableAt_snd
    constructor
    · rw [pderivX_mul (differentiableAt_const s0) ((hx2.fun_sub hy2).fun_add (differentiableAt_const s1)),
          pderivX_add (hx2.fun_sub hy2) (differentiableAt_const s1),
          pderivX_sub hx2 hy2,
          pderivX_mul differentiableAt_fst differentiableAt_fst,
          pderivX_mul differentiableAt_snd differentiableAt_snd]
      simp; ring
    · rw [pderivY_mul (differentiableAt_const s0) ((hx2.fun_sub hy2).fun_add (differentiableAt_const s1)),
          pderivY_add (hx2.fun_sub hy2) (differentiableAt_const s1),
          pderivY_sub hx2 hy2,
          pderivY_mul differentiableAt_fst differentiableAt_fst,
          pderivY_mul differentiableAt_snd differentiableAt_snd]
      simp; ring
  fin_cases j <;> cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX false 0 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecX, poleSign]; ring, hd_xy.1]; dsimp [poleSign]; ring
    · rw [show killVecX false 0 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecX, poleSign]; ring, hd_xy.2]; dsimp [poleSign]; ring
    · rw [show killVecY false 0 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (-1/2) (-1)).1]; dsimp [poleSign]; ring
    · rw [show killVecY false 0 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (-1/2) (-1)).2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX true 0 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecX, poleSign]; ring, hd_mxy.1]; dsimp [poleSign]; ring
    · rw [show killVecX true 0 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecX, poleSign]; ring, hd_mxy.2]; dsimp [poleSign]; ring
    · rw [show killVecY true 0 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (1/2) (-1)).1]; dsimp [poleSign]; ring
    · rw [show killVecY true 0 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + (-1)) by ext q; dsimp [killVecY, poleSign]; ring, (hd_quad (1/2) (-1)).2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX false 1 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (-1/2) 1).1]; dsimp [poleSign]; ring
    · rw [show killVecX false 1 = fun q : Pt2 => (-1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (-1/2) 1).2]; dsimp [poleSign]; ring
    · rw [show killVecY false 1 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecY, poleSign]; ring, hd_mxy.1]; dsimp [poleSign]; ring
    · rw [show killVecY false 1 = fun q : Pt2 => (-1 : ℝ) * (q.1 * q.2) by ext q; dsimp [killVecY, poleSign]; ring, hd_mxy.2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX true 1 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (1/2) 1).1]; dsimp [poleSign]; ring
    · rw [show killVecX true 1 = fun q : Pt2 => (1 / 2 : ℝ) * (q.1 * q.1 - q.2 * q.2 + 1) by ext q; dsimp [killVecX, poleSign]; ring, (hd_quad (1/2) 1).2]; dsimp [poleSign]; ring
    · rw [show killVecY true 1 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecY, poleSign]; ring, hd_xy.1]; dsimp [poleSign]; ring
    · rw [show killVecY true 1 = fun q : Pt2 => q.1 * q.2 by ext q; dsimp [killVecY, poleSign]; ring, hd_xy.2]; dsimp [poleSign]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX false 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivX_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · rw [show killVecX false 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivY_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · change pderivX (fun q : Pt2 => q.1) p = 1; simp
    · change pderivY (fun q : Pt2 => q.1) p = 0; simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show killVecX true 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivX_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · rw [show killVecX true 2 = fun q : Pt2 => 0 - q.2 from funext fun q => by dsimp [killVecX]; ring, pderivY_sub (differentiableAt_const 0) differentiableAt_snd]; simp
    · change pderivX (fun q : Pt2 => q.1) p = 1; simp
    · change pderivY (fun q : Pt2 => q.1) p = 0; simp

lemma killChart_second_expand {g : Pt2 → ℝ} (c : Bool) (i j : Fin 3) {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    killChart c i (killChart c j g) p =
      killVecX c i p *
        (pderivX (killVecX c j) p * pderivX g p + killVecX c j p * pderivX (pderivX g) p +
         pderivX (killVecY c j) p * pderivY g p + killVecY c j p * pderivX (pderivY g) p) +
      killVecY c i p *
        (pderivY (killVecX c j) p * pderivX g p + killVecX c j p * pderivX (pderivY g) p +
         pderivY (killVecY c j) p * pderivY g p + killVecY c j p * pderivY (pderivY g) p) := by
  have hLX : DifferentiableAt ℝ (killVecX c j) p :=
    (contDiff_killVecX c j).differentiable (by simp [smoothOrder]) p
  have hLY : DifferentiableAt ℝ (killVecY c j) p :=
    (contDiff_killVecY c j).differentiable (by simp [smoothOrder]) p
  unfold killChart
  rw [pderivX_add (hLX.fun_mul hdx) (hLY.fun_mul hdy),
      pderivX_mul hLX hdx, pderivX_mul hLY hdy,
      pderivY_add (hLX.fun_mul hdx) (hLY.fun_mul hdy),
      pderivY_mul hLX hdx, pderivY_mul hLY hdy, hsym]
  ring
private lemma tracefreeHessChart_eq_planar_0 (c : Bool) (b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c 0 b g p =
      (1 + normSq2 p) *
        (killVecX c 0 p * killVecX c b p * planarHess1 g p +
         (killVecX c 0 p * killVecY c b p + killVecY c 0 p * killVecX c b p) * planarHess2 g p -
         killVecY c 0 p * killVecY c b p * planarHess1 g p) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  have hω0 : (SmoothSphereFn.sphereOmega 0).chart c p = (2 * p.1) / (1 + normSq2 p) := rfl
  have hω1 : (SmoothSphereFn.sphereOmega 1).chart c p = (2 * p.2) / (1 + normSq2 p) := rfl
  have hω2 : (SmoothSphereFn.sphereOmega 2).chart c p =
      (poleSign c * (1 - normSq2 p)) / (1 + normSq2 p) := rfl
  unfold tracefreeHessChart planarHess1 planarHess2
  dsimp only
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart]
  generalize pderivX (pderivX g) p = gXX, pderivX (pderivY g) p = gXY,
    pderivY (pderivY g) p = gYY, pderivX g p = gX, pderivY g p = gY
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hω0, hω1, hω2, leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
     cases c <;>
       (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
        apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring))

private lemma tracefreeHessChart_eq_planar_1 (c : Bool) (b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c 1 b g p =
      (1 + normSq2 p) *
        (killVecX c 1 p * killVecX c b p * planarHess1 g p +
         (killVecX c 1 p * killVecY c b p + killVecY c 1 p * killVecX c b p) * planarHess2 g p -
         killVecY c 1 p * killVecY c b p * planarHess1 g p) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  have hω0 : (SmoothSphereFn.sphereOmega 0).chart c p = (2 * p.1) / (1 + normSq2 p) := rfl
  have hω1 : (SmoothSphereFn.sphereOmega 1).chart c p = (2 * p.2) / (1 + normSq2 p) := rfl
  have hω2 : (SmoothSphereFn.sphereOmega 2).chart c p =
      (poleSign c * (1 - normSq2 p)) / (1 + normSq2 p) := rfl
  unfold tracefreeHessChart planarHess1 planarHess2
  dsimp only
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart]
  generalize pderivX (pderivX g) p = gXX, pderivX (pderivY g) p = gXY,
    pderivY (pderivY g) p = gYY, pderivX g p = gX, pderivY g p = gY
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hω0, hω1, hω2, leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
     cases c <;>
       (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
        apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring))

private lemma tracefreeHessChart_eq_planar_2 (c : Bool) (b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c 2 b g p =
      (1 + normSq2 p) *
        (killVecX c 2 p * killVecX c b p * planarHess1 g p +
         (killVecX c 2 p * killVecY c b p + killVecY c 2 p * killVecX c b p) * planarHess2 g p -
         killVecY c 2 p * killVecY c b p * planarHess1 g p) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  have hω0 : (SmoothSphereFn.sphereOmega 0).chart c p = (2 * p.1) / (1 + normSq2 p) := rfl
  have hω1 : (SmoothSphereFn.sphereOmega 1).chart c p = (2 * p.2) / (1 + normSq2 p) := rfl
  have hω2 : (SmoothSphereFn.sphereOmega 2).chart c p =
      (poleSign c * (1 - normSq2 p)) / (1 + normSq2 p) := rfl
  unfold tracefreeHessChart planarHess1 planarHess2
  dsimp only
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart]
  generalize pderivX (pderivX g) p = gXX, pderivX (pderivY g) p = gXY,
    pderivY (pderivY g) p = gYY, pderivX g p = gX, pderivY g p = gY
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hω0, hω1, hω2, leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
     cases c <;>
       (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
        apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring))

lemma tracefreeHessChart_eq_planar (c : Bool) (a b : Fin 3) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    (1 + normSq2 p) ^ 2 * tracefreeHessChart c a b g p =
      (1 + normSq2 p) *
        (killVecX c a p * killVecX c b p * planarHess1 g p +
         (killVecX c a p * killVecY c b p + killVecY c a p * killVecX c b p) * planarHess2 g p -
         killVecY c a p * killVecY c b p * planarHess1 g p) := by
  fin_cases a
  · exact tracefreeHessChart_eq_planar_0 c b hdx hdy hsym
  · exact tracefreeHessChart_eq_planar_1 c b hdx hdy hsym
  · exact tracefreeHessChart_eq_planar_2 c b hdx hdy hsym
private lemma sum_tracefreeHessChart_sq_eq_1 (c : Bool) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    8 * (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessChart c a b g p) ^ 2) =
      (1 + normSq2 p) ^ 2 * (planarHess1 g p ^ 2 + planarHess2 g p ^ 2) := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hd2 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hS : ∀ a b : Fin 3, tracefreeHessChart c a b g p =
      (killVecX c a p * killVecX c b p * planarHess1 g p +
       (killVecX c a p * killVecY c b p + killVecY c a p * killVecX c b p) * planarHess2 g p -
       killVecY c a p * killVecY c b p * planarHess1 g p) / (1 + normSq2 p) := by
    intro a b
    have h := tracefreeHessChart_eq_planar c a b hdx hdy hsym
    rw [eq_div_iff hd]
    apply mul_left_cancel₀ hd
    linarith
  simp_rw [hS]
  simp only [Fin.sum_univ_three]
  generalize planarHess1 g p = A
  generalize planarHess2 g p = B
  cases c <;>
    (simp only [killVecX, killVecY, poleSign, Bool.false_eq_true, ↓reduceIte]
     apply eq_of_sub_eq_zero
     field_simp [hd, hd2]
     unfold normSq2
     ring)

private lemma sum_tracefreeHessChart_sq_eq_2 (c : Bool) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    8 * ((∑ i : Fin 3, ∑ j : Fin 3, (killChart c i (killChart c j g) p) ^ 2) -
      (1 / 2 : ℝ) * (∑ i : Fin 3, killChart c i (killChart c i g) p) ^ 2 -
      (∑ j : Fin 3, (killChart c j g p) ^ 2)) =
    (1 + normSq2 p) ^ 2 * (planarHess1 g p ^ 2 + planarHess2 g p ^ 2) := by
  have hk2 : ∀ i j : Fin 3, killChart c i (killChart c j g) p = _ :=
    fun i j => killChart_second_expand c i j hdx hdy hsym
  have hpv1 : ∀ j, pderivX (killVecX c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).1
  have hpv2 : ∀ j, pderivY (killVecX c j) p =
      (if j = 0 then -poleSign c * p.1 else if j = 1 then -poleSign c * p.2 else -1) :=
    fun j => (pderiv_killVec_single c j p).2.1
  have hpv3 : ∀ j, pderivX (killVecY c j) p =
      (if j = 0 then poleSign c * p.1 else if j = 1 then poleSign c * p.2 else 1) :=
    fun j => (pderiv_killVec_single c j p).2.2.1
  have hpv4 : ∀ j, pderivY (killVecY c j) p =
      (if j = 0 then -poleSign c * p.2 else if j = 1 then poleSign c * p.1 else 0) :=
    fun j => (pderiv_killVec_single c j p).2.2.2
  unfold planarHess1 planarHess2
  simp_rw [hk2]
  simp only [hpv1, hpv2, hpv3, hpv4, Fin.sum_univ_three, killChart,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  generalize pderivX (pderivX g) p = gXX
  generalize pderivX (pderivY g) p = gXY
  generalize pderivY (pderivY g) p = gYY
  generalize pderivX g p = gX
  generalize pderivY g p = gY
  cases c <;>
    (simp only [killVecX, killVecY, poleSign, normSq2, Bool.false_eq_true, ↓reduceIte]
     ring)

lemma sum_tracefreeHessChart_sq_eq (c : Bool) {g : Pt2 → ℝ} {p : Pt2}
    (hdx : DifferentiableAt ℝ (pderivX g) p)
    (hdy : DifferentiableAt ℝ (pderivY g) p)
    (hsym : pderivY (pderivX g) p = pderivX (pderivY g) p) :
    8 * (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessChart c a b g p) ^ 2) =
      (1 + normSq2 p) ^ 2 * (planarHess1 g p ^ 2 + planarHess2 g p ^ 2) ∧
    (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessChart c a b g p) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, (killChart c i (killChart c j g) p) ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin 3, killChart c i (killChart c i g) p) ^ 2 -
        (∑ j : Fin 3, (killChart c j g p) ^ 2) := by
  have h1 := sum_tracefreeHessChart_sq_eq_1 c hdx hdy hsym
  have h2 := sum_tracefreeHessChart_sq_eq_2 c hdx hdy hsym
  exact ⟨h1, by linarith⟩

lemma sphereIntegral_sum_tracefreeHessL_sq (f : SmoothSphereFn) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      sphereIntegral ((tracefreeHessL a b f) * (tracefreeHessL a b f))) =
    sphereIntegral (f * ((1 / 2 : ℝ) •
      (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f))) := by
  have hpt :
      (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessL a b f) * (tracefreeHessL a b f)) =
      (∑ i : Fin 3, ∑ j : Fin 3, (killL i (killL j f)) * (killL i (killL j f))) -
        (1 / 2 : ℝ) • ((sphereLap f) * (sphereLap f)) -
        (∑ j : Fin 3, (killL j f) * (killL j f)) := by
    ext c p
    have hchart_L : ∀ j : Fin 3, (killL j f).chart c = killChart c j (f.chart c) := fun _ => rfl
    simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.mul_chart, tracefreeHessL_chart_eq, sphereLap_apply, killL_chart]
    simp_rw [hchart_L]
    have hdx : DifferentiableAt ℝ (pderivX (f.chart c)) p :=
      (contDiff_smooth_pderivX (f.smooth c)).differentiable (by simp [smoothOrder]) p
    have hdy : DifferentiableAt ℝ (pderivY (f.chart c)) p :=
      (contDiff_smooth_pderivY (f.smooth c)).differentiable (by simp [smoothOrder]) p
    have hsym := (pderivX_pderivY_comm (f.smooth c) p).symm
    have h := (sum_tracefreeHessChart_sq_eq c hdx hdy hsym).2
    simpa only [sq] using h
  have hsum_int :
      (∑ a : Fin 3, ∑ b : Fin 3,
        sphereIntegral ((tracefreeHessL a b f) * (tracefreeHessL a b f))) =
      sphereIntegral
        (∑ a : Fin 3, ∑ b : Fin 3, (tracefreeHessL a b f) * (tracefreeHessL a b f)) := by
    change _ = sphereIntegralLM _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]; rfl
  rw [hsum_int, hpt]
  have hint_LL :
      sphereIntegral (∑ i : Fin 3, ∑ j : Fin 3, (killL i (killL j f)) * (killL i (killL j f))) =
      sphereIntegral ((sphereLap f) * (sphereLap f)) := by
    trans ∑ j : Fin 3, ∑ i : Fin 3,
        sphereIntegral ((killL i (killL j f)) * (killL i (killL j f)))
    · change sphereIntegralLM _ = _
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]; rfl
    · trans ∑ j : Fin 3, (-sphereIntegral ((killL j f) * (killL j (sphereLap f))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans -(∑ i : Fin 3, sphereIntegral ((killL j f) * (killL i (killL i (killL j f)))))
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sphereIntegral_killL_mul i (killL j f) (killL i (killL j f)), mul_comm]
        · congr 1
          rw [killL_sphereLap_comm j f, sphereLap_apply, Finset.mul_sum]
          change _ = sphereIntegralLM _
          rw [map_sum]; rfl
      · rw [Finset.sum_neg_distrib]
        trans -(∑ j : Fin 3, (-sphereIntegral (f * (killL j (killL j (sphereLap f))))))
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sphereIntegral_killL_mul j f (killL j (sphereLap f))]
        · rw [Finset.sum_neg_distrib, neg_neg]
          trans sphereIntegral (f * sphereLap (sphereLap f))
          · rw [sphereLap_apply (sphereLap f), Finset.mul_sum]
            change _ = sphereIntegralLM _
            rw [map_sum]; rfl
          · rw [mul_comm f (sphereLap (sphereLap f)), sphereIntegral_sphereLap_symm]
  have hint_L :
      sphereIntegral (∑ j : Fin 3, (killL j f) * (killL j f)) =
      -sphereIntegral (f * (sphereLap f)) := by
    trans ∑ j : Fin 3, sphereIntegral ((killL j f) * (killL j f))
    · change sphereIntegralLM _ = _; rw [map_sum]; rfl
    · trans ∑ j : Fin 3, (-sphereIntegral (f * (killL j (killL j f))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [sphereIntegral_killL_mul j f (killL j f), mul_comm]
      · rw [Finset.sum_neg_distrib]
        congr 1
        rw [sphereLap_apply, Finset.mul_sum]
        change _ = sphereIntegralLM _; rw [map_sum]; rfl
  change sphereIntegralLM _ = sphereIntegralLM _
  rw [map_sub, map_sub, map_smul]
  simp only [sphereIntegralLM_apply, smul_eq_mul, hint_LL, hint_L]
  have hrhs :
      sphereIntegral (f * ((1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f))) =
      (1 / 2 : ℝ) * sphereIntegral ((sphereLap f) * (sphereLap f)) +
        sphereIntegral (f * (sphereLap f)) := by
    have hexp :
        f * ((1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f)) =
        (1 / 2 : ℝ) • (f * sphereLap (sphereLap f)) + f * (sphereLap f) := by
      ext c p; simp; ring
    rw [hexp]
    change sphereIntegralLM _ = _
    rw [map_add, map_smul]
    simp only [sphereIntegralLM_apply, smul_eq_mul]
    rw [mul_comm f (sphereLap (sphereLap f)), sphereIntegral_sphereLap_symm]
  rw [hrhs]
  ring

/-- Global spin-2 biharmonic operator `(1/2) Δ_γ (Δ_γ + 2) = (1/2) ((1 - Δ_γ)² - 4 (1 - Δ_γ) + 3)`
on `SphereH (s + 4) →L[ℝ] SphereH s`. -/
def biharmonicSpin2H (s : ℕ) : SphereH (s + 4) →L[ℝ] SphereH s :=
  (1 / 2 : ℝ) •
    ((oneSubSphereLapCLM s).comp (oneSubSphereLapCLM (s + 2)) -
     (4 : ℝ) • ((oneSubSphereLapCLM s).comp (sphereIncl (s + 4) (s + 2) (by omega))) +
     (3 : ℝ) • sphereIncl (s + 4) s (by omega))

@[simp] lemma biharmonicSpin2H_smooth (s : ℕ) (f : SmoothSphereFn) :
    biharmonicSpin2H s (smoothToSphereH (s + 4) f) =
      smoothToSphereH s ((1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f)) := by
  unfold biharmonicSpin2H
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    oneSubSphereLapCLM_smooth, sphereIncl_smooth, map_sub,
    ← smoothToSphereH_sub, ← smoothToSphereH_add, ← smoothToSphereH_smul]
  congr 1
  ext c p; simp; ring

lemma biharmonicSpin2H_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (biharmonicSpin2H r).comp (sphereIncl (s + 4) (r + 4) (by omega)) =
      (sphereIncl s r hrs).comp (biharmonicSpin2H s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma inner_biharmonicSpin2H_zero (u : SphereH 4) :
    inner ℝ (sphereIncl 4 0 (by omega) u) (biharmonicSpin2H 0 u) =
      ∑ a : Fin 3, ∑ b : Fin 3, ‖tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) u)‖ ^ 2 := by
  let Φ₁ : SphereH 4 → ℝ := fun w =>
    inner ℝ (sphereIncl 4 0 (by omega) w) (biharmonicSpin2H 0 w)
  let Φ₂ : SphereH 4 → ℝ := fun w =>
    ∑ a : Fin 3, ∑ b : Fin 3, ‖tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) w)‖ ^ 2
  refine congrFun (eq_of_smoothToSphereH_eq
    ((sphereIncl 4 0 _).continuous.inner (biharmonicSpin2H 0).continuous)
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_norm.comp ((tracefreeHessLH a b 0).comp (sphereIncl 4 2 _)).continuous).pow 2)
    fun f => ?_) u
  dsimp [Φ₁, Φ₂]
  simp only [sphereIncl_smooth, biharmonicSpin2H_smooth, tracefreeHessLH_smooth,
    inner_smoothToSphereH, norm_sq_smoothToSphereH, sphereSobolevInner]
  exact (sphereIntegral_sum_tracefreeHessL_sq f).symm

lemma tracefreeHessLH_comp_incl (a b : Fin 3) (s r : ℕ) (hrs : r ≤ s) :
    (tracefreeHessLH a b r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (tracefreeHessLH a b s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma evalChartH_tracefreeHessLH_openBox2 (a b : Fin 3) (w : SphereH 6)
    (c : Bool) {p : Pt2} (hp : p ∈ openBox2) :
    evalChartH 4 (by omega) (tracefreeHessLH a b 4 w) c p =
      tracefreeHessChart c a b (evalChartH 6 (by omega) w c) p := by
  have hp_box := openBox2_subset_box2 hp
  have hlin : ∀ (u₁ u₂ : SphereH 4),
      evalChartH 4 (by omega) (u₁ + u₂) c p =
        evalChartH 4 (by omega) u₁ c p + evalChartH 4 (by omega) u₂ c p := by
    intro u₁ u₂; simp [evalChartH_eq_box _ _ _ _ hp_box, map_add]
  have hsub : ∀ (u₁ u₂ : SphereH 4),
      evalChartH 4 (by omega) (u₁ - u₂) c p =
        evalChartH 4 (by omega) u₁ c p - evalChartH 4 (by omega) u₂ c p := by
    intro u₁ u₂; simp [evalChartH_eq_box _ _ _ _ hp_box, map_sub]
  have hsmul : ∀ (r : ℝ) (u : SphereH 4),
      evalChartH 4 (by omega) (r • u) c p = r * evalChartH 4 (by omega) u c p := by
    intro r u; simp [evalChartH_eq_box _ _ _ _ hp_box, map_smul]
  have hsum : ∀ (S : Finset (Fin 3)) (T : Fin 3 → SphereH 4),
      evalChartH 4 (by omega) (∑ i ∈ S, T i) c p =
        ∑ i ∈ S, evalChartH 4 (by omega) (T i) c p := by
    intro S T
    rw [evalChartH_eq_box _ _ _ _ hp_box, map_sum]
    refine Finset.sum_congr rfl fun i _ => (evalChartH_eq_box _ _ _ _ hp_box).symm
  have hk2 : ∀ (i j : Fin 3),
      evalChartH 4 (by omega) (killLH i 4 (killLH j 5 w)) c p =
        killChart c i (killChart c j (evalChartH 6 (by omega) w c)) p := by
    intro i j
    rw [evalChartH_killLH_eq_killChart (by omega : 2 ≤ 4) i (killLH j 5 w) c hp]
    have hev : evalChartH 5 (by omega) (killLH j 5 w) c =ᶠ[𝓝 p]
        killChart c j (evalChartH 6 (by omega) w c) := by
      filter_upwards [isOpen_openBox2.mem_nhds hp] with q hq
      exact evalChartH_killLH_eq_killChart (by omega : 2 ≤ 5) j w c hq
    simp only [killChart, pderivX_congr_nhds hev, pderivY_congr_nhds hev]
  have hk1 : ∀ k : Fin 3,
      evalChartH 4 (by omega) (killLH k 4 (sphereIncl 6 5 (by omega) w)) c p =
        killChart c k (evalChartH 6 (by omega) w c) p := by
    intro k
    rw [evalChartH_killLH_eq_killChart (by omega : 2 ≤ 4) k (sphereIncl 6 5 (by omega) w) c hp]
    have hfn : evalChartH 5 (by omega) (sphereIncl 6 5 (by omega) w) c =
        evalChartH 6 (by omega) w c :=
      funext fun q => evalChartH_sphereIncl (by omega) (by omega) w c q
    rw [hfn]
  have hD : ∀ i : Fin 3,
      evalChartH 4 (by omega) (tangentialGradLH i 4 (sphereIncl 6 5 (by omega) w)) c p =
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 i j k * (SmoothSphereFn.sphereOmega j).chart c p *
            killChart c k (evalChartH 6 (by omega) w c) p := by
    intro i
    unfold tangentialGradLH
    rw [_root_.sum_apply, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.sum_apply, hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hsmul, evalChartH_mulSmoothCLM (by omega) _ _ c p, hk1 k]
    ring
  change evalChartH 4 (by omega)
      ((1 / 2 : ℝ) • (killLH a 4 (killLH b 5 w) + killLH b 4 (killLH a 5 w)) -
        (1 / 2 : ℝ) • mulSmoothCLM
          ((if a = b then (1 : SmoothSphereFn) else 0) -
            SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b) 4 (sphereLapH 4 w) +
        (1 / 2 : ℝ) •
          (mulSmoothCLM (SmoothSphereFn.sphereOmega a) 4
            (tangentialGradLH b 4 (sphereIncl 6 5 (by omega) w)) +
           mulSmoothCLM (SmoothSphereFn.sphereOmega b) 4
            (tangentialGradLH a 4 (sphereIncl 6 5 (by omega) w)))) c p =
    tracefreeHessChart c a b (evalChartH 6 (by omega) w c) p
  unfold tracefreeHessChart
  rw [hlin, hsub, hsmul, hsmul, hsmul, hlin, hlin,
      evalChartH_mulSmoothCLM (by omega),
      evalChartH_mulSmoothCLM (by omega),
      evalChartH_mulSmoothCLM (by omega),
      hk2 a b, hk2 b a, hD b, hD a]
  unfold sphereLapH
  rw [_root_.sum_apply, hsum]
  simp only [ContinuousLinearMap.comp_apply, hk2, SmoothSphereFn.sub_chart,
    SmoothSphereFn.mul_chart]
  split_ifs <;> simp <;> ring

lemma weighted_planar_hess_identities {g : Pt2 → ℝ}
    (hg : ContDiffOn ℝ (2 : WithTop ℕ∞) g openBox2) {p : Pt2} (hp : p ∈ openBox2) :
    let ft : Pt2 → ℝ := fun q => (1 + normSq2 q) * g q
    pderivX (pderivX ft) p - pderivY (pderivY ft) p = 2 * planarHess1 g p ∧
    pderivX (pderivY ft) p = planarHess2 g p := by
  intro ft
  have hopen := isOpen_openBox2
  have hg_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ g q := fun q hq =>
    ((hg.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hg1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ g) openBox2 := fun q hq => by
    have hcd2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g q := hg.contDiffAt (hopen.mem_nhds hq)
    exact (hcd2.fderiv_right (m := (1 : ℕ)) (by norm_num)).contDiffWithinAt
  have hdx_diff : DifferentiableAt ℝ (pderivX g) p := by
    have hpx : pderivX g = fun q => fderiv ℝ g q (1, 0) := rfl
    rw [hpx]
    exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdy_diff : DifferentiableAt ℝ (pderivY g) p := by
    have hpy : pderivY g = fun q => fderiv ℝ g q (0, 1) := rfl
    rw [hpy]
    exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hsym := pderivY_pderivX_eq_of_contDiffOn hg hp
  have hw_diff : ∀ q : Pt2, DifferentiableAt ℝ (fun r : Pt2 => 1 + normSq2 r) q :=
    fun q => (differentiableAt_const (1 : ℝ)).fun_add (differentiable_normSq2 q)
  have hft_X_ev : pderivX ft =ᶠ[𝓝 p]
      fun q => 2 * q.1 * g q + (1 + normSq2 q) * pderivX g q := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    dsimp [ft]
    rw [pderivX_mul (hw_diff q) (hg_diff q hq),
        pderivX_add (differentiableAt_const 1) (differentiable_normSq2 q)]
    simp
  have hft_Y_ev : pderivY ft =ᶠ[𝓝 p]
      fun q => 2 * q.2 * g q + (1 + normSq2 q) * pderivY g q := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    dsimp [ft]
    rw [pderivY_mul (hw_diff q) (hg_diff q hq),
        pderivY_add (differentiableAt_const 1) (differentiable_normSq2 q)]
    simp
  have hXX : pderivX (pderivX ft) p =
      2 * g p + 4 * p.1 * pderivX g p + (1 + normSq2 p) * pderivX (pderivX g) p := by
    rw [pderivX_congr_nhds hft_X_ev]
    have h2x : DifferentiableAt ℝ (fun q : Pt2 => 2 * q.1) p :=
      (differentiableAt_const 2).fun_mul differentiableAt_fst
    rw [pderivX_add (h2x.fun_mul (hg_diff p hp)) ((hw_diff p).fun_mul hdx_diff),
        pderivX_mul h2x (hg_diff p hp),
        pderivX_mul (differentiableAt_const 2) differentiableAt_fst,
        pderivX_mul (hw_diff p) hdx_diff,
        pderivX_add (differentiableAt_const 1) (differentiable_normSq2 p)]
    simp; ring
  have hYY : pderivY (pderivY ft) p =
      2 * g p + 4 * p.2 * pderivY g p + (1 + normSq2 p) * pderivY (pderivY g) p := by
    rw [pderivY_congr_nhds hft_Y_ev]
    have h2y : DifferentiableAt ℝ (fun q : Pt2 => 2 * q.2) p :=
      (differentiableAt_const 2).fun_mul differentiableAt_snd
    rw [pderivY_add (h2y.fun_mul (hg_diff p hp)) ((hw_diff p).fun_mul hdy_diff),
        pderivY_mul h2y (hg_diff p hp),
        pderivY_mul (differentiableAt_const 2) differentiableAt_snd,
        pderivY_mul (hw_diff p) hdy_diff,
        pderivY_add (differentiableAt_const 1) (differentiable_normSq2 p)]
    simp; ring
  have hXY : pderivX (pderivY ft) p =
      2 * p.2 * pderivX g p + 2 * p.1 * pderivY g p + (1 + normSq2 p) * pderivX (pderivY g) p := by
    rw [pderivX_congr_nhds hft_Y_ev]
    have h2y : DifferentiableAt ℝ (fun q : Pt2 => 2 * q.2) p :=
      (differentiableAt_const 2).fun_mul differentiableAt_snd
    rw [pderivX_add (h2y.fun_mul (hg_diff p hp)) ((hw_diff p).fun_mul hdy_diff),
        pderivX_mul h2y (hg_diff p hp),
        pderivX_mul (differentiableAt_const 2) differentiableAt_snd,
        pderivX_mul (hw_diff p) hdy_diff,
        pderivX_add (differentiableAt_const 1) (differentiable_normSq2 p)]
    simp; ring
  have _ := hsym
  rw [hXX, hYY, hXY]
  unfold planarHess1 planarHess2
  constructor <;> ring

lemma quadratic_on_openBox2_of_hess_zero {ft : Pt2 → ℝ}
    (hft : ContDiffOn ℝ (3 : WithTop ℕ∞) ft openBox2)
    (hdiff : ∀ p ∈ openBox2, pderivX (pderivX ft) p - pderivY (pderivY ft) p = 0)
    (hmix : ∀ p ∈ openBox2, pderivX (pderivY ft) p = 0) :
    ∀ p ∈ openBox2,
      ft p = ft (0, 0) + pderivX ft (0, 0) * p.1 + pderivY ft (0, 0) * p.2 +
        ((1 / 2 : ℝ) * pderivX (pderivX ft) (0, 0)) * normSq2 p := by
  have hopen := isOpen_openBox2
  have hft2 : ContDiffOn ℝ (2 : WithTop ℕ∞) ft openBox2 :=
    hft.of_le (by norm_num)
  have hdx_cd : ContDiffOn ℝ (2 : WithTop ℕ∞) (pderivX ft) openBox2 := by
    have hpx : pderivX ft = fun q => fderiv ℝ ft q (1, 0) := rfl
    rw [hpx]
    refine ContDiffOn.clm_apply (fun q hq => ?_) contDiffOn_const
    exact ((hft.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := (2 : ℕ))
      (by norm_num)).contDiffWithinAt
  have hdy_cd : ContDiffOn ℝ (2 : WithTop ℕ∞) (pderivY ft) openBox2 := by
    have hpy : pderivY ft = fun q => fderiv ℝ ft q (0, 1) := rfl
    rw [hpy]
    refine ContDiffOn.clm_apply (fun q hq => ?_) contDiffOn_const
    exact ((hft.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := (2 : ℕ))
      (by norm_num)).contDiffWithinAt
  have hdxx_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (pderivX (pderivX ft)) openBox2 := by
    have hpx : pderivX (pderivX ft) = fun q => fderiv ℝ (pderivX ft) q (1, 0) := rfl
    rw [hpx]
    refine ContDiffOn.clm_apply (fun q hq => ?_) contDiffOn_const
    exact ((hdx_cd.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := (1 : ℕ))
      (by norm_num)).contDiffWithinAt
  have hmix_yx : ∀ q ∈ openBox2, pderivY (pderivX ft) q = 0 := fun q hq => by
    rw [pderivY_pderivX_eq_of_contDiffOn hft2 hq, hmix q hq]
  have hdxx_const : ∀ p ∈ openBox2, pderivX (pderivX ft) p = pderivX (pderivX ft) (0, 0) := by
    refine eq_at_origin_on_openBox2_of_pderiv_zero
      (fun q hq => (hdxx_cd.contDiffAt (hopen.mem_nhds hq)).differentiableAt one_ne_zero)
      (fun q hq => ?_) (fun q hq => ?_)
    · have hev1 : pderivX (pderivX ft) =ᶠ[𝓝 q] pderivY (pderivY ft) := by
        filter_upwards [hopen.mem_nhds hq] with r hr
        linarith [hdiff r hr]
      rw [pderivX_congr_nhds hev1]
      rw [← pderivY_pderivX_eq_of_contDiffOn hdy_cd hq]
      have hev2 : pderivX (pderivY ft) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hq] with r hr; exact hmix r hr
      rw [pderivY_congr_nhds hev2]; simp
    · rw [pderivY_pderivX_eq_of_contDiffOn hdx_cd hq]
      have hev2 : pderivY (pderivX ft) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hq] with r hr; exact hmix_yx r hr
      rw [pderivX_congr_nhds hev2]; simp
  let a0 := ft (0, 0)
  let a1 := pderivX ft (0, 0)
  let a2 := pderivY ft (0, 0)
  let c2 := (1 / 2 : ℝ) * pderivX (pderivX ft) (0, 0)
  let P : Pt2 → ℝ := fun q => a0 + a1 * q.1 + a2 * q.2 + c2 * normSq2 q
  have hP_diff : ∀ q : Pt2, DifferentiableAt ℝ P q := fun q => by
    dsimp [P]
    exact (((differentiableAt_const a0).fun_add
      ((differentiableAt_const a1).fun_mul differentiableAt_fst)).fun_add
      ((differentiableAt_const a2).fun_mul differentiableAt_snd)).fun_add
      ((differentiableAt_const c2).fun_mul (differentiable_normSq2 q))
  have hPX : ∀ q : Pt2, pderivX P q = a1 + 2 * c2 * q.1 := fun q => by
    dsimp [P]
    rw [pderivX_add (((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst)).fun_add
          ((differentiableAt_const a2).fun_mul differentiableAt_snd))
          ((differentiableAt_const c2).fun_mul (differentiable_normSq2 q)),
        pderivX_add ((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst))
          ((differentiableAt_const a2).fun_mul differentiableAt_snd),
        pderivX_add (differentiableAt_const a0)
          ((differentiableAt_const a1).fun_mul differentiableAt_fst),
        pderivX_mul (differentiableAt_const a1) differentiableAt_fst,
        pderivX_mul (differentiableAt_const a2) differentiableAt_snd,
        pderivX_mul (differentiableAt_const c2) (differentiable_normSq2 q)]
    simp; ring
  have hPY : ∀ q : Pt2, pderivY P q = a2 + 2 * c2 * q.2 := fun q => by
    dsimp [P]
    rw [pderivY_add (((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst)).fun_add
          ((differentiableAt_const a2).fun_mul differentiableAt_snd))
          ((differentiableAt_const c2).fun_mul (differentiable_normSq2 q)),
        pderivY_add ((differentiableAt_const a0).fun_add
          ((differentiableAt_const a1).fun_mul differentiableAt_fst))
          ((differentiableAt_const a2).fun_mul differentiableAt_snd),
        pderivY_add (differentiableAt_const a0)
          ((differentiableAt_const a1).fun_mul differentiableAt_fst),
        pderivY_mul (differentiableAt_const a1) differentiableAt_fst,
        pderivY_mul (differentiableAt_const a2) differentiableAt_snd,
        pderivY_mul (differentiableAt_const c2) (differentiable_normSq2 q)]
    simp; ring
  let G : Pt2 → ℝ := fun q => ft q - P q
  have hft_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ ft q := fun q hq =>
    ((hft2.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hdx_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ (pderivX ft) q := fun q hq =>
    ((hdx_cd.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hdy_diff : ∀ q ∈ openBox2, DifferentiableAt ℝ (pderivY ft) q := fun q hq =>
    ((hdy_cd.contDiffAt (hopen.mem_nhds hq)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero
  have hGX : ∀ p ∈ openBox2, pderivX G p = 0 := by
    have hGX_fn : ∀ q ∈ openBox2, pderivX G q = pderivX ft q - (a1 + 2 * c2 * q.1) := fun q hq => by
      dsimp [G]
      rw [pderivX_sub (hft_diff q hq) (hP_diff q), hPX q]
    have hlin_zero : ∀ p ∈ openBox2, pderivX ft p - (a1 + 2 * c2 * p.1) = 0 := by
      have h0_val : pderivX ft (0, 0) - (a1 + 2 * c2 * (0 : ℝ)) = 0 := by
        dsimp [a1]; ring
      intro p hp
      rw [← h0_val]
      refine eq_at_origin_on_openBox2_of_pderiv_zero
        (fun q hq => (hdx_diff q hq).fun_sub
          ((differentiableAt_const a1).fun_add
            ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst)))
        (fun q hq => ?_) (fun q hq => ?_) p hp
      · rw [pderivX_sub (hdx_diff q hq)
              ((differentiableAt_const a1).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst)),
            pderivX_add (differentiableAt_const a1)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst),
            pderivX_mul (differentiableAt_const (2 * c2)) differentiableAt_fst,
            hdxx_const q hq]
        dsimp [c2]; simp only [pderivX_fst, pderivX_const]; ring
      · rw [pderivY_sub (hdx_diff q hq)
              ((differentiableAt_const a1).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst)),
            pderivY_add (differentiableAt_const a1)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_fst),
            pderivY_mul (differentiableAt_const (2 * c2)) differentiableAt_fst,
            hmix_yx q hq]
        simp
    intro p hp; rw [hGX_fn p hp, hlin_zero p hp]
  have hGY : ∀ p ∈ openBox2, pderivY G p = 0 := by
    have hGY_fn : ∀ q ∈ openBox2, pderivY G q = pderivY ft q - (a2 + 2 * c2 * q.2) := fun q hq => by
      dsimp [G]
      rw [pderivY_sub (hft_diff q hq) (hP_diff q), hPY q]
    have hlin_zero : ∀ p ∈ openBox2, pderivY ft p - (a2 + 2 * c2 * p.2) = 0 := by
      have h0_val : pderivY ft (0, 0) - (a2 + 2 * c2 * (0 : ℝ)) = 0 := by
        dsimp [a2]; ring
      intro p hp
      rw [← h0_val]
      refine eq_at_origin_on_openBox2_of_pderiv_zero
        (fun q hq => (hdy_diff q hq).fun_sub
          ((differentiableAt_const a2).fun_add
            ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd)))
        (fun q hq => ?_) (fun q hq => ?_) p hp
      · rw [pderivX_sub (hdy_diff q hq)
              ((differentiableAt_const a2).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd)),
            pderivX_add (differentiableAt_const a2)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd),
            pderivX_mul (differentiableAt_const (2 * c2)) differentiableAt_snd,
            hmix q hq]
        simp
      · rw [pderivY_sub (hdy_diff q hq)
              ((differentiableAt_const a2).fun_add
                ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd)),
            pderivY_add (differentiableAt_const a2)
              ((differentiableAt_const (2 * c2)).fun_mul differentiableAt_snd),
            pderivY_mul (differentiableAt_const (2 * c2)) differentiableAt_snd]
        have hyy : pderivY (pderivY ft) q = pderivX (pderivX ft) (0, 0) := by
          linarith [hdiff q hq, hdxx_const q hq]
        rw [hyy]; dsimp [c2]; simp only [pderivY_snd, pderivY_const]; ring
    intro p hp; rw [hGY_fn p hp, hlin_zero p hp]
  intro p hp
  have hG0 : G (0, 0) = 0 := by dsimp [G, P, a0, normSq2]; ring
  have hGp : G p = G (0, 0) :=
    eq_at_origin_on_openBox2_of_pderiv_zero
      (fun q hq => (hft_diff q hq).fun_sub (hP_diff q)) hGX hGY p hp
  rw [hG0] at hGp
  exact sub_eq_zero.mp hGp

lemma halfTurnCLM_biharmonicSpin2H (s : ℕ) (u : SphereH (s + 4)) :
    halfTurnCLM s (biharmonicSpin2H s u) = biharmonicSpin2H s (halfTurnCLM (s + 4) u) := by
  unfold biharmonicSpin2H
  simp [map_smul, map_add, map_sub, halfTurnCLM_oneSubSphereLapCLM, halfTurnCLM_sphereIncl]

lemma l2PairOneCLM_biharmonicSpin2H (s : ℕ) (u : SphereH (s + 4)) :
    l2PairOneCLM s (biharmonicSpin2H s u) = 0 := by
  unfold biharmonicSpin2H
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    map_smul, map_add, map_sub, smul_eq_mul, l2PairOneCLM_oneSubSphereLap]
  have h1 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl (s + 4) (s + 2) (by omega))) u
  have h2 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl (s + 4) s (by omega))) u
  dsimp at h1 h2
  linarith

lemma l2PairOmega2CLM_biharmonicSpin2H (s : ℕ) (u : SphereH (s + 4)) :
    l2PairOmega2CLM s (biharmonicSpin2H s u) = 0 := by
  unfold biharmonicSpin2H
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    map_smul, map_add, map_sub, smul_eq_mul, l2PairOmega2CLM_oneSubSphereLap]
  have h1 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl (s + 4) (s + 2) (by omega))) u
  have h2 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl (s + 4) s (by omega))) u
  dsimp at h1 h2
  linarith

/-- Restricted spin-2 biharmonic operator
`(1/2) Δ_γ (Δ_γ + 2) : SphereEvenL2H (s + 4) →L[ℝ] SphereEvenL2H s`. -/
def biharmonicSpin2L2CLM (s : ℕ) :
    SphereEvenL2H (s + 4) →L[ℝ] SphereEvenL2H s :=
  (((restrictSphereEvenCLM (biharmonicSpin2H s) (halfTurnCLM_biharmonicSpin2H s)).comp
    (SphereEvenL2Submodule (s + 4)).subtypeL)).codRestrict
    (SphereEvenL2Submodule s) fun u => by
      rw [mem_sphereEvenL2Submodule_iff]
      exact ⟨l2PairOneCLM_biharmonicSpin2H s u.1.1, l2PairOmega2CLM_biharmonicSpin2H s u.1.1⟩

lemma evalChartH_halfTurnCLM {s : ℕ} (hs : 2 ≤ s) (u : SphereH s)
    (b : Bool) {p : Pt2} (hp : p ∈ openBox2) :
    evalChartH s hs (halfTurnCLM s u) b p = evalChartH s hs u b (halfTurn2 p) := by
  have hp_box := openBox2_subset_box2 hp
  have hht_open : halfTurn2 p ∈ openBox2 := by
    rcases p with ⟨x, y⟩
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hp
    exact ⟨⟨by dsimp [halfTurn2]; linarith, by dsimp [halfTurn2]; linarith⟩,
           ⟨by dsimp [halfTurn2]; linarith, by dsimp [halfTurn2]; linarith⟩⟩
  have hht_box := openBox2_subset_box2 hht_open
  rw [evalChartH_eq_box s hs _ b hp_box, evalChartH_eq_box s hs u b hht_box]
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (evalIterPDerivCLM s [] hs b p hp_box).comp (halfTurnCLM s))
    (L₂ := evalIterPDerivCLM s [] hs b (halfTurn2 p) hht_box) fun f => ?_)) u
  simp [iterPDeriv]

lemma ker_biharmonicSpin2L2CLM (s : ℕ) (u : SphereEvenL2H (s + 4))
    (hu : biharmonicSpin2L2CLM s u = 0) : u = 0 := by
  have hbh_s : biharmonicSpin2H s u.1.1 = 0 := by
    have h1 := congrArg (fun x : SphereEvenL2H s => x.1.1) hu
    simpa [biharmonicSpin2L2CLM] using h1
  let w4 : SphereH 4 := sphereIncl (s + 4) 4 (by omega) u.1.1
  have hbh_4 : biharmonicSpin2H 0 w4 = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (biharmonicSpin2H_comp_incl s 0 (Nat.zero_le s))) u.1.1
    dsimp [w4] at hc ⊢
    rw [hc, hbh_s, map_zero]
  have hsq_4 :
      oneSubSphereLapCLM 0 (oneSubSphereLapCLM 2 w4) =
        (4 : ℝ) • oneSubSphereLapCLM 0 (sphereIncl 4 2 (by omega) w4) -
          (3 : ℝ) • sphereIncl 4 0 (by omega) w4 := by
    have h1 : (2 : ℝ) • biharmonicSpin2H 0 w4 = 0 := by rw [hbh_4, smul_zero]
    unfold biharmonicSpin2H at h1
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      smul_smul] at h1
    have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h2, one_smul] at h1
    exact eq_of_sub_eq_zero (by rw [← h1]; abel)
  let rhs2 : SphereH 2 :=
    (4 : ℝ) • oneSubSphereLapCLM 2 w4 - (3 : ℝ) • sphereIncl 4 2 (by omega) w4
  let w6 : SphereH 6 := (oneSubSphereLapEquiv 4).symm ((oneSubSphereLapEquiv 2).symm rhs2)
  have hw6_incl : sphereIncl 6 4 (by omega) w6 = w4 := by
    apply (oneSubSphereLapEquiv 2).injective
    apply (oneSubSphereLapEquiv 0).injective
    simp only [oneSubSphereLapEquiv_apply]
    have hc1 := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 4 2 (by omega))) w6
    have hc2 := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega)))
      (oneSubSphereLapCLM 4 w6)
    dsimp at hc1 hc2
    rw [hc1, hc2, ← oneSubSphereLapEquiv_apply 4 w6, (oneSubSphereLapEquiv 4).apply_symm_apply,
        ← oneSubSphereLapEquiv_apply 2 _, (oneSubSphereLapEquiv 2).apply_symm_apply]
    dsimp [rhs2]
    rw [map_sub, map_smul, map_smul, hsq_4]
    have hc3 := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega))) w4
    dsimp at hc3
    rw [hc3, ← ContinuousLinearMap.comp_apply (sphereIncl 2 0 _) (sphereIncl 4 2 _),
        sphereIncl_comp]
  have hw6_even : halfTurnCLM 6 w6 = w6 := by
    have hu_even : halfTurnCLM (s + 4) u.1.1 = u.1.1 :=
      (mem_sphereEvenSubmodule_iff (s + 4) u.1.1).mp u.1.2
    have hw4_even : halfTurnCLM 4 w4 = w4 := by
      dsimp [w4]; rw [halfTurnCLM_sphereIncl, hu_even]
    apply sphereIncl_injective 6 4 (by omega)
    rw [← halfTurnCLM_sphereIncl, hw6_incl, hw4_even]
  have hS_zero : ∀ a b : Fin 3, tracefreeHessLH a b 4 w6 = 0 := by
    have hen := inner_biharmonicSpin2H_zero w4
    rw [hbh_4, inner_zero_right] at hen
    intro a b
    have hsum0 : ∑ a' : Fin 3, ∑ b' : Fin 3,
        ‖tracefreeHessLH a' b' 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2 = 0 := hen.symm
    have ha_le : ∑ b' : Fin 3, ‖tracefreeHessLH a b' 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2 ≤ 0 := by
      rw [← hsum0]
      exact Finset.single_le_sum
        (f := fun i : Fin 3 => ∑ b' : Fin 3,
          ‖tracefreeHessLH i b' 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)
    have hab_sq : ‖tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum
          (f := fun j : Fin 3 => ‖tracefreeHessLH a j 0 (sphereIncl 4 2 (by omega) w4)‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans ha_le)
        (sq_nonneg _)
    have hab0 : tracefreeHessLH a b 0 (sphereIncl 4 2 (by omega) w4) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hab_sq)
    apply sphereIncl_injective 4 0 (by omega)
    rw [map_zero]
    have hc := congrFun (congrArg DFunLike.coe (tracefreeHessLH_comp_incl a b 4 0 (by omega))) w6
    dsimp at hc
    rw [← hc, ← sphereIncl_comp 6 4 2 (by omega) (by omega), ContinuousLinearMap.comp_apply,
        hw6_incl, hab0]
  let F : Bool → Pt2 → ℝ := evalChartH 6 (by omega) w6
  have hF_cd4 : ∀ c : Bool, ContDiffOn ℝ (4 : WithTop ℕ∞) (F c) openBox2 :=
    fun c => contDiffOn_evalChartH_openBox2 (k := 4) (s := 6) (by omega) w6 c
  have hF_cd2 : ∀ c : Bool, ContDiffOn ℝ (2 : WithTop ℕ∞) (F c) openBox2 :=
    fun c => (hF_cd4 c).of_le (by norm_num)
  have hplanar0 : ∀ (c : Bool), ∀ p ∈ openBox2,
      planarHess1 (F c) p = 0 ∧ planarHess2 (F c) p = 0 := by
    intro c p hp
    have hopen := isOpen_openBox2
    have hg1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ (F c)) openBox2 := fun q hq => by
      have hcd2 := (hF_cd2 c).contDiffAt (hopen.mem_nhds hq)
      exact (hcd2.fderiv_right (m := (1 : ℕ)) (by norm_num)).contDiffWithinAt
    have hdx : DifferentiableAt ℝ (pderivX (F c)) p := by
      have hpx : pderivX (F c) = fun q => fderiv ℝ (F c) q (1, 0) := rfl
      rw [hpx]
      exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hdy : DifferentiableAt ℝ (pderivY (F c)) p := by
      have hpy : pderivY (F c) = fun q => fderiv ℝ (F c) q (0, 1) := rfl
      rw [hpy]
      exact ((hg1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hsym := pderivY_pderivX_eq_of_contDiffOn (hF_cd2 c) hp
    have hSc0 : ∀ a b : Fin 3, tracefreeHessChart c a b (F c) p = 0 := fun a b => by
      rw [← evalChartH_tracefreeHessLH_openBox2 a b w6 c hp, hS_zero a b]
      have h0 : (0 : SphereH 4) = smoothToSphereH 4 0 := (smoothToSphereH_zero 4).symm
      rw [h0, evalChartH_smooth]; rfl
    have hsq := (sum_tracefreeHessChart_sq_eq c hdx hdy hsym).1
    simp only [hSc0, sq, mul_zero, Finset.sum_const_zero] at hsq
    have hp_pos : 0 < (1 + normSq2 p) * (1 + normSq2 p) :=
      mul_pos (one_add_normSq2_pos p) (one_add_normSq2_pos p)
    have hsum_AB : planarHess1 (F c) p * planarHess1 (F c) p +
        planarHess2 (F c) p * planarHess2 (F c) p = 0 := by
      nlinarith
    exact ⟨by nlinarith [mul_self_nonneg (planarHess1 (F c) p),
                         mul_self_nonneg (planarHess2 (F c) p)],
           by nlinarith [mul_self_nonneg (planarHess1 (F c) p),
                         mul_self_nonneg (planarHess2 (F c) p)]⟩
  have hF_even : ∀ (c : Bool), ∀ p ∈ openBox2, F c (halfTurn2 p) = F c p := fun c p hp => by
    dsimp only [F]
    rw [← evalChartH_halfTurnCLM (by omega : 2 ≤ 6) w6 c hp, hw6_even]
  have hF_form : ∀ (c : Bool), ∃ α β : ℝ, ∀ p ∈ openBox2,
      F c p = (α + β * normSq2 p) / (1 + normSq2 p) := by
    intro c
    let ft : Pt2 → ℝ := fun q => (1 + normSq2 q) * F c q
    have hnorm_cd : ContDiffOn ℝ (3 : WithTop ℕ∞) (fun q : Pt2 => 1 + normSq2 q) openBox2 :=
      contDiffOn_const.add ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2))
    have hft_cd3 : ContDiffOn ℝ (3 : WithTop ℕ∞) ft openBox2 :=
      hnorm_cd.mul ((hF_cd4 c).of_le (by norm_num))
    have hquad := quadratic_on_openBox2_of_hess_zero hft_cd3
      (fun q hq => by
        rw [(weighted_planar_hess_identities (hF_cd2 c) hq).1, (hplanar0 c q hq).1, mul_zero])
      (fun q hq => by
        rw [(weighted_planar_hess_identities (hF_cd2 c) hq).2, (hplanar0 c q hq).2])
    have hp10 : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hpm10 : ((-1 : ℝ), (0 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hp01 : ((0 : ℝ), (1 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hpm01 : ((0 : ℝ), (-1 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hev10 : ft (-1, 0) = ft (1, 0) := by
      have h := hF_even c (1, 0) hp10
      have hht : halfTurn2 (1, 0) = (-1, 0) := by ext <;> simp [halfTurn2]
      rw [hht] at h
      dsimp [ft, normSq2]; rw [h]; ring
    have hev01 : ft (0, -1) = ft (0, 1) := by
      have h := hF_even c (0, 1) hp01
      have hht : halfTurn2 (0, 1) = (0, -1) := by ext <;> simp [halfTurn2]
      rw [hht] at h
      dsimp [ft, normSq2]; rw [h]; ring
    have ha1_0 : pderivX ft (0, 0) = 0 := by
      have q1 := hquad (1, 0) hp10
      have q2 := hquad (-1, 0) hpm10
      dsimp [normSq2] at q1 q2
      linarith
    have ha2_0 : pderivY ft (0, 0) = 0 := by
      have q1 := hquad (0, 1) hp01
      have q2 := hquad (0, -1) hpm01
      dsimp [normSq2] at q1 q2
      linarith
    refine ⟨ft (0, 0), (1 / 2 : ℝ) * pderivX (pderivX ft) (0, 0), fun p hp => ?_⟩
    have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    rw [eq_div_iff hd, mul_comm, ← show ft p = (1 + normSq2 p) * F c p from rfl, hquad p hp,
        ha1_0, ha2_0]
    ring
  obtain ⟨α_t, β_t, hFt⟩ := hF_form true
  obtain ⟨α_f, β_f, hFf⟩ := hF_form false
  have hmatch : α_f = β_t ∧ β_f = α_t := by
    have hp10 : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hp11 : ((1 : ℝ), (1 : ℝ)) ∈ openBox2 := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have htr10 := evalChartH_transition 6 (by omega) w6 (p := (1, 0))
      (by simp [normSq2]; norm_num) (by norm_num [normSq2])
    have htr11 := evalChartH_transition 6 (by omega) w6 (p := (1, 1))
      (by simp [normSq2]; norm_num) (by simp [normSq2]; norm_num)
    have hst10 : stereoTransition2 (1, 0) = (1, 0) := by ext <;> simp [stereoTransition2, normSq2]
    have hst11 : stereoTransition2 (1, 1) = (1 / 2, 1 / 2) := by
      ext <;> (simp [stereoTransition2, normSq2]; norm_num)
    have hp_half : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openBox2 :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    rw [hst10] at htr10
    rw [hst11] at htr11
    change F false (1, 0) = F true (1, 0) at htr10
    change F false (1 / 2, 1 / 2) = F true (1, 1) at htr11
    rw [hFf (1, 0) hp10, hFt (1, 0) hp10] at htr10
    rw [hFf (1 / 2, 1 / 2) hp_half, hFt (1, 1) hp11] at htr11
    dsimp [normSq2] at htr10 htr11
    norm_num at htr10 htr11
    exact ⟨by linarith, by linarith⟩
  let c0 : ℝ := (α_t + β_t) / 2
  let c2 : ℝ := (α_t - β_t) / 2
  have hw6_span : w6 = c0 • smoothToSphereH 6 1 +
      c2 • smoothToSphereH 6 (SmoothSphereFn.sphereOmega 2) := by
    apply sub_eq_zero.mp
    refine eq_zero_of_evalChartH_eq_zero (by omega : 2 ≤ 6) fun b p hp2 => ?_
    have hp_open : p ∈ openBox2 :=
      stereoDisk2_four_subset_openBox2 (by change normSq2 p < 4; linarith)
    have hp_box := openBox2_subset_box2 hp_open
    rw [evalChartH_eq_box 6 (by omega) _ b hp_box, map_sub, map_add, map_smul, map_smul,
        ← evalChartH_eq_box 6 (by omega) w6 b hp_box,
        ← evalChartH_eq_box 6 (by omega) (smoothToSphereH 6 1) b hp_box,
        ← evalChartH_eq_box 6 (by omega) (smoothToSphereH 6 _) b hp_box,
        evalChartH_smooth, evalChartH_smooth]
    change F b p - (c0 * 1 + c2 * (SmoothSphereFn.sphereOmega 2).chart b p) = 0
    have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    cases b
    · rw [hFf p hp_open, hmatch.1, hmatch.2]
      dsimp [c0, c2, SmoothSphereFn.sphereOmega, poleSign]
      field_simp [hd]; ring
    · rw [hFt p hp_open]
      dsimp [c0, c2, SmoothSphereFn.sphereOmega, poleSign]
      field_simp [hd]; ring
  have hw4_span : w4 = c0 • smoothToSphereH 4 1 +
      c2 • smoothToSphereH 4 (SmoothSphereFn.sphereOmega 2) := by
    rw [← hw6_incl, hw6_span, map_add, map_smul, map_smul, sphereIncl_smooth, sphereIncl_smooth]
  obtain ⟨hu_p1, hu_p2⟩ := (mem_sphereEvenL2Submodule_iff (s + 4) u.1).mp u.2
  have hc0_zero : c0 = 0 := by
    have hp1 : l2PairOneCLM 4 w4 = 0 := by
      dsimp [w4]
      have hi := congrFun (congrArg DFunLike.coe
        (l2PairOneCLM_comp_incl (s + 4) 4 (by omega))) u.1.1
      dsimp at hi; rw [hi]; exact hu_p1
    rw [hw4_span, map_add, map_smul, map_smul, l2PairOneCLM_smooth, l2PairOneCLM_smooth,
        sphereIntegral_omega2_eq_zero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hp1
    exact (mul_eq_zero.mp hp1).resolve_right (ne_of_gt sphereIntegral_one_pos)
  have hc2_zero : c2 = 0 := by
    have hp2 : l2PairOmega2CLM 4 w4 = 0 := by
      dsimp [w4]
      have hi := congrFun (congrArg DFunLike.coe
        (l2PairOmega2CLM_comp_incl (s + 4) 4 (by omega))) u.1.1
      dsimp at hi; rw [hi]; exact hu_p2
    rw [hw4_span, map_add, map_smul, map_smul, l2PairOmega2CLM_smooth, l2PairOmega2CLM_smooth,
        mul_one, sphereIntegral_omega2_eq_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hp2
    exact (mul_eq_zero.mp hp2).resolve_right (ne_of_gt sphereIntegral_omega2_sq_pos)
  rw [hc0_zero, hc2_zero, zero_smul, zero_smul, add_zero] at hw4_span
  exact Subtype.ext (Subtype.ext (sphereIncl_injective (s + 4) 4 (by omega)
    (by simpa [w4] using hw4_span)))

/-- **Spin-2 Biharmonic Isomorphism on `SphereEvenL2H`**:
`(1/2) Δ_γ (Δ_γ + 2) : SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s` is a topological linear
isomorphism for every `s ∈ ℕ`. -/
def biharmonicSpin2L2Equiv (s : ℕ) :
    SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s :=
  let L0 : SphereEvenL2H (s + 4) ≃L[ℝ] SphereEvenL2H s :=
    smulContinuousLinearEquiv (1 / 2 : ℝ) (by norm_num) (oneSubLapL2SqEquiv s)
  let K : SphereEvenL2H (s + 4) →L[ℝ] SphereEvenL2H s :=
    (-2 : ℝ) • ((sphereEvenL2Incl (s + 2) s (by omega)).comp
      (oneSubSphereLapL2Equiv (s + 2)).toContinuousLinearMap) +
    (3 / 2 : ℝ) • sphereEvenL2Incl (s + 4) s (by omega)
  have hdecomp : biharmonicSpin2L2CLM s = L0.toContinuousLinearMap + K := by
    ext u
    change biharmonicSpin2H s u.1.1 =
      (1 / 2 : ℝ) • oneSubSphereLapCLM s (oneSubSphereLapCLM (s + 2) u.1.1) +
        ((-2 : ℝ) • sphereIncl (s + 2) s (by omega) (oneSubSphereLapCLM (s + 2) u.1.1) +
         (3 / 2 : ℝ) • sphereIncl (s + 4) s (by omega) u.1.1)
    unfold biharmonicSpin2H
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply]
    have hc := congrFun (congrArg DFunLike.coe
      (oneSubSphereLapCLM_comp_incl (s + 2) s (by omega))) u.1.1
    dsimp at hc
    rw [hc]
    module
  have hK_cpt : IsCompactOperator K := by
    dsimp [K]
    exact (((isCompactOperator_sphereEvenL2Incl (by omega : s < s + 2)).comp_clm
      (oneSubSphereLapL2Equiv (s + 2)).toContinuousLinearMap).smul (-2 : ℝ)).add
      ((isCompactOperator_sphereEvenL2Incl (by omega : s < s + 4)).smul (3 / 2 : ℝ))
  continuousLinearEquivOfCompactPerturbation L0 hdecomp hK_cpt (ker_biharmonicSpin2L2CLM s)

@[simp] lemma biharmonicSpin2L2Equiv_apply (s : ℕ) (u : SphereEvenL2H (s + 4)) :
    biharmonicSpin2L2Equiv s u = biharmonicSpin2L2CLM s u := rfl

/-- Element `ω₂ ∈ SphereEvenMeanZeroH s`. -/
def omega2EvenMeanZeroH (s : ℕ) : SphereEvenMeanZeroH s :=
  ⟨omega2EvenH s, by
    rw [mem_sphereEvenMeanZeroSubmodule_iff, coe_omega2EvenH, l2PairOneCLM_smooth,
        sphereIntegral_omega2_eq_zero]⟩

/-- Inclusion `SphereEvenL2H s →L[ℝ] SphereEvenMeanZeroH s`. -/
def inclEvenL2ToMeanZeroCLM (s : ℕ) : SphereEvenL2H s →L[ℝ] SphereEvenMeanZeroH s :=
  ((SphereEvenL2Submodule s).subtypeL).codRestrict (SphereEvenMeanZeroSubmodule s) fun u =>
    ((mem_sphereEvenL2Submodule_iff s u.1).mp u.2).1

/-- Orthogonal `ℓ = 1 ⊕ (ℓ ≥ 2)` decomposition
`SphereEvenMeanZeroH s ≃L[ℝ] (ℝ × SphereEvenL2H s)` via `u ↦ (⟨ω₂, u⟩_{L²}, u_{ℓ ≥ 2})`. -/
def sphereEvenMeanZeroDecompEquiv (s : ℕ) :
    SphereEvenMeanZeroH s ≃L[ℝ] (ℝ × SphereEvenL2H s) :=
  let V2 : ℝ := sphereIntegral ((SmoothSphereFn.sphereOmega 2) * (SmoothSphereFn.sphereOmega 2))
  let pair2 : SphereEvenMeanZeroH s →L[ℝ] ℝ :=
    (l2PairOmega2EvenCLM s).comp (SphereEvenMeanZeroSubmodule s).subtypeL
  let proj2 : SphereEvenMeanZeroH s →L[ℝ] SphereEvenL2H s :=
    (retractEvenL2CLM s).comp (SphereEvenMeanZeroSubmodule s).subtypeL
  let fwd : SphereEvenMeanZeroH s →L[ℝ] (ℝ × SphereEvenL2H s) := pair2.prod proj2
  let inv : (ℝ × SphereEvenL2H s) →L[ℝ] SphereEvenMeanZeroH s :=
    (V2⁻¹ • ContinuousLinearMap.fst ℝ ℝ (SphereEvenL2H s)).smulRight (omega2EvenMeanZeroH s) +
      (inclEvenL2ToMeanZeroCLM s).comp (ContinuousLinearMap.snd ℝ ℝ (SphereEvenL2H s))
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun u => by
      have hu1 : l2PairOneCLM s u.1.1 = 0 := u.2
      apply Subtype.ext; apply Subtype.ext
      change (V2⁻¹ * l2PairOmega2CLM s u.1.1) •
          smoothToSphereH s (SmoothSphereFn.sphereOmega 2) +
          (projEvenL2CLM s u.1).1 = u.1.1
      rw [coe_projEvenL2CLM_apply, hu1, mul_zero, zero_smul, sub_zero]
      dsimp [V2]
      abel)
    (fun ⟨c, v⟩ => by
      have hV2 : V2 ≠ 0 := ne_of_gt sphereIntegral_omega2_sq_pos
      obtain ⟨_, hv2⟩ := (mem_sphereEvenL2Submodule_iff s v.1).mp v.2
      refine Prod.ext ?_ ?_
      · change l2PairOmega2CLM s
          ((V2⁻¹ * c) • smoothToSphereH s (SmoothSphereFn.sphereOmega 2) + v.1.1) = c
        rw [map_add, map_smul, l2PairOmega2CLM_smooth, hv2, add_zero, smul_eq_mul]
        dsimp [V2] at hV2 ⊢
        rw [mul_assoc, mul_comm c V2, ← mul_assoc, inv_mul_cancel₀ hV2, one_mul]
      · apply Subtype.ext; apply Subtype.ext
        change (projEvenL2CLM s
          ((V2⁻¹ * c) • omega2EvenH s + v.1)).1 = v.1.1
        rw [map_add, map_smul, projEvenL2CLM_eq_self_of_mem v.2]
        have hw_zero : projEvenL2CLM s (omega2EvenH s) = 0 := by
          apply Subtype.ext
          rw [coe_projEvenL2CLM_apply, coe_omega2EvenH, l2PairOneCLM_smooth,
              l2PairOmega2CLM_smooth, sphereIntegral_omega2_eq_zero, mul_zero, zero_smul,
              sub_zero]
          dsimp [V2] at hV2
          rw [inv_mul_cancel₀ hV2, one_smul, sub_self]; rfl
        rw [hw_zero, smul_zero, zero_add])

/-- **Pre-Neck Full Torsion Controller Isomorphism (`preNeckTorsionEquiv`)**:
For any nonzero `ℓ = 1` electric/magnetic modulation gains `κ_el ≠ 0`, `κ_mag ≠ 0`, nonzero
`ℓ ≥ 2` shear integral gain `κ_shear ≠ 0`, and any bounded lower-triangular `ℓ = 1 → (ℓ ≥ 2)`
cross-coupling `B : (ℝ × ℝ) →L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)`, the combined pre-neck
linearized torsion map
`((c_el, δj), (u_el, u_mag)) ↦ (div_γ(δP), curl_γ(δP))`
is a `ContinuousLinearEquiv`
`((ℝ × ℝ) × (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4))) ≃L[ℝ]
  (SphereEvenMeanZeroH s × SphereEvenMeanZeroH s)`. -/
def preNeckTorsionEquiv (s : ℕ)
    {κ_el κ_mag κ_shear : ℝ}
    (hκ_el : κ_el ≠ 0) (hκ_mag : κ_mag ≠ 0) (hκ_shear : κ_shear ≠ 0)
    (B : (ℝ × ℝ) →L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)) :
    ((ℝ × ℝ) × (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4))) ≃L[ℝ]
      (SphereEvenMeanZeroH s × SphereEvenMeanZeroH s) :=
  let A_low : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (smulContinuousLinearEquiv κ_el hκ_el (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
      (smulContinuousLinearEquiv κ_mag hκ_mag (ContinuousLinearEquiv.refl ℝ ℝ))
  let D_high : (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4)) ≃L[ℝ]
      (SphereEvenL2H s × SphereEvenL2H s) :=
    (smulContinuousLinearEquiv κ_shear hκ_shear (biharmonicSpin2L2Equiv s)).prodCongr
      (smulContinuousLinearEquiv κ_shear hκ_shear (biharmonicSpin2L2Equiv s))
  let E_block :
      ((ℝ × ℝ) × (SphereEvenL2H (s + 4) × SphereEvenL2H (s + 4))) ≃L[ℝ]
        ((ℝ × ℝ) × (SphereEvenL2H s × SphereEvenL2H s)) :=
    blockLowerTriangularEquiv A_low D_high B
  let E_reord :
      ((ℝ × ℝ) × (SphereEvenL2H s × SphereEvenL2H s)) ≃L[ℝ]
        ((ℝ × SphereEvenL2H s) × (ℝ × SphereEvenL2H s)) :=
    ContinuousLinearEquiv.equivOfInverse
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
       (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      ((((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
       (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
  (E_block.trans E_reord).trans
    ((sphereEvenMeanZeroDecompEquiv s).symm.prodCongr (sphereEvenMeanZeroDecompEquiv s).symm)

/-! ### 5. Global Uniformization Diffeomorphism `Θ_b : S² → S²` (`|b| < 1`) and `thetaPullbackEquiv` -/

end TruthMines.SubextremalKerrHorizonGluing
