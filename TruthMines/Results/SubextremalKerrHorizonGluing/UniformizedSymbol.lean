module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyStage12

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ### 4C-3b. Uniformized 2nd-Order Block `+1` Sobolev Smoothing Identities -/

/-- Smooth pullback `f ↦ f ∘ Θ_b` on `SmoothSphereFn`. -/
def thetaPullSmooth (b : ℝ) (f : SmoothSphereFn) : SmoothSphereFn :=
  SmoothSphereFn.compStereoMap (thetaFwd b) (contDiff_thetaFwd b)
    (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b) f

@[simp] lemma thetaPullSmooth_chart (b : ℝ) (f : SmoothSphereFn) (c : Bool) (p : Pt2) :
    (thetaPullSmooth b f).chart c p = f.chart c (thetaFwd b p) := rfl

lemma thetaPullbackCLM_comp_thetaPushforwardCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    (thetaPullbackCLM b hb r).comp (thetaPushforwardCLM b hb r) =
      ContinuousLinearMap.id ℝ (SphereH r) := by
  ext u; exact (thetaPullbackSphereEquiv b hb r).apply_symm_apply u

lemma thetaPushforwardCLM_comp_thetaPullbackCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    (thetaPushforwardCLM b hb r).comp (thetaPullbackCLM b hb r) =
      ContinuousLinearMap.id ℝ (SphereH r) := by
  ext u; exact (thetaPullbackSphereEquiv b hb r).symm_apply_apply u

lemma thetaPullbackCLM_comp_mulSmoothCLM (b : ℝ) (hb : |b| < 1) (f : SmoothSphereFn) (r : ℕ) :
    (thetaPullbackCLM b hb r).comp (mulSmoothCLM f r) =
      (mulSmoothCLM (thetaPullSmooth b f) r).comp (thetaPullbackCLM b hb r) := by
  apply clm_eq_of_smoothToSphereH_eq; intro g
  simp only [ContinuousLinearMap.comp_apply, mulSmoothCLM_smooth, thetaPullbackCLM_smooth]
  rfl

lemma thetaPullbackCLM_comp_mulSmoothCLM_comp_thetaPushforwardCLM
    (b : ℝ) (hb : |b| < 1) (f : SmoothSphereFn) (r : ℕ) :
    (thetaPullbackCLM b hb r).comp ((mulSmoothCLM f r).comp (thetaPushforwardCLM b hb r)) =
      mulSmoothCLM (thetaPullSmooth b f) r := by
  rw [← ContinuousLinearMap.comp_assoc, thetaPullbackCLM_comp_mulSmoothCLM,
      ContinuousLinearMap.comp_assoc, thetaPullbackCLM_comp_thetaPushforwardCLM,
      ContinuousLinearMap.comp_id]

/-- Conjugating `D : SphereH (r + 2) →L[ℝ] SphereH r` into Kerr horizon `p`-space preserves
`FactorsThroughSphereIncl r`. -/
lemma factorsThroughSphereIncl_of_thetaConj (b : ℝ) (hb : |b| < 1) (r : ℕ)
    {D : SphereH (r + 2) →L[ℝ] SphereH r}
    (h : FactorsThroughSphereIncl r
      ((thetaPullbackCLM b hb r).comp (D.comp (thetaPushforwardCLM b hb (r + 2))))) :
    FactorsThroughSphereIncl r D := by
  rcases h with ⟨R, hR⟩
  refine ⟨(thetaPushforwardCLM b hb (r + 1)).comp (R.comp (thetaPullbackCLM b hb (r + 2))), ?_⟩
  have h1 : D = (thetaPushforwardCLM b hb r).comp
      (((thetaPullbackCLM b hb r).comp (D.comp (thetaPushforwardCLM b hb (r + 2)))).comp
        (thetaPullbackCLM b hb (r + 2))) := by
    ext x
    have e1 := congrFun (congrArg DFunLike.coe
      (thetaPushforwardCLM_comp_thetaPullbackCLM b hb (r + 2))) x
    have e2 := congrFun (congrArg DFunLike.coe
      (thetaPushforwardCLM_comp_thetaPullbackCLM b hb r)) (D x)
    dsimp at e1 e2 ⊢
    rw [e1, e2]
  rw [h1, hR]
  ext x
  have hc := congrFun (congrArg DFunLike.coe
    (thetaPushforwardCLM_comp_sphereIncl b hb (r + 1) r (by omega)))
    (R (thetaPullbackCLM b hb (r + 2) x))
  simpa using hc

/-- Single-slot `Sym2KillingH` embedding `u ↦ (if a = a₁ ∧ d = d₁ then u else 0)`. -/
def singleSym2KillingCLM (s : ℕ) (a₁ d₁ : Fin 3) : SphereH s →L[ℝ] Sym2KillingH s :=
  mkSym2KillingCLM fun a d =>
    if a = a₁ ∧ d = d₁ then ContinuousLinearMap.id ℝ (SphereH s) else 0

lemma sym2KillingH_eq_sum_single (s : ℕ) (T : Sym2KillingH s) :
    T = ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, singleSym2KillingCLM s a₁ d₁ (T a₁ d₁) := by
  ext a d
  simp only [Finset.sum_apply, singleSym2KillingCLM, mkSym2KillingCLM_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · simp
    · intro d₁ _ hd₁; simp [hd₁, hd₁.symm, _root_.zero_apply]
    · intro hd; exact False.elim (hd (Finset.mem_univ d))
  · intro a₁ _ ha₁; simp [ha₁, ha₁.symm, _root_.zero_apply]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

lemma clm_eq_of_singleSym2KillingCLM_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {L₁ L₂ : Sym2KillingH s →L[ℝ] E}
    (h : ∀ a₁ d₁ : Fin 3,
      L₁.comp (singleSym2KillingCLM s a₁ d₁) = L₂.comp (singleSym2KillingCLM s a₁ d₁)) :
    L₁ = L₂ := by
  ext T
  conv_lhs => rw [sym2KillingH_eq_sum_single s T]
  conv_rhs => rw [sym2KillingH_eq_sum_single s T]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun d₁ _ => ?_
  exact congrFun (congrArg DFunLike.coe (h a₁ d₁)) (T a₁ d₁)

lemma factorsThroughSym2KillingIncl_of_slots_single {s r : ℕ}
    {L : Sym2KillingH s →L[ℝ] Sym2KillingH r}
    (h : ∀ a₁ d₁ a₂ d₂ : Fin 3,
      FactorsThroughSphereIncl r
        ((projKillingMatCLM r a₂ d₂).comp (L.comp (singleSym2KillingCLM s a₁ d₁)))) :
    FactorsThroughSym2KillingIncl r L := by
  have heq : L = mkSym2KillingCLM fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        ((projKillingMatCLM r a₂ d₂).comp (L.comp (singleSym2KillingCLM s a₁ d₁))).comp
          (projKillingMatCLM s a₁ d₁) := by
    apply clm_eq_of_singleSym2KillingCLM_eq; intro a₀ d₀
    ext u a₂ d₂
    simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
      projKillingMatCLM_apply, singleSym2KillingCLM]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single d₀]
      · simp
      · intro d₁ _ hd₁; simp [hd₁, hd₁.symm, _root_.zero_apply]
      · intro hd; exact False.elim (hd (Finset.mem_univ d₀))
    · intro a₁ _ ha₁; simp [ha₁, ha₁.symm, _root_.zero_apply]
    · intro ha; exact False.elim (ha (Finset.mem_univ a₀))
  rw [heq]
  exact FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun a₁ _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun d₁ _ =>
        (h a₁ d₁ a₂ d₂).comp_right _

/-- Round tracefree Hessian operator `G ↦ (S_{a d}(G))_{a, d}` into `Sym2KillingH r`. -/
def tracefreeHessSym2H (r : ℕ) : SphereH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a d => tracefreeHessLH a d r

/-- Global `SO(3)` tangential orthogonal projection `Π_{a d}(ω) = δ_{a d} - ω_a ω_d` onto `T_ω S²`. -/
def sphereTanProjSmooth (a d : Fin 3) : SmoothSphereFn :=
  (if a = d then (1 : SmoothSphereFn) else 0) -
    SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega d

lemma sphereTanProjSmooth_symm (a d : Fin 3) :
    sphereTanProjSmooth a d = sphereTanProjSmooth d a := by
  unfold sphereTanProjSmooth
  by_cases h : a = d
  · subst h; rfl
  · have h' : d ≠ a := Ne.symm h
    simp [h, h', mul_comm]

lemma sphereTanProjSmooth_chart (c : Bool) (a d : Fin 3) (p : Pt2) :
    (sphereTanProjSmooth a d).chart c p =
      (4 / (1 + normSq2 p) ^ 2) *
        (killVecX c a p * killVecX c d p + killVecY c a p * killVecY c d p) := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  unfold sphereTanProjSmooth
  cases c <;> fin_cases a <;> fin_cases d <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
      SmoothSphereFn.zero_chart, SmoothSphereFn.sphereOmega, killVecX, killVecY, poleSign,
      Bool.false_eq_true]
     apply eq_of_sub_eq_zero; field_simp [h1]; unfold normSq2; ring)

lemma dualTracefreeHessL_symm (a m : Fin 3) (f : SmoothSphereFn) :
    dualTracefreeHessL a m f = dualTracefreeHessL m a f := by
  have ht := sum_tracefreeHessL_diag f
  have ho0 := sum_sphereOmega_tracefreeHessL 0 f
  have ho1 := sum_sphereOmega_tracefreeHessL 1 f
  have ho2 := sum_sphereOmega_tracefreeHessL 2 f
  have hs10 := tracefreeHessL_symm 1 0 f
  have hs20 := tracefreeHessL_symm 2 0 f
  have hs21 := tracefreeHessL_symm 2 1 f
  simp only [Fin.sum_univ_three] at ht ho0 ho1 ho2
  fin_cases a <;> fin_cases m
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [dualTracefreeHessL_0, dualTracefreeHessL_1]
    ext ch p
    have et := congrFun (congrArg (fun g => g.chart ch) ht) p
    have eo := congrFun (congrArg (fun g => g.chart ch) ho2) p
    simp only [hs10, hs20, hs21, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at et eo ⊢
    linear_combination (SmoothSphereFn.sphereOmega 2).chart ch p * et - eo
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [dualTracefreeHessL_0, dualTracefreeHessL_2]
    ext ch p
    have et := congrFun (congrArg (fun g => g.chart ch) ht) p
    have eo := congrFun (congrArg (fun g => g.chart ch) ho1) p
    simp only [hs10, hs20, hs21, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at et eo ⊢
    linear_combination eo - (SmoothSphereFn.sphereOmega 1).chart ch p * et
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [dualTracefreeHessL_1, dualTracefreeHessL_0]
    ext ch p
    have et := congrFun (congrArg (fun g => g.chart ch) ht) p
    have eo := congrFun (congrArg (fun g => g.chart ch) ho2) p
    simp only [hs10, hs20, hs21, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at et eo ⊢
    linear_combination eo - (SmoothSphereFn.sphereOmega 2).chart ch p * et
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [dualTracefreeHessL_1, dualTracefreeHessL_2]
    ext ch p
    have et := congrFun (congrArg (fun g => g.chart ch) ht) p
    have eo := congrFun (congrArg (fun g => g.chart ch) ho0) p
    simp only [hs10, hs20, hs21, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at et eo ⊢
    linear_combination (SmoothSphereFn.sphereOmega 0).chart ch p * et - eo
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [dualTracefreeHessL_2, dualTracefreeHessL_0]
    ext ch p
    have et := congrFun (congrArg (fun g => g.chart ch) ht) p
    have eo := congrFun (congrArg (fun g => g.chart ch) ho1) p
    simp only [hs10, hs20, hs21, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at et eo ⊢
    linear_combination (SmoothSphereFn.sphereOmega 1).chart ch p * et - eo
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [dualTracefreeHessL_2, dualTracefreeHessL_1]
    ext ch p
    have et := congrFun (congrArg (fun g => g.chart ch) ht) p
    have eo := congrFun (congrArg (fun g => g.chart ch) ho0) p
    simp only [hs10, hs20, hs21, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at et eo ⊢
    linear_combination eo - (SmoothSphereFn.sphereOmega 0).chart ch p * et
  · rfl

lemma sum_dualTracefreeHessL_diag (f : SmoothSphereFn) :
    (∑ a : Fin 3, dualTracefreeHessL a a f) = 0 := by
  simp only [Fin.sum_univ_three, dualTracefreeHessL_0, dualTracefreeHessL_1, dualTracefreeHessL_2,
    tracefreeHessL_symm 1 0 f, tracefreeHessL_symm 2 0 f, tracefreeHessL_symm 2 1 f]
  ext ch p
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    SmoothSphereFn.zero_chart]
  ring

lemma sum_sphereOmega_dualTracefreeHessL (m : Fin 3) (f : SmoothSphereFn) :
    (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * dualTracefreeHessL a m f) = 0 := by
  simp only [Fin.sum_univ_three, dualTracefreeHessL_0, dualTracefreeHessL_1, dualTracefreeHessL_2]
  ext ch p
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    SmoothSphereFn.zero_chart]
  ring

/-- Global 0th-order projection weights `(1/2)(Π_{d a} Π_{e m} + Π_{d m} Π_{e a} - Π_{d e} Π_{a m})`
projecting `Sym2KillingH` onto round tangential symmetric tracefree 2-tensors on `(S², γ₀)`. -/
def roundTanTracefreeWeight (d e a m : Fin 3) : SmoothSphereFn :=
  (1 / 2 : ℝ) •
    (sphereTanProjSmooth d a * sphereTanProjSmooth e m +
     sphereTanProjSmooth d m * sphereTanProjSmooth e a -
     sphereTanProjSmooth d e * sphereTanProjSmooth a m)

/-- Global 0th-order round tangential symmetric tracefree projector on `Sym2KillingH r`. -/
def roundTanTracefreeCLM (r : ℕ) : Sym2KillingH r →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun d e =>
    ∑ a : Fin 3, ∑ m : Fin 3,
      (mulSmoothCLM (roundTanTracefreeWeight d e a m) r).comp (projKillingMatCLM r a m)

lemma roundTanTracefreeCLM_comp_sym2KillingIncl (s r : ℕ) (hrs : r ≤ s) :
    (roundTanTracefreeCLM r).comp (sym2KillingIncl s r hrs) =
      (sym2KillingIncl s r hrs).comp (roundTanTracefreeCLM s) := by
  ext T d e
  unfold roundTanTracefreeCLM
  simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
    projKillingMatCLM_apply, sym2KillingIncl_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
  exact congrFun (congrArg DFunLike.coe (mulSmoothCLM_comp_sphereIncl _ s r hrs)) (T a m)

lemma factorsThroughSym2KillingIncl_sym2KillingLapH_roundTanTracefreeCLM_sub (r : ℕ) :
    FactorsThroughSym2KillingIncl r
      ((sym2KillingLapH r).comp (roundTanTracefreeCLM (r + 2)) -
       (roundTanTracefreeCLM r).comp (sym2KillingLapH r)) := by
  have heq :
      (sym2KillingLapH r).comp (roundTanTracefreeCLM (r + 2)) -
        (roundTanTracefreeCLM r).comp (sym2KillingLapH r) =
      mkSym2KillingCLM fun d e =>
        ∑ a : Fin 3, ∑ m : Fin 3,
          (((sphereLapH r).comp (mulSmoothCLM (roundTanTracefreeWeight d e a m) (r + 2)) -
            (mulSmoothCLM (roundTanTracefreeWeight d e a m) r).comp (sphereLapH r))).comp
            (projKillingMatCLM (r + 2) a m) := by
    ext T d e
    simp only [roundTanTracefreeCLM, sym2KillingLapH, _root_.sub_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
      projKillingMatCLM_apply, map_sum, ← Finset.sum_sub_distrib]
  rw [heq]
  refine FactorsThroughSym2KillingIncl.of_slots fun d e =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun a _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ => ?_
  rw [sphereLapH_mulSmoothCLM_sub]
  exact (FactorsThroughSphereIncl.of_incl_le (le_refl (r + 1)) _).comp_right _

private lemma sum_roundTanTracefreeWeight_of_tan_sym_tf
    {T : Fin 3 → Fin 3 → SmoothSphereFn}
    (hsym : ∀ a m : Fin 3, T a m = T m a)
    (htr : (∑ a : Fin 3, T a a) = 0)
    (horth : ∀ m : Fin 3, (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * T a m) = 0)
    (d e : Fin 3) :
    (∑ a : Fin 3, ∑ m : Fin 3, roundTanTracefreeWeight d e a m * T a m) = T d e := by
  have horth_r : ∀ a : Fin 3, (∑ m : Fin 3, SmoothSphereFn.sphereOmega m * T a m) = 0 := by
    intro a; simp_rw [hsym a]; exact horth a
  have hproj_l : ∀ (x m : Fin 3),
      (∑ a : Fin 3, sphereTanProjSmooth x a * T a m) = T x m := by
    intro x m
    ext ch p
    have ho := congrFun (congrArg (fun g => g.chart ch) (horth m)) p
    unfold sphereTanProjSmooth
    rw [SmoothSphereFn.sum_chart]
    fin_cases x
    · simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart] at ho ⊢
      linear_combination -(SmoothSphereFn.sphereOmega 0).chart ch p * ho
    · simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart] at ho ⊢
      linear_combination -(SmoothSphereFn.sphereOmega 1).chart ch p * ho
    · simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart] at ho ⊢
      linear_combination -(SmoothSphereFn.sphereOmega 2).chart ch p * ho
  have hproj2 : ∀ (x y : Fin 3),
      (∑ a : Fin 3, ∑ m : Fin 3, sphereTanProjSmooth x a * sphereTanProjSmooth y m * T a m) =
        T x y := by
    intro x y
    rw [Finset.sum_comm]
    have h1 : ∀ m : Fin 3,
        (∑ a : Fin 3, sphereTanProjSmooth x a * sphereTanProjSmooth y m * T a m) =
          sphereTanProjSmooth y m * (∑ a : Fin 3, sphereTanProjSmooth x a * T a m) := by
      intro m; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ext ch p; simp only [SmoothSphereFn.mul_chart]; ring
    simp_rw [h1, hproj_l x, hsym x]
    exact hproj_l y x
  have hproj2_swap :
      (∑ a : Fin 3, ∑ m : Fin 3, sphereTanProjSmooth d m * sphereTanProjSmooth e a * T a m) =
        T d e := by
    have h1 : ∀ a m : Fin 3,
        sphereTanProjSmooth d m * sphereTanProjSmooth e a * T a m =
          sphereTanProjSmooth e a * sphereTanProjSmooth d m * T a m := by
      intro a m; ext ch p; simp only [SmoothSphereFn.mul_chart]; ring
    simp_rw [h1]; rw [hproj2 e d, hsym e d]
  have htr_proj :
      (∑ a : Fin 3, ∑ m : Fin 3, sphereTanProjSmooth d e * sphereTanProjSmooth a m * T a m) = 0 := by
    have h1 : (∑ a : Fin 3, ∑ m : Fin 3, sphereTanProjSmooth a m * T a m) = 0 := by
      have h2 : ∀ a : Fin 3,
          (∑ m : Fin 3, sphereTanProjSmooth a m * T a m) = T a a := by
        intro a; simp_rw [hsym a]; exact hproj_l a a
      simp_rw [h2]; exact htr
    have h3 : (∑ a : Fin 3, ∑ m : Fin 3, sphereTanProjSmooth d e * sphereTanProjSmooth a m * T a m) =
        sphereTanProjSmooth d e * (∑ a : Fin 3, ∑ m : Fin 3, sphereTanProjSmooth a m * T a m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by
        ext ch p; simp only [SmoothSphereFn.mul_chart]; ring
    rw [h3, h1, mul_zero]
  ext ch p
  have e1 := congrFun (congrArg (fun g => g.chart ch) (hproj2 d e)) p
  have e2 := congrFun (congrArg (fun g => g.chart ch) hproj2_swap) p
  have e3 := congrFun (congrArg (fun g => g.chart ch) htr_proj) p
  unfold roundTanTracefreeWeight
  simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
    SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.zero_chart]
    at e1 e2 e3 ⊢
  have hexp :
      (∑ x : Fin 3, ∑ x_1 : Fin 3,
        (1 / 2 : ℝ) *
          ((sphereTanProjSmooth d x).chart ch p * (sphereTanProjSmooth e x_1).chart ch p +
           (sphereTanProjSmooth d x_1).chart ch p * (sphereTanProjSmooth e x).chart ch p -
           (sphereTanProjSmooth d e).chart ch p * (sphereTanProjSmooth x x_1).chart ch p) *
          (T x x_1).chart ch p) =
      (1 / 2 : ℝ) *
        ((∑ x : Fin 3, ∑ x_1 : Fin 3,
            (sphereTanProjSmooth d x).chart ch p * (sphereTanProjSmooth e x_1).chart ch p *
              (T x x_1).chart ch p) +
         (∑ x : Fin 3, ∑ x_1 : Fin 3,
            (sphereTanProjSmooth d x_1).chart ch p * (sphereTanProjSmooth e x).chart ch p *
              (T x x_1).chart ch p) -
         (∑ x : Fin 3, ∑ x_1 : Fin 3,
            (sphereTanProjSmooth d e).chart ch p * (sphereTanProjSmooth x x_1).chart ch p *
              (T x x_1).chart ch p)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hexp, e1, e2, e3]; ring

/-- **`roundTanTracefreeCLM` Fixes `roundSpin2SynthH` Identically**:
Both `tracefreeHessLH` and `dualTracefreeHessLH` already take values in the tangential symmetric
tracefree subbundle of `Sym2KillingH r`. -/
theorem roundTanTracefreeCLM_comp_roundSpin2SynthH (r : ℕ) :
    (roundTanTracefreeCLM r).comp (roundSpin2SynthH r) = roundSpin2SynthH r := by
  have hfst : ∀ d e : Fin 3,
      (∑ a : Fin 3, ∑ m : Fin 3,
        (mulSmoothCLM (roundTanTracefreeWeight d e a m) r).comp (tracefreeHessLH a m r)) =
      tracefreeHessLH d e r := fun d e =>
    clm_eq_of_smoothToSphereH_eq fun f => by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, tracefreeHessLH_smooth,
        mulSmoothCLM_smooth]
      rw [← sum_roundTanTracefreeWeight_of_tan_sym_tf
        (fun a m => tracefreeHessL_symm a m f)
        (sum_tracefreeHessL_diag f)
        (fun m => sum_sphereOmega_tracefreeHessL m f) d e]
      simp only [Fin.sum_univ_three, smoothToSphereH_add]
  have hsnd : ∀ d e : Fin 3,
      (∑ a : Fin 3, ∑ m : Fin 3,
        (mulSmoothCLM (roundTanTracefreeWeight d e a m) r).comp (dualTracefreeHessLH a m r)) =
      dualTracefreeHessLH d e r := fun d e =>
    clm_eq_of_smoothToSphereH_eq fun f => by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, dualTracefreeHessLH_smooth,
        mulSmoothCLM_smooth]
      rw [← sum_roundTanTracefreeWeight_of_tan_sym_tf
        (fun a m => dualTracefreeHessL_symm a m f)
        (sum_dualTracefreeHessL_diag f)
        (fun m => sum_sphereOmega_dualTracefreeHessL m f) d e]
      simp only [Fin.sum_univ_three, smoothToSphereH_add]
  apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩; ext d e
  have e1 := congrFun (congrArg DFunLike.coe (hfst d e)) u₁
  have e2 := congrFun (congrArg DFunLike.coe (hsnd d e)) u₂
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply] at e1 e2
  simp only [roundTanTracefreeCLM, roundSpin2SynthH, ContinuousLinearMap.comp_apply,
    mkSym2KillingCLM_apply, _root_.sum_apply, _root_.add_apply, projKillingMatCLM_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_add, Finset.sum_add_distrib, e1, e2]

/-- Single-slot planar tracefree components `((slotPlanar22 - slotPlanar33)/2, slotPlanar23)`. -/
def slotTf22 (c : Bool) (a₁ d₁ : Fin 3) (p : Pt2) : ℝ :=
  (1 / 2 : ℝ) * (slotPlanar22 c a₁ d₁ p - slotPlanar33 c a₁ d₁ p)

def slotTf23 (c : Bool) (a₁ d₁ : Fin 3) (p : Pt2) : ℝ :=
  slotPlanar23 c a₁ d₁ p

lemma roundTanTracefreeWeight_chart_eq (c : Bool) (d e a₁ d₁ : Fin 3) (p : Pt2) :
    (roundTanTracefreeWeight d e a₁ d₁).chart c p =
      killingChartOfPlanar c (slotTf22 c a₁ d₁) (slotTf23 c a₁ d₁)
        (fun q => -slotTf22 c a₁ d₁ q) d e p := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  unfold roundTanTracefreeWeight
  simp only [SmoothSphereFn.smul_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart,
    SmoothSphereFn.mul_chart, sphereTanProjSmooth_chart]
  unfold killingChartOfPlanar slotTf22 slotTf23 slotPlanar22 slotPlanar23 slotPlanar33
  field_simp [h1]; ring

lemma sum_thetaPullMat_killVec (b : ℝ) (d : Fin 3) (c : Bool) (p : Pt2) :
    (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecX c a (thetaFwd b p)) =
      dThetaFwd11 b p * killVecX c d p + dThetaFwd12 b p * killVecY c d p ∧
    (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecY c a (thetaFwd b p)) =
      dThetaFwd12 b p * killVecX c d p + dThetaFwd22 b p * killVecY c d p := by
  let q := thetaFwd b p
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c q
  have h1q : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
  unfold thetaPullMatChart
  dsimp only
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  set vx := dThetaFwd11 b p * killVecX c d p + dThetaFwd12 b p * killVecY c d p
  set vy := dThetaFwd12 b p * killVecX c d p + dThetaFwd22 b p * killVecY c d p
  constructor
  · have hsum :
        (4 / (1 + normSq2 q) ^ 2) * (killVecX c 0 q * vx + killVecY c 0 q * vy) * killVecX c 0 q +
          (4 / (1 + normSq2 q) ^ 2) * (killVecX c 1 q * vx + killVecY c 1 q * vy) * killVecX c 1 q +
          (4 / (1 + normSq2 q) ^ 2) * (killVecX c 2 q * vx + killVecY c 2 q * vy) * killVecX c 2 q =
        (4 / (1 + normSq2 q) ^ 2) *
          (vx * ((killVecX c 0 q) ^ 2 + (killVecX c 1 q) ^ 2 + (killVecX c 2 q) ^ 2) +
           vy * (killVecX c 0 q * killVecY c 0 q + killVecX c 1 q * killVecY c 1 q +
             killVecX c 2 q * killVecY c 2 q)) := by ring
    rw [hsum, hXX, hXY]; field_simp [h1q]; ring
  · have hsum' :
        (4 / (1 + normSq2 q) ^ 2) * (killVecX c 0 q * vx + killVecY c 0 q * vy) * killVecY c 0 q +
          (4 / (1 + normSq2 q) ^ 2) * (killVecX c 1 q * vx + killVecY c 1 q * vy) * killVecY c 1 q +
          (4 / (1 + normSq2 q) ^ 2) * (killVecX c 2 q * vx + killVecY c 2 q * vy) * killVecY c 2 q =
        (4 / (1 + normSq2 q) ^ 2) *
          (vx * (killVecX c 0 q * killVecY c 0 q + killVecX c 1 q * killVecY c 1 q +
             killVecX c 2 q * killVecY c 2 q) +
           vy * ((killVecY c 0 q) ^ 2 + (killVecY c 1 q) ^ 2 + (killVecY c 2 q) ^ 2)) := by ring
    rw [hsum', hXY, hYY]; field_simp [h1q]; ring

lemma sum_thetaPullMat_killingChartOfPlanar (b : ℝ) (c : Bool) (W22 W23 W33 : Pt2 → ℝ)
    (d e : Fin 3) (p : Pt2) :
    (∑ a : Fin 3, ∑ m : Fin 3,
      thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
        killingChartOfPlanar c W22 W23 W33 a m (thetaFwd b p)) =
    let q := thetaFwd b p
    let J11 := dThetaFwd11 b p
    let J12 := dThetaFwd12 b p
    let J22 := dThetaFwd22 b p
    killingChartOfPlanar c
      (fun _ => J11 ^ 2 * W22 q + 2 * J11 * J12 * W23 q + J12 ^ 2 * W33 q)
      (fun _ => J11 * J12 * W22 q + (J11 * J22 + J12 ^ 2) * W23 q + J12 * J22 * W33 q)
      (fun _ => J12 ^ 2 * W22 q + 2 * J12 * J22 * W23 q + J22 ^ 2 * W33 q) d e p := by
  obtain ⟨hdX, hdY⟩ := sum_thetaPullMat_killVec b d c p
  obtain ⟨heX, heY⟩ := sum_thetaPullMat_killVec b e c p
  unfold killingChartOfPlanar
  dsimp only
  have hbilin :
      (∑ a : Fin 3, ∑ m : Fin 3,
        thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
          (killVecX c a (thetaFwd b p) * killVecX c m (thetaFwd b p) * W22 (thetaFwd b p) +
           (killVecX c a (thetaFwd b p) * killVecY c m (thetaFwd b p) +
            killVecY c a (thetaFwd b p) * killVecX c m (thetaFwd b p)) * W23 (thetaFwd b p) +
           killVecY c a (thetaFwd b p) * killVecY c m (thetaFwd b p) * W33 (thetaFwd b p))) =
      (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecX c a (thetaFwd b p)) *
        (∑ m : Fin 3, thetaPullMatChart b e m c p * killVecX c m (thetaFwd b p)) *
        W22 (thetaFwd b p) +
      ((∑ a : Fin 3, thetaPullMatChart b d a c p * killVecX c a (thetaFwd b p)) *
         (∑ m : Fin 3, thetaPullMatChart b e m c p * killVecY c m (thetaFwd b p)) +
       (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecY c a (thetaFwd b p)) *
         (∑ m : Fin 3, thetaPullMatChart b e m c p * killVecX c m (thetaFwd b p))) *
        W23 (thetaFwd b p) +
      (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecY c a (thetaFwd b p)) *
        (∑ m : Fin 3, thetaPullMatChart b e m c p * killVecY c m (thetaFwd b p)) *
        W33 (thetaFwd b p) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hbilin, hdX, hdY, heX, heY]; ring

lemma sum_thetaPushMat_killingChartOfPlanar (b : ℝ) (c : Bool) (F22 F23 F33 : Pt2 → ℝ)
    (a₂ d₂ : Fin 3) (p : Pt2) :
    (∑ d : Fin 3, ∑ e : Fin 3,
      thetaPushMatChart b a₂ d c p * thetaPushMatChart b d₂ e c p *
        killingChartOfPlanar c F22 F23 F33 d e p) =
    let K11 := dThetaFwdInv11 b p
    let K12 := dThetaFwdInv12 b p
    let K22 := dThetaFwdInv22 b p
    killingChartOfPlanar c
      (fun _ => K11 ^ 2 * F22 p + 2 * K11 * K12 * F23 p + K12 ^ 2 * F33 p)
      (fun _ => K11 * K12 * F22 p + (K11 * K22 + K12 ^ 2) * F23 p + K12 * K22 * F33 p)
      (fun _ => K12 ^ 2 * F22 p + 2 * K12 * K22 * F23 p + K22 ^ 2 * F33 p)
      a₂ d₂ (thetaFwd b p) := by
  obtain ⟨haX, haY⟩ := sum_thetaPushMat_killVec b a₂ c p
  obtain ⟨hdX, hdY⟩ := sum_thetaPushMat_killVec b d₂ c p
  unfold killingChartOfPlanar
  dsimp only
  have hbilin :
      (∑ d : Fin 3, ∑ e : Fin 3,
        thetaPushMatChart b a₂ d c p * thetaPushMatChart b d₂ e c p *
          (killVecX c d p * killVecX c e p * F22 p +
           (killVecX c d p * killVecY c e p + killVecY c d p * killVecX c e p) * F23 p +
           killVecY c d p * killVecY c e p * F33 p)) =
      (∑ d : Fin 3, thetaPushMatChart b a₂ d c p * killVecX c d p) *
        (∑ e : Fin 3, thetaPushMatChart b d₂ e c p * killVecX c e p) * F22 p +
      ((∑ d : Fin 3, thetaPushMatChart b a₂ d c p * killVecX c d p) *
         (∑ e : Fin 3, thetaPushMatChart b d₂ e c p * killVecY c e p) +
       (∑ d : Fin 3, thetaPushMatChart b a₂ d c p * killVecY c d p) *
         (∑ e : Fin 3, thetaPushMatChart b d₂ e c p * killVecX c e p)) * F23 p +
      (∑ d : Fin 3, thetaPushMatChart b a₂ d c p * killVecY c d p) *
        (∑ e : Fin 3, thetaPushMatChart b d₂ e c p * killVecY c e p) * F33 p := by
    simp only [Fin.sum_univ_three]; ring
  rw [hbilin, haX, haY, hdX, hdY]; ring

lemma sum_thetaPullMat_thetaPushMat (b : ℝ) (c : Bool) (d d₁ : Fin 3) (p : Pt2) :
    (∑ a : Fin 3, thetaPullMatChart b d a c p * thetaPushMatChart b a d₁ c p) =
      (sphereTanProjSmooth d d₁).chart c p := by
  obtain ⟨hdX, hdY⟩ := sum_thetaPullMat_killVec b d c p
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
  rw [sphereTanProjSmooth_chart]
  have hlin :
      (∑ a : Fin 3, thetaPullMatChart b d a c p * thetaPushMatChart b a d₁ c p) =
      (4 / (1 + normSq2 p) ^ 2) *
        ((killVecX c d₁ p * dThetaFwdInv11 b p + killVecY c d₁ p * dThetaFwdInv12 b p) *
          (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecX c a (thetaFwd b p)) +
         (killVecX c d₁ p * dThetaFwdInv12 b p + killVecY c d₁ p * dThetaFwdInv22 b p) *
          (∑ a : Fin 3, thetaPullMatChart b d a c p * killVecY c a (thetaFwd b p))) := by
    unfold thetaPushMatChart
    dsimp only
    simp only [Fin.sum_univ_three]; ring
  rw [hlin, hdX, hdY]
  unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
  field_simp [hdet, h1p]
  unfold dThetaFwdDet; ring

/-- Planar pushed-forward 2nd-derivative quadratic symbols `(Q_{XX}, Q_{XY}, Q_{YY}) =
DΘ_b(p)⁻¹ · (dxx, dxy; dxy, dyy) · DΘ_b(p)⁻ᵀ` for `l ∈ Fin 6`. -/
def roundConjQXX (b : ℝ) (l : Fin 6) (p : Pt2) : ℝ :=
  let dxx : ℝ := if l = 3 then 1 else 0
  let dxy : ℝ := if l = 4 then 1 else 0
  let dyy : ℝ := if l = 5 then 1 else 0
  (dThetaFwdInv11 b p) ^ 2 * dxx + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * dxy +
    (dThetaFwdInv12 b p) ^ 2 * dyy

def roundConjQXY (b : ℝ) (l : Fin 6) (p : Pt2) : ℝ :=
  let dxx : ℝ := if l = 3 then 1 else 0
  let dxy : ℝ := if l = 4 then 1 else 0
  let dyy : ℝ := if l = 5 then 1 else 0
  dThetaFwdInv11 b p * dThetaFwdInv12 b p * dxx +
    (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * dxy +
    dThetaFwdInv12 b p * dThetaFwdInv22 b p * dyy

def roundConjQYY (b : ℝ) (l : Fin 6) (p : Pt2) : ℝ :=
  let dxx : ℝ := if l = 3 then 1 else 0
  let dxy : ℝ := if l = 4 then 1 else 0
  let dyy : ℝ := if l = 5 then 1 else 0
  (dThetaFwdInv12 b p) ^ 2 * dxx + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * dxy +
    (dThetaFwdInv22 b p) ^ 2 * dyy

/-- `SO(3)` 2nd-order coefficient family `(Ψ₀ ∘ Θ_b) * N_{b, m, j₁} * N_{b, n, j₂}`. -/
def roundConjKill2Weight (b : ℝ) (Ψ₀ : SmoothSphereFn) (m n j₁ j₂ : Fin 3) : SmoothSphereFn :=
  thetaPullSmooth b Ψ₀ * thetaPushMatSmooth b m j₁ * thetaPushMatSmooth b n j₂

lemma factorsThroughSphereIncl_thetaConj_mul_kill2_sub (b : ℝ) (hb : |b| < 1)
    (Ψ₀ : SmoothSphereFn) (m n : Fin 3) (r : ℕ) :
    FactorsThroughSphereIncl r
      ((thetaPullbackCLM b hb r).comp
        (((mulSmoothCLM Ψ₀ r).comp ((killLH m r).comp (killLH n (r + 1)))).comp
          (thetaPushforwardCLM b hb (r + 2))) -
       extendChartDiffOpCLM 2 6 r (so3SecondOrderCoeff (roundConjKill2Weight b Ψ₀ m n))
        (fun c i => (contDiff_so3SecondOrderCoeff (roundConjKill2Weight b Ψ₀ m n) c i).contDiffOn)
        dirs2 dirs2_length_le) := by
  have hassoc :
      (thetaPullbackCLM b hb r).comp
        (((mulSmoothCLM Ψ₀ r).comp ((killLH m r).comp (killLH n (r + 1)))).comp
          (thetaPushforwardCLM b hb (r + 2))) =
      (mulSmoothCLM (thetaPullSmooth b Ψ₀) r).comp
        ((thetaPullbackCLM b hb r).comp
          ((killLH m r).comp ((killLH n (r + 1)).comp (thetaPushforwardCLM b hb (r + 2))))) := by
    have h1 := thetaPullbackCLM_comp_mulSmoothCLM b hb Ψ₀ r
    ext x
    have e := congrFun (congrArg DFunLike.coe h1)
      (killLH m r (killLH n (r + 1) (thetaPushforwardCLM b hb (r + 2) x)))
    simpa using e
  rw [hassoc, ← so3SecondOrderCLM_eq_extendChartDiffOpCLM]
  exact factorsThroughSphereIncl_thetaConj_kill2_sub b hb (thetaPullSmooth b Ψ₀) m n r

lemma thetaConfSmooth_pow_chart (b : ℝ) (n : ℕ) (c : Bool) (p : Pt2) :
    ((thetaConfSmooth b) ^ n).chart c p = (thetaConfFactor b p) ^ n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, SmoothSphereFn.mul_chart, ih]; rfl

lemma thetaConfInvSmooth_pow_chart (b : ℝ) (n : ℕ) (c : Bool) (p : Pt2) :
    ((thetaConfInvSmooth b) ^ n).chart c p = (thetaConfFactor b p)⁻¹ ^ n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, SmoothSphereFn.mul_chart, ih]; rfl

lemma killingChartOfPlanar_const_eq (c : Bool) {A0 A1 A2 B0 B1 B2 : ℝ}
    (h0 : A0 = B0) (h1 : A1 = B1) (h2 : A2 = B2) (a d : Fin 3) (q : Pt2) :
    killingChartOfPlanar c (fun _ => A0) (fun _ => A1) (fun _ => A2) a d q =
      killingChartOfPlanar c (fun _ => B0) (fun _ => B1) (fun _ => B2) a d q := by
  subst h0; subst h1; subst h2; rfl

lemma so3SecondOrderCoeff_roundConjKill2Weight_top (b : ℝ) (Ψ₀ : SmoothSphereFn)
    (m n : Fin 3) (c : Bool) (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) (p : Pt2) :
    so3SecondOrderCoeff (roundConjKill2Weight b Ψ₀ m n) c l p =
      Ψ₀.chart c (thetaFwd b p) *
        killingChartOfPlanar c (fun _ => roundConjQXX b l p)
          (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m n (thetaFwd b p) := by
  obtain ⟨hmX, hmY⟩ := sum_thetaPushMat_killVec b m c p
  obtain ⟨hnX, hnY⟩ := sum_thetaPushMat_killVec b n c p
  have hpush_c : ∀ i j : Fin 3, (thetaPushMatSmooth b i j).chart c p = thetaPushMatChart b i j c p :=
    fun _ _ => rfl
  rcases hl with rfl | rfl | rfl
  · unfold so3SecondOrderCoeff roundConjKill2Weight killingChartOfPlanar
      roundConjQXX roundConjQXY roundConjQYY
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, SmoothSphereFn.mul_chart,
      thetaPullSmooth_chart, hpush_c]
    simp only [Fin.sum_univ_three] at hmX hmY hnX hnY ⊢
    linear_combination
      (Ψ₀.chart c (thetaFwd b p) *
        (thetaPushMatChart b n 0 c p * killVecX c 0 p +
         thetaPushMatChart b n 1 c p * killVecX c 1 p +
         thetaPushMatChart b n 2 c p * killVecX c 2 p)) * hmX +
      (Ψ₀.chart c (thetaFwd b p) *
        (dThetaFwdInv11 b p * killVecX c m (thetaFwd b p) +
         dThetaFwdInv12 b p * killVecY c m (thetaFwd b p))) * hnX
  · unfold so3SecondOrderCoeff roundConjKill2Weight killingChartOfPlanar
      roundConjQXX roundConjQXY roundConjQYY
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, SmoothSphereFn.mul_chart,
      thetaPullSmooth_chart, hpush_c]
    simp only [Fin.sum_univ_three] at hmX hmY hnX hnY ⊢
    linear_combination
      (Ψ₀.chart c (thetaFwd b p) *
        (thetaPushMatChart b n 0 c p * killVecY c 0 p +
         thetaPushMatChart b n 1 c p * killVecY c 1 p +
         thetaPushMatChart b n 2 c p * killVecY c 2 p)) * hmX +
      (Ψ₀.chart c (thetaFwd b p) *
        (dThetaFwdInv11 b p * killVecX c m (thetaFwd b p) +
         dThetaFwdInv12 b p * killVecY c m (thetaFwd b p))) * hnY +
      (Ψ₀.chart c (thetaFwd b p) *
        (thetaPushMatChart b n 0 c p * killVecX c 0 p +
         thetaPushMatChart b n 1 c p * killVecX c 1 p +
         thetaPushMatChart b n 2 c p * killVecX c 2 p)) * hmY +
      (Ψ₀.chart c (thetaFwd b p) *
        (dThetaFwdInv12 b p * killVecX c m (thetaFwd b p) +
         dThetaFwdInv22 b p * killVecY c m (thetaFwd b p))) * hnX
  · unfold so3SecondOrderCoeff roundConjKill2Weight killingChartOfPlanar
      roundConjQXX roundConjQXY roundConjQYY
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, SmoothSphereFn.mul_chart,
      thetaPullSmooth_chart, hpush_c]
    simp only [Fin.sum_univ_three] at hmX hmY hnX hnY ⊢
    linear_combination
      (Ψ₀.chart c (thetaFwd b p) *
        (thetaPushMatChart b n 0 c p * killVecY c 0 p +
         thetaPushMatChart b n 1 c p * killVecY c 1 p +
         thetaPushMatChart b n 2 c p * killVecY c 2 p)) * hmY +
      (Ψ₀.chart c (thetaFwd b p) *
        (dThetaFwdInv12 b p * killVecX c m (thetaFwd b p) +
         dThetaFwdInv22 b p * killVecY c m (thetaFwd b p))) * hnY

/-- Smooth `p`-space output weight of `Θ_b^* ∘ proj_{a₂, d₂} ∘ unifPushWeightedTracefreeCLM k`. -/
def unifTfOutWeight (k : ℕ) (b : ℝ) (a₂ d₂ d' e' : Fin 3) : SmoothSphereFn :=
  (thetaConfSmooth b) ^ k *
    (thetaPushMatSmooth b a₂ d' * thetaPushMatSmooth b d₂ e' -
     (1 / 2 : ℝ) • kerrHorTraceCoeffSmooth b d' e' *
       ∑ d : Fin 3, ∑ e : Fin 3,
         thetaPushMatSmooth b a₂ d * thetaPushMatSmooth b d₂ e *
           kerrHorMetricSym2Smooth b d e)

lemma thetaPullback_proj_unifPushWeightedTracefreeCLM (k : ℕ) (b : ℝ) (hb : |b| < 1)
    (r : ℕ) (a₂ d₂ : Fin 3) :
    (thetaPullbackCLM b hb r).comp
      ((projKillingMatCLM r a₂ d₂).comp (unifPushWeightedTracefreeCLM k b hb r)) =
    ∑ d' : Fin 3, ∑ e' : Fin 3,
      (mulSmoothCLM (unifTfOutWeight k b a₂ d₂ d' e') r).comp (projKillingMatCLM r d' e') := by
  apply clm_eq_of_singleSym2KillingCLM_eq; intro d₀ e₀
  apply clm_eq_of_smoothToSphereH_eq; intro f
  have hcancel : ∀ u : SphereH r, thetaPullbackCLM b hb r (thetaPushforwardCLM b hb r u) = u :=
    fun u => congrFun (congrArg DFunLike.coe (thetaPullbackCLM_comp_thetaPushforwardCLM b hb r)) u
  simp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
    unifPushWeightedTracefreeCLM, mkSym2KillingCLM_apply, hcancel, _root_.sum_apply,
    kerrHorTracefreeCLM, _root_.sub_apply, ContinuousLinearMap.id_apply, Pi.sub_apply,
    _root_.smul_apply, kerrHorTraceCLM, singleSym2KillingCLM]
  have htr_f :
      (∑ a : Fin 3, ∑ d : Fin 3,
        mulSmoothCLM (kerrHorTraceCoeffSmooth b a d) r
          ((if a = d₀ ∧ d = e₀ then ContinuousLinearMap.id ℝ (SphereH r) else 0)
            (smoothToSphereH r f))) =
      smoothToSphereH r (kerrHorTraceCoeffSmooth b d₀ e₀ * f) := by
    rw [Finset.sum_eq_single d₀]
    · rw [Finset.sum_eq_single e₀]
      · simp [mulSmoothCLM_smooth]
      · intro d _ hd; simp [hd, hd.symm, _root_.zero_apply]
      · intro he; exact False.elim (he (Finset.mem_univ e₀))
    · intro a _ ha; simp [ha, ha.symm, _root_.zero_apply]
    · intro hd; exact False.elim (hd (Finset.mem_univ d₀))
  rw [htr_f]
  have hrhs :
      (∑ d' : Fin 3, ∑ e' : Fin 3,
        mulSmoothCLM (unifTfOutWeight k b a₂ d₂ d' e') r
          ((if d' = d₀ ∧ e' = e₀ then ContinuousLinearMap.id ℝ (SphereH r) else 0)
            (smoothToSphereH r f))) =
      smoothToSphereH r (unifTfOutWeight k b a₂ d₂ d₀ e₀ * f) := by
    rw [Finset.sum_eq_single d₀]
    · rw [Finset.sum_eq_single e₀]
      · simp [mulSmoothCLM_smooth]
      · intro e' _ he'; simp [he', he'.symm, _root_.zero_apply]
      · intro he; exact False.elim (he (Finset.mem_univ e₀))
    · intro d' _ hd'; simp [hd', hd'.symm, _root_.zero_apply]
    · intro hd; exact False.elim (hd (Finset.mem_univ d₀))
  rw [hrhs]
  have hlhs :
      (∑ d : Fin 3, ∑ e : Fin 3,
        mulSmoothCLM ((thetaConfSmooth b) ^ k * thetaPushMatSmooth b a₂ d * thetaPushMatSmooth b d₂ e) r
          ((if d = d₀ ∧ e = e₀ then ContinuousLinearMap.id ℝ (SphereH r) else 0) (smoothToSphereH r f) -
           (1 / 2 : ℝ) • mulSmoothCLM (kerrHorMetricSym2Smooth b d e) r
            (smoothToSphereH r (kerrHorTraceCoeffSmooth b d₀ e₀ * f)))) =
      smoothToSphereH r
        (∑ d : Fin 3, ∑ e : Fin 3,
          ((thetaConfSmooth b) ^ k * thetaPushMatSmooth b a₂ d * thetaPushMatSmooth b d₂ e) *
            ((if d = d₀ ∧ e = e₀ then f else 0) -
             (1 / 2 : ℝ) • (kerrHorMetricSym2Smooth b d e * (kerrHorTraceCoeffSmooth b d₀ e₀ * f)))) := by
    change _ = smoothToSphereHLM r _
    rw [map_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hde : d = d₀ ∧ e = e₀
    · simp only [hde, and_self, ↓reduceIte, ContinuousLinearMap.id_apply, mulSmoothCLM_smooth,
        ← smoothToSphereH_smul, ← smoothToSphereH_sub]; rfl
    · simp only [hde, ↓reduceIte, _root_.zero_apply, mulSmoothCLM_smooth,
        ← smoothToSphereH_smul, ← smoothToSphereH_zero r, ← smoothToSphereH_sub]; rfl
  rw [hlhs]
  congr 1
  ext ch p
  unfold unifTfOutWeight
  fin_cases d₀ <;> fin_cases e₀ <;>
    (simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
      SmoothSphereFn.smul_chart, SmoothSphereFn.zero_chart]
     ring)

lemma sum_unifTfOutWeight_killingChartOfPlanar (k : ℕ) (b : ℝ) (c : Bool)
    (F22 F23 F33 : Pt2 → ℝ) (a₂ d₂ : Fin 3) (p : Pt2) :
    (∑ d' : Fin 3, ∑ e' : Fin 3,
      (unifTfOutWeight k b a₂ d₂ d' e').chart c p *
        killingChartOfPlanar c F22 F23 F33 d' e' p) =
    let K11 := dThetaFwdInv11 b p
    let K12 := dThetaFwdInv12 b p
    let K22 := dThetaFwdInv22 b p
    let P0 := K11 ^ 2 * F22 p + 2 * K11 * K12 * F23 p + K12 ^ 2 * F33 p
    let P1 := K11 * K12 * F22 p + (K11 * K22 + K12 ^ 2) * F23 p + K12 * K22 * F33 p
    let P2 := K12 ^ 2 * F22 p + 2 * K12 * K22 * F23 p + K22 ^ 2 * F33 p
    (thetaConfFactor b p) ^ k *
      killingChartOfPlanar c
        (fun _ => (1 / 2 : ℝ) * (P0 - P2))
        (fun _ => P1)
        (fun _ => -(1 / 2 : ℝ) * (P0 - P2)) a₂ d₂ (thetaFwd b p) := by
  have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
  have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
  have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
  obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
  have hpush_F := sum_thetaPushMat_killingChartOfPlanar b c F22 F23 F33 a₂ d₂ p
  have hpush_G := sum_thetaPushMat_killingChartOfPlanar b c
    (unitKerrHorG22 b) (unitKerrHorG23 b) (unitKerrHorG33 b) a₂ d₂ p
  have htr_F := kerrHorTrace_killingChartOfPlanar b c F22 F23 F33 p
  have hmetric_eq : ∀ d e : Fin 3,
      (kerrHorMetricSym2Smooth b d e).chart c p =
        killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b) (unitKerrHorG33 b) d e p :=
    fun _ _ => rfl
  have hpow_chart := thetaConfSmooth_pow_chart b k c p
  have hpush_c : ∀ i j : Fin 3, (thetaPushMatSmooth b i j).chart c p = thetaPushMatChart b i j c p :=
    fun _ _ => rfl
  have htr_c : ∀ i j : Fin 3, (kerrHorTraceCoeffSmooth b i j).chart c p = kerrHorTraceCoeffChart b i j c p :=
    fun _ _ => rfl
  have hsplit :
      (∑ d' : Fin 3, ∑ e' : Fin 3,
        (unifTfOutWeight k b a₂ d₂ d' e').chart c p *
          killingChartOfPlanar c F22 F23 F33 d' e' p) =
      (thetaConfFactor b p) ^ k *
        ((∑ d' : Fin 3, ∑ e' : Fin 3,
            thetaPushMatChart b a₂ d' c p * thetaPushMatChart b d₂ e' c p *
              killingChartOfPlanar c F22 F23 F33 d' e' p) -
         (1 / 2 : ℝ) *
          (∑ d' : Fin 3, ∑ e' : Fin 3,
            kerrHorTraceCoeffChart b d' e' c p *
              killingChartOfPlanar c F22 F23 F33 d' e' p) *
          (∑ d : Fin 3, ∑ e : Fin 3,
            thetaPushMatChart b a₂ d c p * thetaPushMatChart b d₂ e c p *
              killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b)
                (unitKerrHorG33 b) d e p)) := by
    unfold unifTfOutWeight
    simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.sum_chart, hpow_chart, hmetric_eq, hpush_c, htr_c]
    simp only [Fin.sum_univ_three]; ring
  rw [hsplit, hpush_F, htr_F, hpush_G]
  dsimp only
  have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
    div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
  unfold killingChartOfPlanar unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
  rw [hg22, hg23, hg33, hgdet]
  unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
  field_simp [hΦ, h1q, hγq, hdet]
  unfold dThetaFwdDet; ring

/-- Smooth `p`-space input weight of `unifPullSym2CLM ∘ roundTanTracefreeCLM ∘ single_{a₁, d₁} ∘ Θ_{b,*}`. -/
def unifPullTfInWeight (b : ℝ) (d e a₁ d₁ : Fin 3) : SmoothSphereFn :=
  thetaConfInvSmooth b *
    ∑ a : Fin 3, ∑ m : Fin 3,
      thetaPullMatSmooth b d a * thetaPullMatSmooth b e m *
        thetaPullSmooth b (roundTanTracefreeWeight a m a₁ d₁)

lemma proj_unifPull_roundTanTracefree_single_push (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (d e a₁ d₁ : Fin 3) :
    (projKillingMatCLM s d e).comp
      ((unifPullSym2CLM b hb s).comp
        ((roundTanTracefreeCLM s).comp
          ((singleSym2KillingCLM s a₁ d₁).comp (thetaPushforwardCLM b hb s)))) =
    mulSmoothCLM (unifPullTfInWeight b d e a₁ d₁) s := by
  apply clm_eq_of_smoothToSphereH_eq; intro f
  have hsingle : ∀ a m : Fin 3,
      (roundTanTracefreeCLM s
        (singleSym2KillingCLM s a₁ d₁
          (thetaPushforwardCLM b hb s (smoothToSphereH s f)))) a m =
      mulSmoothCLM (roundTanTracefreeWeight a m a₁ d₁) s
        (thetaPushforwardCLM b hb s (smoothToSphereH s f)) := by
    intro a m
    simp only [roundTanTracefreeCLM, singleSym2KillingCLM, mkSym2KillingCLM_apply,
      _root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single d₁]
      · simp
      · intro m' _ hm'; simp [hm', hm'.symm, _root_.zero_apply]
      · intro hd; exact False.elim (hd (Finset.mem_univ d₁))
    · intro a' _ ha'; simp [ha', ha'.symm, _root_.zero_apply]
    · intro ha; exact False.elim (ha (Finset.mem_univ a₁))
  simp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, unifPullSym2CLM,
    mkSym2KillingCLM_apply, _root_.sum_apply, hsingle]
  have hpull : ∀ a m : Fin 3,
      thetaPullbackCLM b hb s
        (mulSmoothCLM (roundTanTracefreeWeight a m a₁ d₁) s
          (thetaPushforwardCLM b hb s (smoothToSphereH s f))) =
      smoothToSphereH s (thetaPullSmooth b (roundTanTracefreeWeight a m a₁ d₁) * f) := by
    intro a m
    have e := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_mulSmoothCLM_comp_thetaPushforwardCLM b hb
        (roundTanTracefreeWeight a m a₁ d₁) s)) (smoothToSphereH s f)
    simpa [mulSmoothCLM_smooth] using e
  simp_rw [hpull, mulSmoothCLM_smooth]
  simp only [Fin.sum_univ_three, ← smoothToSphereH_add]
  congr 1; ext ch p
  unfold unifPullTfInWeight
  simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart,
    Fin.sum_univ_three]
  ring

lemma unifPullTfInWeight_chart_eq (b : ℝ) (c : Bool) (d e a₁ d₁ : Fin 3) (p : Pt2) :
    (unifPullTfInWeight b d e a₁ d₁).chart c p =
    let q := thetaFwd b p
    let J11 := dThetaFwd11 b p
    let J12 := dThetaFwd12 b p
    let J22 := dThetaFwd22 b p
    let W22 := slotTf22 c a₁ d₁ q
    let W23 := slotTf23 c a₁ d₁ q
    killingChartOfPlanar c
      (fun _ => (thetaConfFactor b p)⁻¹ * (J11 ^ 2 * W22 + 2 * J11 * J12 * W23 - J12 ^ 2 * W22))
      (fun _ => (thetaConfFactor b p)⁻¹ * (J11 * J12 * W22 + (J11 * J22 + J12 ^ 2) * W23 - J12 * J22 * W22))
      (fun _ => (thetaConfFactor b p)⁻¹ * (J12 ^ 2 * W22 + 2 * J12 * J22 * W23 - J22 ^ 2 * W22))
      d e p := by
  have hinv_chart : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
  have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart c p = thetaPullMatChart b i j c p :=
    fun _ _ => rfl
  unfold unifPullTfInWeight
  simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.sum_chart, thetaPullSmooth_chart,
    roundTanTracefreeWeight_chart_eq, hinv_chart, hpull_c]
  rw [sum_thetaPullMat_killingChartOfPlanar]
  unfold killingChartOfPlanar
  dsimp only; ring

lemma sum_slotPlanar_unifPullTfInWeight (b : ℝ) (c : Bool) (a₁ d₁ : Fin 3) (p : Pt2) :
    let q := thetaFwd b p
    let J11 := dThetaFwd11 b p
    let J12 := dThetaFwd12 b p
    let J22 := dThetaFwd22 b p
    let W22 := slotTf22 c a₁ d₁ q
    let W23 := slotTf23 c a₁ d₁ q
    (∑ d : Fin 3, ∑ e : Fin 3,
      slotPlanar22 c d e p * (unifPullTfInWeight b d e a₁ d₁).chart c p) =
      (thetaConfFactor b p)⁻¹ * (J11 ^ 2 * W22 + 2 * J11 * J12 * W23 - J12 ^ 2 * W22) ∧
    (∑ d : Fin 3, ∑ e : Fin 3,
      slotPlanar23 c d e p * (unifPullTfInWeight b d e a₁ d₁).chart c p) =
      (thetaConfFactor b p)⁻¹ * (J11 * J12 * W22 + (J11 * J22 + J12 ^ 2) * W23 - J12 * J22 * W22) ∧
    (∑ d : Fin 3, ∑ e : Fin 3,
      slotPlanar33 c d e p * (unifPullTfInWeight b d e a₁ d₁).chart c p) =
      (thetaConfFactor b p)⁻¹ * (J12 ^ 2 * W22 + 2 * J12 * J22 * W23 - J22 ^ 2 * W22) := by
  let q := thetaFwd b p
  let J11 := dThetaFwd11 b p
  let J12 := dThetaFwd12 b p
  let J22 := dThetaFwd22 b p
  let W22 := slotTf22 c a₁ d₁ q
  let W23 := slotTf23 c a₁ d₁ q
  let H22 : Pt2 → ℝ := fun _ => (thetaConfFactor b p)⁻¹ * (J11 ^ 2 * W22 + 2 * J11 * J12 * W23 - J12 ^ 2 * W22)
  let H23 : Pt2 → ℝ := fun _ => (thetaConfFactor b p)⁻¹ * (J11 * J12 * W22 + (J11 * J22 + J12 ^ 2) * W23 - J12 * J22 * W22)
  let H33 : Pt2 → ℝ := fun _ => (thetaConfFactor b p)⁻¹ * (J12 ^ 2 * W22 + 2 * J12 * J22 * W23 - J22 ^ 2 * W22)
  obtain ⟨e0, e1, e2⟩ := planarOfKilling_killingChartOfPlanar c H22 H23 H33 p
  simp_rw [unifPullTfInWeight_chart_eq]
  refine ⟨?_, ?_, ?_⟩
  · convert e0 using 1; unfold planar22OfKilling slotPlanar22; simp only [Fin.sum_univ_three]; ring
  · convert e1 using 1; unfold planar23OfKilling slotPlanar23; simp only [Fin.sum_univ_three]; ring
  · convert e2 using 1; unfold planar33OfKilling slotPlanar33; simp only [Fin.sum_univ_three]; ring

/-- **Block (4)**: `+1` Sobolev smoothing of `unifPushTraceCLM ∘ kerrF2OmegaCLM ∘ (2 • unifPullScalarCLM)`
against `(-4 : ℝ) • sphereLapH`. -/
theorem factorsThroughSphereIncl_unifTrace_kerrF2Omega_sub (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSphereIncl r
      ((unifPushTraceCLM b hb r).comp
        ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2))) -
       (-4 : ℝ) • sphereLapH r) := by
  apply factorsThroughSphereIncl_of_thetaConj b hb r
  let B_in : SmoothSphereFn := -(thetaConfInvSmooth b * thetaConfInvSmooth b)
  have hkerr_eq :
      (thetaPullbackCLM b hb r).comp
        (((unifPushTraceCLM b hb r).comp
          ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)))).comp
          (thetaPushforwardCLM b hb (r + 2))) =
      ∑ a₂ : Fin 3, ∑ d₂ : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b a₂ d₂) r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb a₂ d₂)
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1)
            dirs2 dirs2_length_le).comp (mulSmoothCLM B_in (r + 2))) := by
    have hin : ∀ u : SphereH (r + 2),
        ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)) (thetaPushforwardCLM b hb (r + 2) u) =
        mulSmoothCLM B_in (r + 2) u := fun u =>
      congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
        (L₁ := ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)).comp (thetaPushforwardCLM b hb (r + 2)))
        (L₂ := mulSmoothCLM B_in (r + 2)) fun f => by
          have hc := congrFun (congrArg DFunLike.coe
            (thetaPullbackCLM_comp_thetaPushforwardCLM b hb (r + 2))) (smoothToSphereH (r + 2) f)
          dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
          simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, unifPullScalarCLM, hc,
            mulSmoothCLM_smooth, smul_smul, ← smoothToSphereH_smul]
          congr 1; ext ch p
          simp only [B_in, SmoothSphereFn.smul_chart, SmoothSphereFn.neg_chart, SmoothSphereFn.mul_chart]
          ring)) u
    have hout : (thetaPullbackCLM b hb r).comp (unifPushTraceCLM b hb r) =
        ∑ a₂ : Fin 3, ∑ d₂ : Fin 3,
          (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b a₂ d₂) r).comp
            (projKillingMatCLM r a₂ d₂) := by
      apply clm_eq_of_singleSym2KillingCLM_eq; intro a₀ d₀
      apply clm_eq_of_smoothToSphereH_eq; intro f
      have hc := congrFun (congrArg DFunLike.coe
        (thetaPullbackCLM_comp_thetaPushforwardCLM b hb r))
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3) r
          (kerrHorTraceCLM b r (singleSym2KillingCLM r a₀ d₀ (smoothToSphereH r f))))
      dsimp [unifPushTraceCLM] at hc ⊢
      rw [hc]
      simp only [kerrHorTraceCLM, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply, singleSym2KillingCLM, mkSym2KillingCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h : a₂ = a₀ ∧ d₂ = d₀
      · simp [h, mulSmoothCLM_smooth, mul_assoc]
      · simp [h, _root_.zero_apply]
    ext u
    have e2 := congrFun (congrArg DFunLike.coe hout)
      (kerrF2OmegaCLM b hb r (mulSmoothCLM B_in (r + 2) u))
    dsimp only [ContinuousLinearMap.comp_apply] at e2 ⊢
    rw [hin u, e2]
    simp [kerrF2OmegaCLM]
  have hround_eq :
      (thetaPullbackCLM b hb r).comp
        (((-4 : ℝ) • sphereLapH r).comp (thetaPushforwardCLM b hb (r + 2))) =
      ∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((-4 : ℝ) • (1 : SmoothSphereFn)) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp
            (thetaPushforwardCLM b hb (r + 2))) := by
    have hlap : (-4 : ℝ) • sphereLapH r =
        ∑ m : Fin 3, (mulSmoothCLM ((-4 : ℝ) • (1 : SmoothSphereFn)) r).comp
          ((killLH m r).comp (killLH m (r + 1))) := by
      apply clm_eq_of_smoothToSphereH_eq; intro f
      simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        sphereLapH_smooth, killLH_smooth, mulSmoothCLM_smooth, ← smoothToSphereH_smul]
      simp only [Fin.sum_univ_three, ← smoothToSphereH_add]
      congr 1; ext ch p
      simp only [sphereLap_apply, SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
        Fin.sum_univ_three]; ring
    rw [hlap]; ext u; simp [map_sum]
  have hsub_eq :
      (thetaPullbackCLM b hb r).comp
        (((unifPushTraceCLM b hb r).comp
          ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2))) -
         (-4 : ℝ) • sphereLapH r).comp (thetaPushforwardCLM b hb (r + 2))) =
      (thetaPullbackCLM b hb r).comp
        (((unifPushTraceCLM b hb r).comp
          ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)))).comp
          (thetaPushforwardCLM b hb (r + 2))) -
      (thetaPullbackCLM b hb r).comp
        (((-4 : ℝ) • sphereLapH r).comp (thetaPushforwardCLM b hb (r + 2))) := by
    ext u; simp
  rw [hsub_eq, hkerr_eq, hround_eq]
  let CK : Fin 3 × Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun x c l p =>
    (((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b x.1 x.2).chart c p *
      B_in.chart c p) * kerrF2OmegaCoeff b hb x.1 x.2 c l p
  have hCK : ∀ x c l, ContDiffOn ℝ smoothOrder (CK x c l) (stereoDisk2 4) := fun x c l =>
    ((((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b x.1 x.2).smooth c).contDiffOn.mul
      (B_in.smooth c).contDiffOn).mul (((contDiffOn_kerrSlotCoeffs b hb).2.1 x.1 x.2 c l).1)
  let CR : Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun m =>
    so3SecondOrderCoeff (roundConjKill2Weight b ((-4 : ℝ) • (1 : SmoothSphereFn)) m m)
  have hCR : ∀ m c l, ContDiffOn ℝ smoothOrder (CR m c l) (stereoDisk2 4) := fun m c l =>
    (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hk_red : FactorsThroughSphereIncl r
      ((∑ a₂ : Fin 3, ∑ d₂ : Fin 3,
        (mulSmoothCLM ((thetaConfSmooth b) ^ 3 * kerrHorTraceCoeffSmooth b a₂ d₂) r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb a₂ d₂)
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1)
            dirs2 dirs2_length_le).comp (mulSmoothCLM B_in (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Fin 3 × Fin 3, CK x c l p)
        (fun c l => ContDiffOn.sum fun x _ => hCK x c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CK hCK dirs2 dirs2_length_le,
        Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun a₂ _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun d₂ _ =>
        factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul 2 6 r _ B_in
          (kerrF2OmegaCoeff b hb a₂ d₂) _ dirs2 dirs2_length_le
  have hr_red : FactorsThroughSphereIncl r
      ((∑ m : Fin 3,
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((-4 : ℝ) • (1 : SmoothSphereFn)) r).comp
            ((killLH m r).comp (killLH m (r + 1)))).comp
            (thetaPushforwardCLM b hb (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ m : Fin 3, CR m c l p)
        (fun c l => ContDiffOn.sum fun m _ => hCR m c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CR hCR dirs2 dirs2_length_le,
        ← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ =>
      factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ m m r
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      (∑ x : Fin 3 × Fin 3, CK x c l p) = (∑ m : Fin 3, CR m c l p) := by
    intro l hl c p hp
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    obtain ⟨hXX_q, hXY_q, hYY_q⟩ := sum_killVec_orthog c (thetaFwd b p)
    obtain ⟨eO0, eO1, eO2⟩ :=
      (kerrStage12_pointwise_top_eval b hb c hp l hl).1 (S := fun _ => 1) contDiff_const
    have h1_mul : (fun q : Pt2 => (1 : ℝ) * taylorMon2 l p q) = taylorMon2 l p := by ext q; ring
    simp only [h1_mul, one_mul] at eO0 eO1 eO2
    have hpow3 := thetaConfSmooth_pow_chart b 3 c p
    have hBin_c : B_in.chart c p = -((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹) := rfl
    have hCK_sum :
        (∑ x : Fin 3 × Fin 3, CK x c l p) =
        -(thetaConfFactor b p) *
          (∑ a₂ : Fin 3, ∑ d₂ : Fin 3,
            kerrHorTraceCoeffChart b a₂ d₂ c p *
              killingChartOfPlanar c (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 0)
                (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 1)
                (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 2) a₂ d₂ p) := by
      rw [Fintype.sum_prod_type]
      dsimp only [CK, kerrF2OmegaCoeff]
      have htr_c : ∀ i j : Fin 3, (kerrHorTraceCoeffSmooth b i j).chart c p = kerrHorTraceCoeffChart b i j c p :=
        fun _ _ => rfl
      simp only [SmoothSphereFn.mul_chart, hpow3, hBin_c, htr_c]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
      field_simp [hΦ]
    rw [hCK_sum, kerrHorTrace_killingChartOfPlanar, eO0, eO1, eO2]
    simp_rw [show ∀ m : Fin 3, CR m c l p = _ from
      fun m => so3SecondOrderCoeff_roundConjKill2Weight_top b _ m m c l hl p]
    have hCR_sum :
        (∑ m : Fin 3,
          ((-4 : ℝ) • (1 : SmoothSphereFn)).chart c (thetaFwd b p) *
            killingChartOfPlanar c (fun _ => roundConjQXX b l p)
              (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m m (thetaFwd b p)) =
        (-4 : ℝ) * ((1 + normSq2 (thetaFwd b p)) ^ 2 / 4) *
          (roundConjQXX b l p + roundConjQYY b l p) := by
      unfold killingChartOfPlanar
      simp only [Fin.sum_univ_three, SmoothSphereFn.smul_chart, SmoothSphereFn.one_chart]
        at hXX_q hXY_q hYY_q ⊢
      linear_combination
        (-4 : ℝ) * roundConjQXX b l p * hXX_q +
        (-8 : ℝ) * roundConjQXY b l p * hXY_q +
        (-4 : ℝ) * roundConjQYY b l p * hYY_q
    rw [hCR_sum]
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33 roundConjQXX roundConjQYY
    rw [hg22, hg23, hg33, hgdet]
    unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22
    dsimp only
    field_simp [hΦ, h1q, hγq, hdet]
    ring
  have hmid := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => ∑ x : Fin 3 × Fin 3, CK x c l p)
    (fun c l p => ∑ m : Fin 3, CR m c l p)
    (fun c l => ContDiffOn.sum fun x _ => hCK x c l)
    (fun c l => ContDiffOn.sum fun m _ => hCR m c l)
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  have halg : ∀ (X X' Y Y' : SphereH (r + 2) →L[ℝ] SphereH r),
      X - Y = (X - X') + (X' - Y') - (Y - Y') := fun _ _ _ _ => by abel
  rw [halg _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Fin 3 × Fin 3, CK x c l p) _ dirs2 dirs2_length_le)
      _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ m : Fin 3, CR m c l p) _ dirs2 dirs2_length_le)]
  exact (hk_red.add hmid).sub hr_red

/-- Helper reducing `(Θ_b^* ∘ tracefreeHessLH a₂ d₂ r ∘ Θ_{b,*})` to an `extendChartDiffOpCLM`
whose top-order `dirs2` (`l ∈ {3, 4, 5}`) coefficient is
`killingChartOfPlanar c ((1/2)(Q_{XX} - Q_{YY})) Q_{XY} (-(1/2)(Q_{XX} - Q_{YY})) a₂ d₂ (Θ_b p)`. -/
private lemma exists_extendChartDiffOp_thetaConj_tracefreeHessLH (b : ℝ) (hb : |b| < 1)
    (a₂ d₂ : Fin 3) (r : ℕ) :
    ∃ (CH : Bool → Fin 6 → Pt2 → ℝ)
      (hCH : ∀ c l, ContDiffOn ℝ smoothOrder (CH c l) (stereoDisk2 4)),
      FactorsThroughSphereIncl r
        ((thetaPullbackCLM b hb r).comp
          ((tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
         extendChartDiffOpCLM 2 6 r CH hCH dirs2 dirs2_length_le) ∧
      ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool) (p : Pt2),
        CH c l p =
          killingChartOfPlanar c
            (fun _ => (1 / 2 : ℝ) * (roundConjQXX b l p - roundConjQYY b l p))
            (fun _ => roundConjQXY b l p)
            (fun _ => -(1 / 2 : ℝ) * (roundConjQXX b l p - roundConjQYY b l p))
            a₂ d₂ (thetaFwd b p) := by
  let C1 := so3SecondOrderCoeff (roundConjKill2Weight b ((1 / 2 : ℝ) • (1 : SmoothSphereFn)) a₂ d₂)
  let C2 := so3SecondOrderCoeff (roundConjKill2Weight b ((1 / 2 : ℝ) • (1 : SmoothSphereFn)) d₂ a₂)
  let C3 : Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun m =>
    so3SecondOrderCoeff (roundConjKill2Weight b (-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂) m m)
  let CH : Bool → Fin 6 → Pt2 → ℝ := fun c l p => C1 c l p + C2 c l p + ∑ m : Fin 3, C3 m c l p
  have hC1 : ∀ c l, ContDiffOn ℝ smoothOrder (C1 c l) (stereoDisk2 4) :=
    fun c l => (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hC2 : ∀ c l, ContDiffOn ℝ smoothOrder (C2 c l) (stereoDisk2 4) :=
    fun c l => (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hC3 : ∀ m c l, ContDiffOn ℝ smoothOrder (C3 m c l) (stereoDisk2 4) :=
    fun m c l => (contDiff_so3SecondOrderCoeff _ c l).contDiffOn
  have hCH : ∀ c l, ContDiffOn ℝ smoothOrder (CH c l) (stereoDisk2 4) :=
    fun c l => ((hC1 c l).add (hC2 c l)).add (ContDiffOn.sum fun m _ => hC3 m c l)
  refine ⟨CH, hCH, ?_, ?_⟩
  · have hgrad_low : ∀ (x y : Fin 3),
        FactorsThroughSphereIncl r
          ((thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM (SmoothSphereFn.sphereOmega x) r).comp
              ((tangentialGradLH y r).comp (sphereIncl (r + 2) (r + 1) (by omega)))).comp
              (thetaPushforwardCLM b hb (r + 2)))) := by
      intro x y
      have h0 : FactorsThroughSphereIncl r
          ((tangentialGradLH y r).comp (sphereIncl (r + 2) (r + 1) (by omega))) :=
        ⟨tangentialGradLH y (r + 1), by
          rw [tangentialGradLH_comp_sphereIncl y (r + 1) r (by omega)]⟩
      have h1 := (h0.comp_left_of_comm
        (mulSmoothCLM_comp_sphereIncl (SmoothSphereFn.sphereOmega x) (r + 1) r (by omega))).comp_right
        (thetaPushforwardCLM b hb (r + 2))
      exact h1.comp_left_of_comm (thetaPullbackCLM_comp_sphereIncl b hb (r + 1) r (by omega))
    have hsplit :
        (thetaPullbackCLM b hb r).comp
          ((tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) =
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((1 / 2 : ℝ) • (1 : SmoothSphereFn)) r).comp
            ((killLH a₂ r).comp (killLH d₂ (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2))) +
        (thetaPullbackCLM b hb r).comp
          (((mulSmoothCLM ((1 / 2 : ℝ) • (1 : SmoothSphereFn)) r).comp
            ((killLH d₂ r).comp (killLH a₂ (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2))) +
        (∑ m : Fin 3,
          (thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM (-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂) r).comp
              ((killLH m r).comp (killLH m (r + 1)))).comp (thetaPushforwardCLM b hb (r + 2)))) +
        (1 / 2 : ℝ) •
          ((thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM (SmoothSphereFn.sphereOmega a₂) r).comp
              ((tangentialGradLH d₂ r).comp (sphereIncl (r + 2) (r + 1) (by omega)))).comp
              (thetaPushforwardCLM b hb (r + 2))) +
           (thetaPullbackCLM b hb r).comp
            (((mulSmoothCLM (SmoothSphereFn.sphereOmega d₂) r).comp
              ((tangentialGradLH a₂ r).comp (sphereIncl (r + 2) (r + 1) (by omega)))).comp
              (thetaPushforwardCLM b hb (r + 2)))) := by
      have hhess : tracefreeHessLH a₂ d₂ r =
          (mulSmoothCLM ((1 / 2 : ℝ) • (1 : SmoothSphereFn)) r).comp
            ((killLH a₂ r).comp (killLH d₂ (r + 1))) +
          (mulSmoothCLM ((1 / 2 : ℝ) • (1 : SmoothSphereFn)) r).comp
            ((killLH d₂ r).comp (killLH a₂ (r + 1))) +
          (∑ m : Fin 3,
            (mulSmoothCLM (-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂) r).comp
              ((killLH m r).comp (killLH m (r + 1)))) +
          (1 / 2 : ℝ) •
            ((mulSmoothCLM (SmoothSphereFn.sphereOmega a₂) r).comp
              ((tangentialGradLH d₂ r).comp (sphereIncl (r + 2) (r + 1) (by omega))) +
             (mulSmoothCLM (SmoothSphereFn.sphereOmega d₂) r).comp
              ((tangentialGradLH a₂ r).comp (sphereIncl (r + 2) (r + 1) (by omega)))) := by
        apply clm_eq_of_smoothToSphereH_eq; intro f
        simp only [tracefreeHessLH, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
          _root_.sum_apply, ContinuousLinearMap.comp_apply, sphereIncl_smooth, sphereLapH_smooth,
          tangentialGradLH_smooth, killLH_smooth, mulSmoothCLM_smooth,
          ← smoothToSphereH_add, ← smoothToSphereH_sub, ← smoothToSphereH_smul]
        have hsum_sm : (∑ m : Fin 3, smoothToSphereH r
            ((-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂) * killL m (killL m f))) =
            smoothToSphereH r (∑ m : Fin 3,
              ((-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂) * killL m (killL m f))) := by
          simp only [Fin.sum_univ_three, smoothToSphereH_add]
        rw [hsum_sm, ← smoothToSphereH_add, ← smoothToSphereH_add]
        congr 1; ext ch p
        unfold sphereTanProjSmooth
        simp [sphereLap, SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart,
          SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart,
          SmoothSphereFn.one_chart, Fin.sum_univ_three]; ring
      rw [hhess]; ext u; simp [map_sum]
    have hext_eq :
        extendChartDiffOpCLM 2 6 r CH hCH dirs2 dirs2_length_le =
        extendChartDiffOpCLM 2 6 r C1 hC1 dirs2 dirs2_length_le +
          extendChartDiffOpCLM 2 6 r C2 hC2 dirs2 dirs2_length_le +
          ∑ m : Fin 3, extendChartDiffOpCLM 2 6 r (C3 m) (hC3 m) dirs2 dirs2_length_le := by
      rw [extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r C3 hC3 dirs2 dirs2_length_le,
          extendChartDiffOpCLM_add, extendChartDiffOpCLM_add]
    rw [hsplit, hext_eq]
    have halg : ∀ (A₁ A₂ A₃ A₄ B₁ B₂ B₃ : SphereH (r + 2) →L[ℝ] SphereH r),
        (A₁ + A₂ + A₃ + A₄) - (B₁ + B₂ + B₃) =
          (A₁ - B₁) + (A₂ - B₂) + (A₃ - B₃) + A₄ := fun _ _ _ _ _ _ _ => by abel
    rw [halg, ← Finset.sum_sub_distrib]
    exact (((factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ a₂ d₂ r).add
      (factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ d₂ a₂ r)).add
      (FactorsThroughSphereIncl.finset_sum Finset.univ fun m _ =>
        factorsThroughSphereIncl_thetaConj_mul_kill2_sub b hb _ m m r)).add
      (((hgrad_low a₂ d₂).add (hgrad_low d₂ a₂)).smul (1 / 2 : ℝ))
  · intro l hl c p
    let q := thetaFwd b p
    have h1q : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
    obtain ⟨hXX_q, hXY_q, hYY_q⟩ := sum_killVec_orthog c q
    dsimp only [CH, C1, C2, C3]
    rw [so3SecondOrderCoeff_roundConjKill2Weight_top b _ a₂ d₂ c l hl p,
        so3SecondOrderCoeff_roundConjKill2Weight_top b _ d₂ a₂ c l hl p]
    simp_rw [so3SecondOrderCoeff_roundConjKill2Weight_top b _ _ _ c l hl p]
    have hsum_m :
        (∑ m : Fin 3,
          (-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂).chart c q *
            killingChartOfPlanar c (fun _ => roundConjQXX b l p)
              (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m m q) =
        -(1 / 2 : ℝ) * (sphereTanProjSmooth a₂ d₂).chart c q *
          ((1 + normSq2 q) ^ 2 / 4) * (roundConjQXX b l p + roundConjQYY b l p) := by
      unfold killingChartOfPlanar
      simp only [Fin.sum_univ_three, SmoothSphereFn.smul_chart, SmoothSphereFn.neg_chart]
        at hXX_q hXY_q hYY_q ⊢
      linear_combination
        -(1 / 2 : ℝ) * (sphereTanProjSmooth a₂ d₂).chart c q * roundConjQXX b l p * hXX_q -
        (sphereTanProjSmooth a₂ d₂).chart c q * roundConjQXY b l p * hXY_q -
        (1 / 2 : ℝ) * (sphereTanProjSmooth a₂ d₂).chart c q * roundConjQYY b l p * hYY_q
    change _ + _ + (∑ m : Fin 3, (-(1 / 2 : ℝ) • sphereTanProjSmooth a₂ d₂).chart c q *
      killingChartOfPlanar c (fun _ => roundConjQXX b l p)
        (fun _ => roundConjQXY b l p) (fun _ => roundConjQYY b l p) m m q) = _
    rw [hsum_m, sphereTanProjSmooth_chart]
    unfold killingChartOfPlanar
    simp only [SmoothSphereFn.smul_chart, SmoothSphereFn.one_chart]
    dsimp only [q] at h1q ⊢
    field_simp [h1q]; ring

/-- **Block (3)**: `+1` Sobolev smoothing of
`unifPushWeightedTracefreeCLM 2 ∘ kerrF2OmegaCLM ∘ (2 • unifPullScalarCLM)`
against `(-4 : ℝ) • tracefreeHessSym2H`. -/
theorem factorsThroughSym2KillingIncl_unifTf_kerrF2Omega_sub (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r
      ((unifPushWeightedTracefreeCLM 2 b hb r).comp
        ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2))) -
       (-4 : ℝ) • tracefreeHessSym2H r) := by
  have heq :
      (unifPushWeightedTracefreeCLM 2 b hb r).comp
        ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2))) -
       (-4 : ℝ) • tracefreeHessSym2H r =
      mkSym2KillingCLM fun a₂ d₂ =>
        (projKillingMatCLM r a₂ d₂).comp
          ((unifPushWeightedTracefreeCLM 2 b hb r).comp
            ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)))) -
        (-4 : ℝ) • tracefreeHessLH a₂ d₂ r := by
    ext u a₂ d₂; rfl
  rw [heq]
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ => ?_
  apply factorsThroughSphereIncl_of_thetaConj b hb r
  let B_in : SmoothSphereFn := -(thetaConfInvSmooth b * thetaConfInvSmooth b)
  obtain ⟨CH, hCH, hCH_red, hCH_top⟩ :=
    exists_extendChartDiffOp_thetaConj_tracefreeHessLH b hb a₂ d₂ r
  have hin : ∀ u : SphereH (r + 2),
      ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)) (thetaPushforwardCLM b hb (r + 2) u) =
      mulSmoothCLM B_in (r + 2) u := fun u =>
    congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)).comp (thetaPushforwardCLM b hb (r + 2)))
      (L₂ := mulSmoothCLM B_in (r + 2)) fun f => by
        have hc := congrFun (congrArg DFunLike.coe
          (thetaPullbackCLM_comp_thetaPushforwardCLM b hb (r + 2))) (smoothToSphereH (r + 2) f)
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
        simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, unifPullScalarCLM, hc,
          mulSmoothCLM_smooth, smul_smul, ← smoothToSphereH_smul]
        congr 1; ext ch p
        simp only [B_in, SmoothSphereFn.smul_chart, SmoothSphereFn.neg_chart, SmoothSphereFn.mul_chart]
        ring)) u
  have hkerr_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          ((unifPushWeightedTracefreeCLM 2 b hb r).comp
            ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2))))).comp
          (thetaPushforwardCLM b hb (r + 2))) =
      ∑ d' : Fin 3, ∑ e' : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 2 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 d' e' c l).1)
            dirs2 dirs2_length_le).comp (mulSmoothCLM B_in (r + 2))) := by
    have hout := thetaPullback_proj_unifPushWeightedTracefreeCLM 2 b hb r a₂ d₂
    ext u
    have e2 := congrFun (congrArg DFunLike.coe hout)
      (kerrF2OmegaCLM b hb r (mulSmoothCLM B_in (r + 2) u))
    dsimp only [ContinuousLinearMap.comp_apply] at e2 ⊢
    rw [hin u, e2]; simp [kerrF2OmegaCLM]
  let CK : Fin 3 × Fin 3 → Bool → Fin 6 → Pt2 → ℝ := fun x c l p =>
    ((unifTfOutWeight 2 b a₂ d₂ x.1 x.2).chart c p * B_in.chart c p) *
      kerrF2OmegaCoeff b hb x.1 x.2 c l p
  have hCK : ∀ x c l, ContDiffOn ℝ smoothOrder (CK x c l) (stereoDisk2 4) := fun x c l =>
    (((unifTfOutWeight 2 b a₂ d₂ x.1 x.2).smooth c).contDiffOn.mul
      (B_in.smooth c).contDiffOn).mul (((contDiffOn_kerrSlotCoeffs b hb).2.1 x.1 x.2 c l).1)
  have hk_red : FactorsThroughSphereIncl r
      ((∑ d' : Fin 3, ∑ e' : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 2 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 d' e' c l).1)
            dirs2 dirs2_length_le).comp (mulSmoothCLM B_in (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Fin 3 × Fin 3, CK x c l p)
        (fun c l => ContDiffOn.sum fun x _ => hCK x c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CK hCK dirs2 dirs2_length_le,
        Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun d' _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun e' _ =>
        factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul 2 6 r _ B_in
          (kerrF2OmegaCoeff b hb d' e') _ dirs2 dirs2_length_le
  have hr_red : FactorsThroughSphereIncl r
      ((thetaPullbackCLM b hb r).comp
        (((-4 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => (-4 : ℝ) * CH c l p)
        (fun c l => contDiffOn_const.mul (hCH c l)) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_smul 2 6 r (-4 : ℝ) CH hCH dirs2 dirs2_length_le]
    have hsm :
        (thetaPullbackCLM b hb r).comp
          (((-4 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
        (-4 : ℝ) • extendChartDiffOpCLM 2 6 r CH hCH dirs2 dirs2_length_le =
        (-4 : ℝ) • ((thetaPullbackCLM b hb r).comp
          ((tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
          extendChartDiffOpCLM 2 6 r CH hCH dirs2 dirs2_length_le) := by
      ext u; simp [smul_sub]
    rw [hsm]; exact hCH_red.smul (-4 : ℝ)
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      (∑ x : Fin 3 × Fin 3, CK x c l p) = (-4 : ℝ) * CH c l p := by
    intro l hl c p hp
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    obtain ⟨eO0, eO1, eO2⟩ :=
      (kerrStage12_pointwise_top_eval b hb c hp l hl).1 (S := fun _ => 1) contDiff_const
    have h1_mul : (fun q : Pt2 => (1 : ℝ) * taylorMon2 l p q) = taylorMon2 l p := by ext q; ring
    simp only [h1_mul, one_mul] at eO0 eO1 eO2
    have hBin_c : B_in.chart c p = -((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹) := rfl
    have hCK_sum :
        (∑ x : Fin 3 × Fin 3, CK x c l p) =
        -((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹) *
          (∑ d' : Fin 3, ∑ e' : Fin 3,
            (unifTfOutWeight 2 b a₂ d₂ d' e').chart c p *
              killingChartOfPlanar c (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 0)
                (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 1)
                (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 2) d' e' p) := by
      rw [Fintype.sum_prod_type]
      dsimp only [CK, kerrF2OmegaCoeff]
      rw [hBin_c, Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ => by ring
    rw [hCK_sum, sum_unifTfOutWeight_killingChartOfPlanar, eO0, eO1, eO2, hCH_top l hl c p]
    unfold killingChartOfPlanar roundConjQXX roundConjQXY roundConjQYY
    dsimp only
    field_simp [hΦ]
  have hmid := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => ∑ x : Fin 3 × Fin 3, CK x c l p)
    (fun c l p => (-4 : ℝ) * CH c l p)
    (fun c l => ContDiffOn.sum fun x _ => hCK x c l)
    (fun c l => contDiffOn_const.mul (hCH c l))
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  have hsub_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          ((unifPushWeightedTracefreeCLM 2 b hb r).comp
            ((kerrF2OmegaCLM b hb r).comp ((2 : ℝ) • unifPullScalarCLM b hb (r + 2)))) -
         (-4 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) =
      (∑ d' : Fin 3, ∑ e' : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 2 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 d' e' c l).1)
            dirs2 dirs2_length_le).comp (mulSmoothCLM B_in (r + 2)))) -
      (thetaPullbackCLM b hb r).comp
        (((-4 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) := by
    rw [← hkerr_eq]; ext u; simp
  rw [hsub_eq]
  have halg : ∀ (X X' Y Y' : SphereH (r + 2) →L[ℝ] SphereH r),
      X - Y = (X - X') + (X' - Y') - (Y - Y') := fun _ _ _ _ => by abel
  rw [halg _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Fin 3 × Fin 3, CK x c l p) _ dirs2 dirs2_length_le)
      _ (extendChartDiffOpCLM 2 6 r (fun c l p => (-4 : ℝ) * CH c l p) _ dirs2 dirs2_length_le)]
  exact (hk_red.add hmid).sub hr_red

/-- Weighted pullback `W ↦ Φ_b⁻¹ • unifPullSym2CLM W` (`= Φ_b⁻² Θ_b^* W`) reconstructing the
Kerr tracefree part of `kerrKFullCLM` from `unifPushWeightedTracefreeCLM 2`. -/
def unifPullWeightedSym2CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH r →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun d e =>
    (mulSmoothCLM (thetaConfInvSmooth b) r).comp
      ((projKillingMatCLM r d e).comp (unifPullSym2CLM b hb r))

/-- Pure-trace pullback `u ↦ (1/2) Φ_b⁻³ (u ∘ Θ_b) g_ℋ(b)` reconstructing the Kerr pure-trace part
of `kerrKFullCLM` from `unifPushTraceCLM`. -/
def unifPullPureTraceCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    SphereH r →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun d e =>
    (1 / 2 : ℝ) •
      ((mulSmoothCLM (kerrHorMetricSym2Smooth b d e * (thetaConfInvSmooth b) ^ 3) r).comp
        (thetaPullbackCLM b hb r))

lemma unifPullWeightedSym2CLM_comp_sym2KillingIncl (b : ℝ) (hb : |b| < 1)
    (s r : ℕ) (hrs : r ≤ s) :
    (unifPullWeightedSym2CLM b hb r).comp (sym2KillingIncl s r hrs) =
      (sym2KillingIncl s r hrs).comp (unifPullWeightedSym2CLM b hb s) := by
  ext T d e
  unfold unifPullWeightedSym2CLM unifPullSym2CLM
  simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, projKillingMatCLM_apply,
    sym2KillingIncl_apply, _root_.sum_apply]
  have h1 := congrFun (congrArg DFunLike.coe
    (mulSmoothCLM_comp_sphereIncl (thetaConfInvSmooth b) s r hrs))
    (∑ a : Fin 3, ∑ m : Fin 3,
      mulSmoothCLM (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) s
        (thetaPullbackCLM b hb s (T a m)))
  dsimp at h1
  rw [← h1]
  congr 1
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
  have hp := congrFun (congrArg DFunLike.coe (thetaPullbackCLM_comp_sphereIncl b hb s r hrs))
    (T a m)
  have hm := congrFun (congrArg DFunLike.coe (mulSmoothCLM_comp_sphereIncl
    (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) s r hrs))
    (thetaPullbackCLM b hb s (T a m))
  dsimp at hp hm
  rw [hp, hm]

lemma unifPullPureTraceCLM_comp_sphereIncl (b : ℝ) (hb : |b| < 1)
    (s r : ℕ) (hrs : r ≤ s) :
    (unifPullPureTraceCLM b hb r).comp (sphereIncl s r hrs) =
      (sym2KillingIncl s r hrs).comp (unifPullPureTraceCLM b hb s) := by
  ext u d e
  unfold unifPullPureTraceCLM
  simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, sym2KillingIncl_apply,
    _root_.smul_apply, map_smul]
  congr 1
  have hp := congrFun (congrArg DFunLike.coe (thetaPullbackCLM_comp_sphereIncl b hb s r hrs)) u
  have hm := congrFun (congrArg DFunLike.coe (mulSmoothCLM_comp_sphereIncl
    (kerrHorMetricSym2Smooth b d e * (thetaConfSmooth b |> fun _ => (thetaConfInvSmooth b) ^ 3))
    s r hrs)) (thetaPullbackCLM b hb s u)
  dsimp at hp hm
  rw [hp, hm]

/-- **Block (5b)**: `+1` Sobolev smoothing of
`unifPushWeightedTracefreeCLM 3 ∘ kerrBSubKOnlyCLM ∘ unifPullPureTraceCLM`
against `(-1 : ℝ) • tracefreeHessSym2H`. -/
theorem factorsThroughSym2KillingIncl_unifTf_kerrBSubKOnly_pureTrace_sub
    (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r
      ((unifPushWeightedTracefreeCLM 3 b hb r).comp
        ((kerrBSubKOnlyCLM b hb r).comp (unifPullPureTraceCLM b hb (r + 2))) -
       (-1 : ℝ) • tracefreeHessSym2H r) := by
  have heq :
      (unifPushWeightedTracefreeCLM 3 b hb r).comp
        ((kerrBSubKOnlyCLM b hb r).comp (unifPullPureTraceCLM b hb (r + 2))) -
       (-1 : ℝ) • tracefreeHessSym2H r =
      mkSym2KillingCLM fun a₂ d₂ =>
        (projKillingMatCLM r a₂ d₂).comp
          ((unifPushWeightedTracefreeCLM 3 b hb r).comp
            ((kerrBSubKOnlyCLM b hb r).comp (unifPullPureTraceCLM b hb (r + 2)))) -
        (-1 : ℝ) • tracefreeHessLH a₂ d₂ r := by
    ext u a₂ d₂; rfl
  rw [heq]
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ => ?_
  apply factorsThroughSphereIncl_of_thetaConj b hb r
  let B_in : Fin 3 → Fin 3 → SmoothSphereFn := fun d e =>
    (1 / 2 : ℝ) • (kerrHorMetricSym2Smooth b d e * (thetaConfInvSmooth b) ^ 3)
  obtain ⟨CH, hCH, hCH_red, hCH_top⟩ :=
    exists_extendChartDiffOp_thetaConj_tracefreeHessLH b hb a₂ d₂ r
  have hin : ∀ d e : Fin 3,
      (projKillingMatCLM (r + 2) d e).comp
        ((unifPullPureTraceCLM b hb (r + 2)).comp (thetaPushforwardCLM b hb (r + 2))) =
      mulSmoothCLM (B_in d e) (r + 2) := by
    intro d e
    apply clm_eq_of_smoothToSphereH_eq; intro f
    have hc := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_thetaPushforwardCLM b hb (r + 2))) (smoothToSphereH (r + 2) f)
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    simp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, unifPullPureTraceCLM,
      mkSym2KillingCLM_apply, _root_.smul_apply, hc, mulSmoothCLM_smooth, ← smoothToSphereH_smul]
    congr 1; ext ch p; simp only [B_in, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]; ring
  have hkerr_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          ((unifPushWeightedTracefreeCLM 3 b hb r).comp
            ((kerrBSubKOnlyCLM b hb r).comp (unifPullPureTraceCLM b hb (r + 2))))).comp
          (thetaPushforwardCLM b hb (r + 2))) =
      ∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 3 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).2.2.2)
            dirs2 dirs2_length_le).comp (mulSmoothCLM (B_in d e) (r + 2))) := by
    have hout := thetaPullback_proj_unifPushWeightedTracefreeCLM 3 b hb r a₂ d₂
    ext u
    have e2 := congrFun (congrArg DFunLike.coe hout)
      (kerrBSubKOnlyCLM b hb r (unifPullPureTraceCLM b hb (r + 2)
        (thetaPushforwardCLM b hb (r + 2) u)))
    dsimp at e2 ⊢
    rw [e2]
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
      kerrBSubKOnlyCLM, mkSym2KillingCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    have e1 := congrFun (congrArg DFunLike.coe (hin d e)) u
    dsimp at e1; rw [e1]
  let Idx4 := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
  let CK : Idx4 → Bool → Fin 6 → Pt2 → ℝ := fun x c l p =>
    ((unifTfOutWeight 3 b a₂ d₂ x.1.1 x.1.2).chart c p * (B_in x.2.1 x.2.2).chart c p) *
      kerrBSubKOnlySlotCoeff b hb x.2.1 x.2.2 x.1.1 x.1.2 c l p
  have hCK : ∀ x c l, ContDiffOn ℝ smoothOrder (CK x c l) (stereoDisk2 4) := fun x c l =>
    (((unifTfOutWeight 3 b a₂ d₂ x.1.1 x.1.2).smooth c).contDiffOn.mul
      ((B_in x.2.1 x.2.2).smooth c).contDiffOn).mul
      (((contDiffOn_kerrSlotCoeffs b hb).1 x.2.1 x.2.2 x.1.1 x.1.2 c l).2.2.2)
  have hk_red : FactorsThroughSphereIncl r
      ((∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 3 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).2.2.2)
            dirs2 dirs2_length_le).comp (mulSmoothCLM (B_in d e) (r + 2)))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p)
        (fun c l => ContDiffOn.sum fun x _ => hCK x c l) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_finset_sum Finset.univ 2 6 r CK hCK dirs2 dirs2_length_le]
    dsimp only [Idx4]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    exact FactorsThroughSphereIncl.finset_sum Finset.univ fun d' _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun e' _ =>
        FactorsThroughSphereIncl.finset_sum Finset.univ fun d _ =>
          FactorsThroughSphereIncl.finset_sum Finset.univ fun e _ =>
            factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul 2 6 r _ (B_in d e)
              (kerrBSubKOnlySlotCoeff b hb d e d' e') _ dirs2 dirs2_length_le
  have hr_red : FactorsThroughSphereIncl r
      ((thetaPullbackCLM b hb r).comp
        (((-1 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
       extendChartDiffOpCLM 2 6 r (fun c l p => (-1 : ℝ) * CH c l p)
        (fun c l => contDiffOn_const.mul (hCH c l)) dirs2 dirs2_length_le) := by
    rw [← extendChartDiffOpCLM_smul 2 6 r (-1 : ℝ) CH hCH dirs2 dirs2_length_le]
    have hsm :
        (thetaPullbackCLM b hb r).comp
          (((-1 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
        (-1 : ℝ) • extendChartDiffOpCLM 2 6 r CH hCH dirs2 dirs2_length_le =
        (-1 : ℝ) • ((thetaPullbackCLM b hb r).comp
          ((tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) -
          extendChartDiffOpCLM 2 6 r CH hCH dirs2 dirs2_length_le) := by
      ext u; simp [smul_sub]
    rw [hsm]; exact hCH_red.smul (-1 : ℝ)
  have htop : ∀ (l : Fin 6), (l = 3 ∨ l = 4 ∨ l = 5) → ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      (∑ x : Idx4, CK x c l p) = (-1 : ℝ) * CH c l p := by
    intro l hl c p hp
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hΔ_eq : unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2 =
        (thetaConfFactor b p) ^ 2 * (4 / (1 + normSq2 (thetaFwd b p)) ^ 2) ^ 2 *
          (dThetaFwdDet b p) ^ 2 :=
      (unitKerrHor_det_eq b p).trans hgdet
    obtain ⟨hpG22, hpG23, hpG33⟩ := planarOfKilling_killingChartOfPlanar c
      (unitKerrHorG22 b) (unitKerrHorG23 b) (unitKerrHorG33 b) p
    have hBin_c : ∀ d e : Fin 3, (B_in d e).chart c p =
        (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
          killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b)
            (unitKerrHorG33 b) d e p := by
      intro d e
      change (1 / 2 : ℝ) * (killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b)
        (unitKerrHorG33 b) d e p * ((thetaConfInvSmooth b) ^ 3).chart c p) = _
      rw [thetaConfInvSmooth_pow_chart]; ring
    let dxx : ℝ := if l = 3 then 1 else 0
    let dxy : ℝ := if l = 4 then 1 else 0
    let dyy : ℝ := if l = 5 then 1 else 0
    let Δ₀ := unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2
    let B0_val : ℝ := (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
      (unitKerrHorG22 b p * (unitKerrHorG22 b p * dyy) -
       unitKerrHorG22 b p * (unitKerrHorG33 b p * dxx) +
       2 * unitKerrHorG23 b p * (unitKerrHorG23 b p * dxx) -
       2 * unitKerrHorG23 b p * (unitKerrHorG22 b p * dxy)) / Δ₀
    let B1_val : ℝ := (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
      (unitKerrHorG22 b p * (unitKerrHorG23 b p * dyy) -
       unitKerrHorG22 b p * (unitKerrHorG33 b p * dxy) +
       unitKerrHorG33 b p * (unitKerrHorG23 b p * dxx) -
       unitKerrHorG33 b p * (unitKerrHorG22 b p * dxy)) / Δ₀
    let B2_val : ℝ := (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
      (2 * unitKerrHorG23 b p * (unitKerrHorG23 b p * dyy) -
       2 * unitKerrHorG23 b p * (unitKerrHorG33 b p * dxy) -
       unitKerrHorG33 b p * (unitKerrHorG22 b p * dyy) +
       unitKerrHorG33 b p * (unitKerrHorG33 b p * dxx)) / Δ₀
    have hsum_de : ∀ d' e' : Fin 3,
        (∑ d : Fin 3, ∑ e : Fin 3,
          (B_in d e).chart c p * kerrBSubKOnlySlotCoeff b hb d e d' e' c l p) =
        killingChartOfPlanar c (fun _ => B0_val) (fun _ => B1_val) (fun _ => B2_val) d' e' p := by
      intro d' e'
      have hslot : ∀ d e : Fin 3,
          kerrBSubKOnlySlotCoeff b hb d e d' e' c l p =
          killingChartOfPlanar c
            (fun _ => (unitKerrHorG22 b p * (slotPlanar22 c d e p * dyy) -
                       unitKerrHorG22 b p * (slotPlanar33 c d e p * dxx) +
                       2 * unitKerrHorG23 b p * (slotPlanar23 c d e p * dxx) -
                       2 * unitKerrHorG23 b p * (slotPlanar22 c d e p * dxy)) / Δ₀)
            (fun _ => (unitKerrHorG22 b p * (slotPlanar23 c d e p * dyy) -
                       unitKerrHorG22 b p * (slotPlanar33 c d e p * dxy) +
                       unitKerrHorG33 b p * (slotPlanar23 c d e p * dxx) -
                       unitKerrHorG33 b p * (slotPlanar22 c d e p * dxy)) / Δ₀)
            (fun _ => (2 * unitKerrHorG23 b p * (slotPlanar23 c d e p * dyy) -
                       2 * unitKerrHorG23 b p * (slotPlanar33 c d e p * dxy) -
                       unitKerrHorG33 b p * (slotPlanar22 c d e p * dyy) +
                       unitKerrHorG33 b p * (slotPlanar33 c d e p * dxx)) / Δ₀) d' e' p := by
        intro d e
        obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c d e
        obtain ⟨eB0, eB1, eB2⟩ :=
          (kerrBSub_pointwise_top_eval b hb c hp l hl).2 hs22 hs23 hs33
        unfold kerrBSubKOnlySlotCoeff killingChartOfPlanar
        dsimp only
        rw [eB0, eB1, eB2]
      have hs22_g : (∑ d : Fin 3, ∑ e : Fin 3,
          slotPlanar22 c d e p *
            killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b)
              (unitKerrHorG33 b) d e p) = unitKerrHorG22 b p := by
        convert hpG22 using 1; unfold planar22OfKilling slotPlanar22
        simp only [Fin.sum_univ_three]; ring
      have hs23_g : (∑ d : Fin 3, ∑ e : Fin 3,
          slotPlanar23 c d e p *
            killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b)
              (unitKerrHorG33 b) d e p) = unitKerrHorG23 b p := by
        convert hpG23 using 1; unfold planar23OfKilling slotPlanar23
        simp only [Fin.sum_univ_three]; ring
      have hs33_g : (∑ d : Fin 3, ∑ e : Fin 3,
          slotPlanar33 c d e p *
            killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b)
              (unitKerrHorG33 b) d e p) = unitKerrHorG33 b p := by
        convert hpG33 using 1; unfold planar33OfKilling slotPlanar33
        simp only [Fin.sum_univ_three]; ring
      let Kg : Fin 3 → Fin 3 → ℝ := fun d e =>
        killingChartOfPlanar c (unitKerrHorG22 b) (unitKerrHorG23 b) (unitKerrHorG33 b) d e p
      have hBin_Kg : ∀ d e : Fin 3,
          (B_in d e).chart c p = (1 / 2 : ℝ) * (thetaConfFactor b p)⁻¹ ^ 3 * Kg d e := hBin_c
      let S22 : ℝ := ∑ d : Fin 3, ∑ e : Fin 3, slotPlanar22 c d e p * Kg d e
      let S23 : ℝ := ∑ d : Fin 3, ∑ e : Fin 3, slotPlanar23 c d e p * Kg d e
      let S33 : ℝ := ∑ d : Fin 3, ∑ e : Fin 3, slotPlanar33 c d e p * Kg d e
      have hB0_S : B0_val = (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
          (unitKerrHorG22 b p * (S22 * dyy) - unitKerrHorG22 b p * (S33 * dxx) +
           2 * unitKerrHorG23 b p * (S23 * dxx) - 2 * unitKerrHorG23 b p * (S22 * dxy)) / Δ₀ := by
        dsimp only [B0_val, S22, S23, S33, Kg]; rw [hs22_g, hs23_g, hs33_g]
      have hB1_S : B1_val = (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
          (unitKerrHorG22 b p * (S23 * dyy) - unitKerrHorG22 b p * (S33 * dxy) +
           unitKerrHorG33 b p * (S23 * dxx) - unitKerrHorG33 b p * (S22 * dxy)) / Δ₀ := by
        dsimp only [B1_val, S22, S23, S33, Kg]; rw [hs22_g, hs23_g, hs33_g]
      have hB2_S : B2_val = (1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ ^ 3) *
          (2 * unitKerrHorG23 b p * (S23 * dyy) - 2 * unitKerrHorG23 b p * (S33 * dxy) -
           unitKerrHorG33 b p * (S22 * dyy) + unitKerrHorG33 b p * (S33 * dxx)) / Δ₀ := by
        dsimp only [B2_val, S22, S23, S33, Kg]; rw [hs22_g, hs23_g, hs33_g]
      simp_rw [hBin_Kg, hslot]
      rw [hB0_S, hB1_S, hB2_S]
      unfold killingChartOfPlanar
      dsimp only [S22, S23, S33]
      simp only [Fin.sum_univ_three]; ring
    have hCK_sum :
        (∑ x : Idx4, CK x c l p) =
        ∑ d' : Fin 3, ∑ e' : Fin 3,
          (unifTfOutWeight 3 b a₂ d₂ d' e').chart c p *
            killingChartOfPlanar c (fun _ => B0_val) (fun _ => B1_val) (fun _ => B2_val) d' e' p := by
      dsimp only [Idx4]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => ?_
      rw [← hsum_de d' e', Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by dsimp [CK]; ring
    rw [hCK_sum, sum_unifTfOutWeight_killingChartOfPlanar, hCH_top l hl c p]
    have hlin_k : ∀ (s0 : ℝ) (A0 A1 A2 : ℝ),
        s0 * killingChartOfPlanar c (fun _ => A0) (fun _ => A1) (fun _ => A2) a₂ d₂ (thetaFwd b p) =
          killingChartOfPlanar c (fun _ => s0 * A0) (fun _ => s0 * A1) (fun _ => s0 * A2)
            a₂ d₂ (thetaFwd b p) := fun _ _ _ _ => by unfold killingChartOfPlanar; ring
    dsimp only
    rw [hlin_k ((thetaConfFactor b p) ^ 3), hlin_k (-1 : ℝ)]
    apply killingChartOfPlanar_const_eq
    all_goals
      dsimp only [B0_val, B1_val, B2_val, Δ₀, dxx, dxy, dyy]
      rw [hΔ_eq, hg22, hg23, hg33]
      dsimp only [roundConjQXX, roundConjQXY, roundConjQYY,
        dThetaFwdInv11, dThetaFwdInv12, dThetaFwdInv22]
      field_simp [hΦ, h1q, hγq, hdet]
      dsimp only [dThetaFwdDet]; ring
  have hmid := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (fun c l p => ∑ x : Idx4, CK x c l p)
    (fun c l p => (-1 : ℝ) * CH c l p)
    (fun c l => ContDiffOn.sum fun x _ => hCK x c l)
    (fun c l => contDiffOn_const.mul (hCH c l))
    (htop 3 (Or.inl rfl)) (htop 4 (Or.inr (Or.inl rfl))) (htop 5 (Or.inr (Or.inr rfl)))
  have hsub_eq :
      (thetaPullbackCLM b hb r).comp
        (((projKillingMatCLM r a₂ d₂).comp
          ((unifPushWeightedTracefreeCLM 3 b hb r).comp
            ((kerrBSubKOnlyCLM b hb r).comp (unifPullPureTraceCLM b hb (r + 2)))) -
         (-1 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) =
      (∑ d' : Fin 3, ∑ e' : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
        (mulSmoothCLM (unifTfOutWeight 3 b a₂ d₂ d' e') r).comp
          ((extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb d e d' e')
            (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 d e d' e' c l).2.2.2)
            dirs2 dirs2_length_le).comp (mulSmoothCLM (B_in d e) (r + 2)))) -
      (thetaPullbackCLM b hb r).comp
        (((-1 : ℝ) • tracefreeHessLH a₂ d₂ r).comp (thetaPushforwardCLM b hb (r + 2))) := by
    rw [← hkerr_eq]; ext u; simp
  rw [hsub_eq]
  have halg : ∀ (X X' Y Y' : SphereH (r + 2) →L[ℝ] SphereH r),
      X - Y = (X - X') + (X' - Y') - (Y - Y') := fun _ _ _ _ => by abel
  rw [halg _ (extendChartDiffOpCLM 2 6 r (fun c l p => ∑ x : Idx4, CK x c l p) _ dirs2 dirs2_length_le)
      _ (extendChartDiffOpCLM 2 6 r (fun c l p => (-1 : ℝ) * CH c l p) _ dirs2 dirs2_length_le)]
  exact (hk_red.add hmid).sub hr_red

end TruthMines.SubextremalKerrHorizonGluing
