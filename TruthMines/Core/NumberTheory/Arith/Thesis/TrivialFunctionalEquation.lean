-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Continuation
public import TruthMines.Core.NumberTheory.Arith.Thesis.CodifferentHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.Mero
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Trivial-character Tate functional equation

The actual finite trace-character conductor and the archimedean
self-dual Gaussian yield the discriminant multiplier. The Fourier
multiplier proofs on the initial convergence half-plane originate in
the existing degree-one prime bound; they are shared here so that both
the original bound and the order-zeta completion use one
normalization. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators Real Topology ComplexConjugate FourierTransform
open scoped Pointwise
open Filter MeasureTheory Set Metric NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Thesis

namespace TruthMines.Core.NumberTheory.Arith.Thesis

/-! ## Section 1: Adelic Dual-Ball Discriminant Factor and Functional Equation on `Re s = -1` -/

/-- Choice of local dual-ball radius unit `a_w` at a finite place `w : FinPlace F`, satisfying
`(Place.fin w).dualBall = Metric.closedBall 0 ‖(dualRadiusUnit w).val‖`. -/
private def dualRadiusUnit {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    (Place.fin w).Completionˣ :=
  (Place.exists_dual_radius w).choose

private lemma dualBall_eq_closedBall_dualRadiusUnit {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) :
    (Place.fin w).dualBall = Metric.closedBall 0 ‖(dualRadiusUnit w).val‖ :=
  (Place.exists_dual_radius w).choose_spec

/-- Local inverse-different module factor `(Place.fin w).moduleCharacter (dualRadiusUnit w) ≥ 1`. -/
private def localDiscFactor {F : Type*} [Field F] [NumberField F] (w : FinPlace F) : ℝ :=
  (Place.fin w).moduleCharacter (dualRadiusUnit w)

private lemma one_le_norm_dualRadiusUnit {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    1 ≤ ‖(dualRadiusUnit w).val‖ := by
  have h1 : (1 : (Place.fin w).Completion) ∈ (Place.fin w).dualBall :=
    Place.closedBall_subset_dualBall w (by simp)
  rw [dualBall_eq_closedBall_dualRadiusUnit w, Metric.mem_closedBall, dist_zero_right, norm_one] at h1
  exact h1

private lemma one_le_localDiscFactor {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    1 ≤ localDiscFactor w := by
  dsimp [localDiscFactor]
  rw [Place.moduleCharacter_def]
  exact one_le_pow₀ (one_le_norm_dualRadiusUnit w)

private lemma localDiscFactor_pos {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    0 < localDiscFactor w :=
  zero_lt_one.trans_le (one_le_localDiscFactor w)

private lemma eventually_localDiscFactor_eq_one (F : Type*) [Field F] [NumberField F] :
    ∀ᶠ w : FinPlace F in cofinite, localDiscFactor w = 1 := by
  filter_upwards [Place.eventually_dualBall (K := F)] with w hw
  have heq : Metric.closedBall (0 : (Place.fin w).Completion) ‖(dualRadiusUnit w).val‖ =
      Metric.closedBall 0 1 :=
    (dualBall_eq_closedBall_dualRadiusUnit w).symm.trans hw
  have hle1 : ‖(dualRadiusUnit w).val‖ ≤ 1 := by
    have hmem : (dualRadiusUnit w).val ∈
        Metric.closedBall (0 : (Place.fin w).Completion) ‖(dualRadiusUnit w).val‖ := by
      simp
    rw [heq, Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem
  have hnorm1 : ‖(dualRadiusUnit w).val‖ = 1 :=
    le_antisymm hle1 (one_le_norm_dualRadiusUnit w)
  dsimp [localDiscFactor]
  rw [Place.moduleCharacter_def, hnorm1, one_pow]

private lemma finiteMulSupport_localDiscFactor (F : Type*) [Field F] [NumberField F] :
    Function.HasFiniteMulSupport (localDiscFactor (F := F)) :=
  eventually_localDiscFactor_eq_one F

/-- Global adelic dual-ball factor `∏ᶠ w : FinPlace F, localDiscFactor w`. -/
private def discFactor (F : Type*) [Field F] [NumberField F] : ℝ :=
  ∏ᶠ w : FinPlace F, localDiscFactor w

private lemma one_le_discFactor (F : Type*) [Field F] [NumberField F] :
    1 ≤ discFactor F :=
  one_le_finprod fun w => one_le_localDiscFactor w

private lemma discFactor_pos (F : Type*) [Field F] [NumberField F] :
    0 < discFactor F :=
  zero_lt_one.trans_le (one_le_discFactor F)

/-- Local Haar mass identity: `((Place.fin w).dx.real (Metric.closedBall 0 1)) ^ 2 = (localDiscFactor w)⁻¹`. -/
private lemma dx_closedBall_sq_eq_inv_localDiscFactor {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) :
    ((Place.fin w).dx.real (Metric.closedBall 0 1)) ^ 2 = (localDiscFactor w)⁻¹ := by
  let a := dualRadiusUnit w
  let vol0 : ℝ := (Place.fin w).dx.real (Metric.closedBall 0 1)
  have hsmul_ball :
      a • Metric.closedBall (0 : (Place.fin w).Completion) 1 =
        Metric.closedBall 0 ‖a.val‖ := by
    ext x
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ‖a.val * y‖ ≤ ‖a.val‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hy
    · intro hx
      refine ⟨a.val⁻¹ * x, ?_, ?_⟩
      · rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
        exact hx
      · change a.val * (a.val⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]
  have hvol_dual :
      (Place.fin w).dx.real (Place.fin w).dualBall = localDiscFactor w * vol0 := by
    rw [dualBall_eq_closedBall_dualRadiusUnit w, ← hsmul_ball, Measure.real,
      Place.dx_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((Place.fin w).moduleCharacter_pos a).le]
    rfl
  have hprod_vol : vol0 * (localDiscFactor w * vol0) = 1 := by
    rw [← hvol_dual]
    exact Place.dx_dualBall w
  apply mul_right_cancel₀ (localDiscFactor_pos w).ne'
  rw [inv_mul_cancel₀ (localDiscFactor_pos w).ne']
  linarith [hprod_vol]

/-- Exact global discriminant identity `discFactor F = (NumberField.discr F).natAbs`,
derived from `Arith.finiteLocalSelfDualProduct_square_eq_inv_discriminant`. -/
private lemma discFactor_eq_natAbs_discr (F : Type*) [Field F] [NumberField F] :
    discFactor F = ((NumberField.discr F).natAbs : ℝ) := by
  let m (w : FinPlace F) : ℝ := (Place.fin w).dx.real (Place.fin w).subring
  have hm_supp : Function.HasFiniteMulSupport m := by
    have he : ∀ᶠ w : FinPlace F in cofinite, (Place.fin w).dx (Place.fin w).subring = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := F))
    exact eventually_cofinite.mp (he.mono fun w hv => by
      change ((Place.fin w).dx (Place.fin w).subring).toReal = 1
      rw [hv, ENNReal.toReal_one])
  have hsub (w : FinPlace F) :
      ((Place.fin w).subring : Set (Place.fin w).Completion) = Metric.closedBall 0 1 := by
    ext x
    change x ∈ (Place.fin w).subring ↔ x ∈ Metric.closedBall 0 1
    rw [Place.mem_subring_fin, Metric.mem_closedBall, dist_zero_right]
  have hprod_inv : (discFactor F)⁻¹ = ∏ᶠ w : FinPlace F, (localDiscFactor w)⁻¹ := by
    let S : Finset (FinPlace F) := (finiteMulSupport_localDiscFactor F).toFinset
    rw [discFactor,
      finprod_eq_prod_of_mulSupport_subset _ (s := S) fun w hw =>
        (finiteMulSupport_localDiscFactor F).mem_toFinset.mpr hw,
      finprod_eq_prod_of_mulSupport_subset _ (s := S) fun w hw =>
        (finiteMulSupport_localDiscFactor F).mem_toFinset.mpr (by
          simpa [Function.mem_mulSupport] using hw),
      Finset.prod_inv_distrib]
  have hinv : (discFactor F)⁻¹ = |(NumberField.discr F : ℝ)|⁻¹ := by
    rw [hprod_inv, ← finiteLocalSelfDualProduct_square_eq_inv_discriminant F, finprod_pow hm_supp]
    refine finprod_congr fun w => ?_
    simpa only [m, hsub w] using (dx_closedBall_sq_eq_inv_localDiscFactor w).symm
  have hEq : discFactor F = |(NumberField.discr F : ℝ)| := inv_injective hinv
  rw [hEq, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- Self-duality of `(1 : Hecke F).standard` at every infinite place `w : InfinitePlace F`. -/
private lemma hat_standard_inf {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) :
    Thesis.hat (1 : Hecke F).standard (.inf w) = (1 : Hecke F).standard (.inf w) := by
  change (Place.inf w).fourier ((1 : Hecke F).standard (.inf w)) =
    (1 : Hecke F).standard (.inf w)
  rcases w.isReal_or_isComplex with hw | hw
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      Place.Infinity.fourier_wave_small hw (Or.inl rfl)]
    funext x
    simp
  · rw [Hecke.standard_complex _ hw]
    have hfour := Place.Infinity.fourier_complex hw
      (fun z : ℂ => (Real.exp (-(2 * π) * ‖z‖ ^ 2) : ℂ))
    rw [hfour]
    funext x
    have hfg :
        (fun z : ℂ => (Real.exp (-(2 * π) * ‖z‖ ^ 2) : ℂ)) =
          fun z : ℂ => Complex.exp (-(2 * (π : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
      funext z
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hfg, fourier_gaussian_innerProductSpace (b := 2 * (π : ℂ))
      (by simp [Real.pi_pos])]
    have hfinrank : (Module.finrank ℝ ℂ : ℂ) = 2 := by
      have : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      exact_mod_cast this
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : ((π : ℂ) / (2 * (π : ℂ))) ^ ((Module.finrank ℝ ℂ : ℂ) / 2) = (1 / 2 : ℂ) := by
      rw [hfinrank, div_self two_ne_zero, Complex.cpow_one]
      field_simp [hpi_ne]
    rw [hdiv]
    -- Normalize the norm and exponent
    have hnorm_conj :
        ‖conj (Place.Infinity.equivComplex hw (2 * x))‖ =
          2 * ‖Place.Infinity.equivComplex hw x‖ := by
      rw [RCLike.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
    have hexp_eq :
        -((π : ℂ) ^ 2) * (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 /
            (2 * (π : ℂ)) =
          ((-(2 * π) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_conj]
      push_cast
      field_simp [hpi_ne]
    calc
      (2 : ℂ) * ((1 / 2 : ℂ) *
          Complex.exp (-((π : ℂ) ^ 2) *
            (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 / (2 * (π : ℂ))))
        = Complex.exp (-((π : ℂ) ^ 2) *
            (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 / (2 * (π : ℂ))) := by
          ring
      _ = Complex.exp ((-(2 * π) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
          rw [hexp_eq]
      _ = (Real.exp (-(2 * π) * ‖Place.Infinity.equivComplex hw x‖ ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]

/-- At every finite place `w : FinPlace F` and `t : ℂ`,
`localZeta (.fin w) (hat std (.fin w)) t = (localDiscFactor w)^(t - 1/2) * localZeta (.fin w) (std (.fin w)) t`. -/
private lemma localZeta_hat_standard_fin {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) (t : ℂ) :
    (1 : Hecke F).localZeta (.fin w) (Thesis.hat (1 : Hecke F).standard (.fin w)) t =
      ((localDiscFactor w : ℂ) ^ (t - (1 / 2 : ℂ))) *
        (1 : Hecke F).localZeta (.fin w) ((1 : Hecke F).standard (.fin w)) t := by
  have hstd : (1 : Hecke F).standard (.fin w) = (Place.fin w).basic := by
    rw [Hecke.standard, ite_eq_left Hecke.unramified_one]
  change (1 : Hecke F).localZeta (.fin w) ((Place.fin w).fourier ((1 : Hecke F).standard (.fin w))) t = _
  rw [hstd]
  let a := dualRadiusUnit w
  let vol0 : ℝ := (Place.fin w).dx.real (Metric.closedBall 0 1)
  have hfour :
      (Place.fin w).fourier (Place.fin w).basic =
        fun x => (vol0 : ℂ) * (Place.fin w).basic ((a⁻¹).val * x) := by
    funext x
    rw [Place.fourier_basic_fin w, dualBall_eq_closedBall_dualRadiusUnit w,
      Units.val_inv_eq_inv_val, Place.basic_scaled w a]
    by_cases hx : ‖x‖ ≤ ‖a.val‖
    · have hmem : x ∈ Metric.closedBall (0 : (Place.fin w).Completion) ‖a.val‖ := by
        simpa using hx
      rw [Set.indicator_of_mem hmem, ite_eq_left hx, mul_one]
    · have hnot : x ∉ Metric.closedBall (0 : (Place.fin w).Completion) ‖a.val‖ := by
        simpa using hx
      rw [Set.indicator_of_notMem hnot, ite_eq_right hx, mul_zero]
  have hvol0_nn : 0 ≤ vol0 := measureReal_nonneg
  have hvol0_eq : vol0 = (localDiscFactor w) ^ (-(1 / 2 : ℝ)) := by
    have hsq : vol0 ^ 2 = (localDiscFactor w)⁻¹ := dx_closedBall_sq_eq_inv_localDiscFactor w
    have hrpow_sq : ((localDiscFactor w) ^ (-(1 / 2 : ℝ))) ^ 2 = (localDiscFactor w)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (localDiscFactor_pos w).le]
      norm_num
      exact Real.rpow_neg_one (localDiscFactor w)
    have hnn_rhs : 0 ≤ (localDiscFactor w) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (localDiscFactor_pos w).le _
    nlinarith [hsq, hrpow_sq]
  rw [hfour, Hecke.localZeta_mul, Hecke.localZeta_dilate, inv_inv,
    Hecke.localTwist_apply, Hecke.component_one]
  change (vol0 : ℂ) * (((1 : ℂ) * ((localDiscFactor w : ℝ) : ℂ) ^ t) * _) = _
  rw [one_mul, ← mul_assoc]
  congr 1
  rw [hvol0_eq, Complex.ofReal_cpow (localDiscFactor_pos w).le]
  have hne : ((localDiscFactor w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (localDiscFactor_pos w).ne'
  rw [← Complex.cpow_add _ _ hne]
  congr 1
  push_cast
  ring

/-- Functional equation of `Z (1 : Hecke F).standard 1` evaluated on `{s : ℂ | s.re < 0}`:
`Z std 1 s = (discFactor F) ^ (1 / 2 - s) * Z std 1 (1 - s)`. -/
private lemma Z_standard_of_re_lt_zero {F : Type*} [Field F] [NumberField F]
    {s : ℂ} (hs : s.re < 0) :
    Z (1 : Hecke F).standard (1 : Hecke F) s =
      ((discFactor F : ℂ) ^ ((1 / 2 : ℂ) - s)) *
        Z (1 : Hecke F).standard (1 : Hecke F) (1 - s) := by
  let ψ : Hecke F := 1
  have h1s : 1 < (1 - s).re := by simp; linarith
  have hfe := ψ.test_standard.Z_fe ψ s
  have hpsi_inv : ψ⁻¹ = ψ := inv_one
  rw [hfe, hpsi_inv]
  have hprod_std := ψ.test_standard.Z_hasProd ψ h1s
  have hprod_hat := ψ.test_standard.hat.Z_hasProd ψ h1s
  -- Ratio `R v = (localDiscFactor w) ^ ((1 - s) - 1/2)` at `.fin w`, `1` at `.inf w`
  let R : Place F → ℂ := fun v =>
    match v with
    | .inf _ => 1
    | .fin w => (localDiscFactor w : ℂ) ^ ((1 / 2 : ℂ) - s)
  let S₀ : Finset (FinPlace F) := (finiteMulSupport_localDiscFactor F).toFinset
  have hD_prod : discFactor F = ∏ w ∈ S₀, localDiscFactor w :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
      (finiteMulSupport_localDiscFactor F).mem_toFinset.mpr hw
  have hR_out : ∀ v : Place F, v ∉ S₀.image Place.fin → R v = 1 := by
    intro v hv
    cases v with
    | inf _ => rfl
    | fin w =>
      have hw_not : w ∉ S₀ := fun hw => hv (Finset.mem_image_of_mem _ hw)
      have hw1 : localDiscFactor w = 1 := by
        by_contra hne
        exact hw_not ((finiteMulSupport_localDiscFactor F).mem_toFinset.mpr hne)
      dsimp [R]
      rw [hw1, Complex.ofReal_one, Complex.one_cpow]
  have hR_hasProd : HasProd R (((discFactor F : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s)) := by
    have hprod_eq :
        (∏ v ∈ S₀.image Place.fin, R v) = ((discFactor F : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) := by
      rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h), hD_prod]
      dsimp [R]
      induction S₀ using Finset.cons_induction with
      | empty => simp
      | cons w T hw ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (localDiscFactor_pos w).le
            (Finset.prod_nonneg fun u _ => (localDiscFactor_pos u).le)]
    rw [← hprod_eq]
    exact hasProd_prod_of_ne_finset_one hR_out
  refine hprod_hat.unique ?_
  convert hR_hasProd.mul hprod_std using 1
  funext v
  cases v with
  | inf w =>
    dsimp [R]
    rw [one_mul, hat_standard_inf w]
  | fin w =>
    dsimp [R]
    rw [localZeta_hat_standard_fin w (1 - s)]
    have hexp : (1 - s) - (1 / 2 : ℂ) = (1 / 2 : ℂ) - s := by ring
    rw [hexp]


/-- At every ordinary value (including the critical strip), the
actual Tate standard tensor's Fourier dual differs by the
discriminant multiplier. -/
private theorem Z_hat_standard_eq {F : Type*} [Field F] [NumberField F] (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Z (hat (1 : Hecke F).standard) (1 : Hecke F) s =
      ((discFactor F : ℝ) : ℂ) ^ (s-(1/2:ℂ)) *
        Z (1 : Hecke F).standard (1 : Hecke F) s := by
  let ψ : Hecke F := 1
  let f : ℂ → ℂ := Z (hat ψ.standard) ψ
  let C : ℂ → ℂ := fun z => ((discFactor F : ℝ):ℂ)^(z-(1/2:ℂ))
  let g : ℂ → ℂ := fun z => C z * Z ψ.standard ψ z
  have hC : Differentiable ℂ C := by
    dsimp [C]
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (discFactor_pos F).ne')]
    fun_prop
  have hloc : f =ᶠ[𝓝[≠] (2:ℂ)] g := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt (show 1<(2:ℂ).re by norm_num)] with z hz
    have h := Z_standard_of_re_lt_zero (F := F) (s := 1-z) (by simp; linarith)
    rw [ψ.test_standard.Z_fe ψ (1-z),inv_one,sub_sub_cancel] at h
    change f z = g z
    dsimp [f,g,C,ψ] at *
    rw [h]
    congr 2; ring
  have hf : MeromorphicOn f univ := (Z_nf _ _).meromorphicOn
  have hg : MeromorphicOn g univ := fun z hz =>
    (hC.analyticAt z).meromorphicAt.mul ((Z_nf ψ.standard ψ hz).meromorphicAt)
  have ha : AnalyticAt ℂ g s :=
    (hC.analyticAt s).mul (ψ.test_standard.Z_analytic ψ s (fun _ => ⟨hs0,hs1⟩))
  exact mero_eval (Z_nf (hat ψ.standard) ψ (mem_univ s)) ha.meromorphicNFAt
    (mero_eq hf hg hloc s)

/-- The standard trivial-character Tate integral satisfies the exact
global discriminant reflection in particular throughout the
critical strip, with no hypotheses on the number field. -/
theorem Z_standard_discriminant_reflect {F : Type*} [Field F] [NumberField F] (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Z (1 : Hecke F).standard (1 : Hecke F) s =
      (((NumberField.discr F).natAbs : ℕ) : ℂ)^((1/2:ℂ)-s) *
        Z (1 : Hecke F).standard (1 : Hecke F) (1-s) := by
  let ψ : Hecke F := 1
  rw [ψ.test_standard.Z_fe ψ s, inv_one, Z_hat_standard_eq (1-s)
    (by intro h; apply hs1; linear_combination -h)
    (by intro h; apply hs0; linear_combination -h),discFactor_eq_natAbs_discr]
  push_cast
  congr 2; ring

end TruthMines.Core.NumberTheory.Arith.Thesis
