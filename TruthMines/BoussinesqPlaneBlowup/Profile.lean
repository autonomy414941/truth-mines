import TruthMines.BoussinesqPlaneBlowup.RestrictionTime
import TruthMines.BoussinesqPlaneBlowup.Tame
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Wave profiles

The derivative of the profile of a wave is a normalized Fejér kernel: it is a trigonometric polynomial with
mean zero and value `1` at `0`, and it is at least `-1/(m - 1)`. Its two antiderivatives are explicit. This
file also defines the product of a function of the phase with a time-dependent field.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

section Multiplication

theorem pmul_ae (p : BCLab) (f : WaveField) :
    (mulL2 p (WaveField.l2 f) : Lab → ℝ) =ᵐ[volume] (p * WaveField.bc f : BCLab) := by
  filter_upwards [coeFn_mulL2 p (WaveField.l2 f), WaveField.l2_ae f] with x h1 h2
  rw [h1, h2, BoundedContinuousFunction.mul_apply]

/-- The product of a bounded function with a field, before it is made a bilinear map. -/
noncomputable def pmulField (p : BCLab) (f : WaveField) : WaveField :=
  WaveField.mk (mulL2 p (WaveField.l2 f)) (p * WaveField.bc f) (pmul_ae p f)

theorem bc_pmulField (p : BCLab) (f : WaveField) (x : Lab) :
    WaveField.bc (pmulField p f) x = p x * WaveField.bc f x := rfl

theorem norm_pmulField_le (p : BCLab) (f : WaveField) : ‖pmulField p f‖ ≤ 1 * ‖p‖ * ‖f‖ := by
  rw [one_mul]
  change max ‖mulL2 p (WaveField.l2 f)‖ ‖p * WaveField.bc f‖ ≤ _
  refine max_le ((norm_mulL2_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · gcongr; exact WaveField.norm_l2_le f
  · gcongr; exact WaveField.norm_bc_le f

/-- The product of a bounded function with a field. -/
noncomputable def pmulW : BCLab →L[ℝ] WaveField →L[ℝ] WaveField :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ pmulField
      (fun p q f => WaveField.ext fun x => by
        rw [bc_add_apply, bc_pmulField, bc_pmulField, bc_pmulField,
          BoundedContinuousFunction.add_apply, add_mul])
      (fun c p f => WaveField.ext fun x => by
        rw [bc_smul_apply, bc_pmulField, bc_pmulField, BoundedContinuousFunction.smul_apply,
          smul_eq_mul, mul_assoc])
      (fun p f g => WaveField.ext fun x => by
        rw [bc_add_apply, bc_pmulField, bc_pmulField, bc_pmulField, bc_add_apply, mul_add])
      (fun c p f => WaveField.ext fun x => by
        rw [bc_smul_apply, bc_pmulField, bc_pmulField, bc_smul_apply, mul_left_comm]))
    1 norm_pmulField_le

theorem bc_pmulW (p : BCLab) (f : WaveField) (x : Lab) :
    WaveField.bc (pmulW p f) x = p x * WaveField.bc f x := rfl

theorem pmulW_shift (v : Shifts) (p : BCLab) (f : WaveField) :
    pmulW (shift v p) (shift v f) = shift v (pmulW p f) := WaveField.ext fun _ => rfl

theorem norm_pmulW_le (p : BCLab) (f : WaveField) : ‖pmulW p f‖ ≤ ‖p‖ * ‖f‖ :=
  (norm_pmulField_le p f).trans_eq (by rw [one_mul])

variable (τ : ℝ)

/-- The product of a function of the labels with a time-dependent field. -/
noncomputable def pmulT : BCLab →L[ℝ] TF τ →L[ℝ] TF τ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun p f => show TF τ from
        mapTime τ (pmulW p) (show C(Time τ, WaveField) from f))
      (fun p q f => TF.ext_time fun t => by
        change pmulW (p + q) (atTime t f) = _
        rw [map_add, map_add]; rfl)
      (fun c p f => TF.ext_time fun t => by
        change pmulW (c • p) (atTime t f) = _
        rw [map_smul, map_smul]; rfl)
      (fun p f g => map_add (mapTime τ (pmulW p)) _ _)
      (fun c p f => map_smul (mapTime τ (pmulW p)) _ _))
    1 fun p f => TF.norm_le (by positivity) fun t => by
      change ‖pmulW p (atTime t f)‖ ≤ _
      rw [one_mul]
      exact (norm_pmulW_le _ _).trans (by gcongr; exact norm_atTime_le t f)

variable {τ}

/-- The product of a function of the labels with a time-dependent field. -/
notation:70 p:70 " ⊙ " f:71 => pmulT _ p f

theorem atTime_pmulT (p : BCLab) (f : TF τ) (t : Time τ) : atTime t (p ⊙ f) = pmulW p (atTime t f) :=
  rfl

theorem ev_pmul (p : BCLab) (f : TF τ) (t : Time τ) (x : Lab) : ev (p ⊙ f) t x = p x * ev f t x :=
  rfl

theorem pmulT_shift (v : Shifts) (p : BCLab) (f : TF τ) :
    pmulT τ (shift v p) (shift v f) = shift v (pmulT τ p f) := TF.ext fun _ _ => rfl

theorem norm_pmulT_le : ‖pmulT τ‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem norm_pmulT_apply_le (p : BCLab) (f : TF τ) : ‖p ⊙ f‖ ≤ ‖p‖ * ‖f‖ :=
  TF.norm_le (by positivity) fun t => by
    rw [atTime_pmulT]
    exact (norm_pmulW_le _ _).trans (by gcongr; exact norm_atTime_le t f)

variable (τ)

/-- The product of a function of the labels with a jet. -/
noncomputable def pmulJ : BCLab →L[ℝ] Jet τ →L[ℝ] Jet τ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun p a => mkJet (p ⊙ d0 a) (p ⊙ d1 a) (p ⊙ d2 a))
      (fun p q a => by
        refine Jet.ext ?_ ?_ ?_ <;> simp only [map_add, d0_mkJet, d1_mkJet, d2_mkJet, add_apply])
      (fun c p a => by
        refine Jet.ext ?_ ?_ ?_ <;> simp only [map_smul, d0_mkJet, d1_mkJet, d2_mkJet, smul_apply])
      (fun p a b => by
        refine Jet.ext ?_ ?_ ?_ <;> simp only [map_add, d0_mkJet, d1_mkJet, d2_mkJet])
      (fun c p a => by
        refine Jet.ext ?_ ?_ ?_ <;> simp only [map_smul, d0_mkJet, d1_mkJet, d2_mkJet]))
    1 fun p a => by
      rw [one_mul]
      exact Jet.norm_le ((norm_pmulT_apply_le _ _).trans (by gcongr; exact norm_d0_le a))
        ((norm_pmulT_apply_le _ _).trans (by gcongr; exact norm_d1_le a))
        ((norm_pmulT_apply_le _ _).trans (by gcongr; exact norm_d2_le a))

variable {τ}

theorem d0_pmulJ (p : BCLab) (a : Jet τ) : d0 (pmulJ τ p a) = p ⊙ d0 a := rfl
theorem d1_pmulJ (p : BCLab) (a : Jet τ) : d1 (pmulJ τ p a) = p ⊙ d1 a := rfl
theorem d2_pmulJ (p : BCLab) (a : Jet τ) : d2 (pmulJ τ p a) = p ⊙ d2 a := rfl

theorem pmulJ_shift (v : Shifts) (p : BCLab) (a : Jet τ) :
    pmulJ τ (shift v p) (shift v a) = shift v (pmulJ τ p a) :=
  Jet.ext (pmulT_shift v p (d0 a)) (pmulT_shift v p (d1 a)) (pmulT_shift v p (d2 a))

theorem norm_pmulJ_le : ‖pmulJ τ‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem IsSmooth.pmul {p : BCLab} {f : TF τ} (hp : IsSmooth p) (hf : IsSmooth f) :
    IsSmooth (p ⊙ f) := hp.map₂ _ pmulT_shift hf

theorem IsSmooth.pmulJ {p : BCLab} {a : Jet τ} (hp : IsSmooth p) (ha : IsSmooth a) :
    IsSmooth (pmulJ τ p a) := hp.map₂ _ pmulJ_shift ha

theorem dir_pmulT {p : BCLab} {f : TF τ} (hp : IsSmooth p) (hf : IsSmooth f) (e : Shifts) :
    dir e (p ⊙ f) = dir e p ⊙ f + p ⊙ dir e f := dir_map₂ _ pmulT_shift hp hf e

theorem dir_pmulJ {p : BCLab} {a : Jet τ} (hp : IsSmooth p) (ha : IsSmooth a) (e : Shifts) :
    dir e (pmulJ τ p a) = pmulJ τ (dir e p) a + pmulJ τ p (dir e a) :=
  dir_map₂ _ pmulJ_shift hp ha e

theorem pmulJ_mem_realJets {hτ : 0 < τ} (p : BCLab) {a : Jet τ} (ha : a ∈ realJets hτ) :
    pmulJ τ p a ∈ realJets hτ := ⟨ha.1.map (pmulW p), ha.2.map (pmulW p)⟩

theorem pmulJ_mem_nullJets {hτ : 0 < τ} (p : BCLab) {a : Jet τ} (ha : a ∈ nullJets hτ) :
    pmulJ τ p a ∈ nullJets hτ := ⟨pmulJ_mem_realJets p ha.1, by
      rw [d0_pmulJ, atTime_pmulT, ha.2.1, map_zero], by rw [d0_pmulJ, atTime_pmulT, ha.2.2, map_zero]⟩

theorem Tame.pmul {I : Type*} {P : Scale I} {τ : I → ℝ} {p : I → BCLab} {f : ∀ i, TF (τ i)}
    (hp : Tame P p) (hf : Tame P f) : Tame P fun i => p i ⊙ f i :=
  hp.map₂ hf (fun i => pmulT (τ i)) (fun _ => pmulT_shift) (E := 0) fun i => by
    rw [pow_zero, ← NNReal.coe_le_coe, coe_nnnorm]; exact norm_pmulT_le

theorem Tame.pmulJ {I : Type*} {P : Scale I} {τ : I → ℝ} {p : I → BCLab} {a : ∀ i, Jet (τ i)}
    (hp : Tame P p) (ha : Tame P a) : Tame P fun i => pmulJ (τ i) (p i) (a i) :=
  hp.map₂ ha (fun i => BoussinesqPlaneBlowup.pmulJ (τ i)) (fun _ => pmulJ_shift) (E := 0) fun i => by
    rw [pow_zero, ← NNReal.coe_le_coe, coe_nnnorm]; exact norm_pmulJ_le

end Multiplication

section Characters

open Real

/-- `cos (2πkz)` as a function of a label. -/
noncomputable def cosF (k : ℤ) : BCLab :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Lab => (fourier k x.2.2 : ℂ).re)
    (Complex.continuous_re.comp ((fourier k).continuous.comp (continuous_snd.comp continuous_snd))) 1
    fun x => (Complex.abs_re_le_norm _).trans (by
      rw [fourier_apply]; exact (Circle.norm_coe _).le)

/-- `sin (2πkz)` as a function of a label. -/
noncomputable def sinF (k : ℤ) : BCLab :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Lab => (fourier k x.2.2 : ℂ).im)
    (Complex.continuous_im.comp ((fourier k).continuous.comp (continuous_snd.comp continuous_snd))) 1
    fun x => (Complex.abs_im_le_norm _).trans (by
      rw [fourier_apply]; exact (Circle.norm_coe _).le)

theorem fourier_coe_eq (k : ℤ) (s : ℝ) :
    (fourier k (s : UnitAddCircle) : ℂ) = Complex.exp (((2 * π * k * s : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem cosF_apply (k : ℤ) {x : Lab} {s : ℝ} (h : x.2.2 = (s : UnitAddCircle)) :
    cosF k x = cos (2 * π * k * s) := by
  change (fourier k x.2.2 : ℂ).re = _
  rw [h, fourier_coe_eq, Complex.exp_ofReal_mul_I_re]

theorem sinF_apply (k : ℤ) {x : Lab} {s : ℝ} (h : x.2.2 = (s : UnitAddCircle)) :
    sinF k x = sin (2 * π * k * s) := by
  change (fourier k x.2.2 : ℂ).im = _
  rw [h, fourier_coe_eq, Complex.exp_ofReal_mul_I_im]

theorem exists_phase (x : Lab) : ∃ s : ℝ, x.2.2 = (s : UnitAddCircle) :=
  (QuotientAddGroup.mk_surjective x.2.2).imp fun _ h => h.symm

theorem norm_cosF_le (k : ℤ) : ‖cosF k‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

theorem norm_sinF_le (k : ℤ) : ‖sinF k‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

theorem shift_cosF (k : ℤ) (v : Shifts) :
    shift v (cosF k) = cos (2 * π * k * v.2.2) • cosF k - sin (2 * π * k * v.2.2) • sinF k := by
  ext x
  obtain ⟨s, hs⟩ := exists_phase x
  have h1 : (x + toLab v).2.2 = ((s + v.2.2 : ℝ) : UnitAddCircle) := by
    change x.2.2 + (v.2.2 : UnitAddCircle) = _
    rw [hs, AddCircle.coe_add]
  rw [shift_BC_apply, cosF_apply k h1, BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply, cosF_apply k hs,
    sinF_apply k hs, mul_add, cos_add, smul_eq_mul, smul_eq_mul]
  ring

theorem shift_sinF (k : ℤ) (v : Shifts) :
    shift v (sinF k) = sin (2 * π * k * v.2.2) • cosF k + cos (2 * π * k * v.2.2) • sinF k := by
  ext x
  obtain ⟨s, hs⟩ := exists_phase x
  have h1 : (x + toLab v).2.2 = ((s + v.2.2 : ℝ) : UnitAddCircle) := by
    change x.2.2 + (v.2.2 : UnitAddCircle) = _
    rw [hs, AddCircle.coe_add]
  rw [shift_BC_apply, sinF_apply k h1, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply, cosF_apply k hs,
    sinF_apply k hs, mul_add, sin_add, smul_eq_mul, smul_eq_mul]
  ring

/-- The phase `2πk v₃` of a translation `v`. -/
noncomputable def phaseL (k : ℤ) : Shifts →L[ℝ] ℝ :=
  (2 * π * k) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem phaseL_apply (k : ℤ) (v : Shifts) : phaseL k v = 2 * π * k * v.2.2 := rfl

theorem norm_phaseL_le (k : ℤ) : ‖phaseL k‖ ≤ 7 * |(k : ℝ)| := by
  refine (phaseL k).opNorm_le_bound (by positivity) fun v => ?_
  have h1 : |v.2.2| ≤ ‖v‖ := (le_max_right _ _).trans (le_max_right _ _)
  rw [phaseL_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h2 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d4]
  gcongr

theorem orb_cosF (k : ℤ) :
    orb (cosF k) = fun v => (fun θ : ℝ => cos θ • cosF k - sin θ • sinF k) (phaseL k v) :=
  funext fun v => shift_cosF k v

theorem orb_sinF (k : ℤ) :
    orb (sinF k) = fun v => (fun θ : ℝ => sin θ • cosF k + cos θ • sinF k) (phaseL k v) :=
  funext fun v => shift_sinF k v

theorem isSmooth_cosF (k : ℤ) : IsSmooth (cosF k) := by
  unfold IsSmooth
  rw [orb_cosF]
  exact ((Real.contDiff_cos.smul contDiff_const).sub (Real.contDiff_sin.smul contDiff_const)).comp
    (phaseL k).contDiff

theorem isSmooth_sinF (k : ℤ) : IsSmooth (sinF k) := by
  unfold IsSmooth
  rw [orb_sinF]
  exact ((Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)).comp
    (phaseL k).contDiff

theorem dir_cosF (k : ℤ) (e : Shifts) : dir e (cosF k) = -(2 * π * k * e.2.2) • sinF k := by
  have h1 : HasFDerivAt (orb (cosF k)) ((ContinuousLinearMap.toSpanSingleton ℝ (-sinF k)).comp
      (phaseL k)) 0 := by
    rw [orb_cosF]
    have h2 : HasDerivAt (fun θ : ℝ => cos θ • cosF k - sin θ • sinF k) (-sinF k) (phaseL k 0) := by
      rw [map_zero]
      have h3 := ((Real.hasDerivAt_cos 0).smul_const (cosF k)).sub
        ((Real.hasDerivAt_sin 0).smul_const (sinF k))
      rwa [sin_zero, neg_zero, zero_smul, cos_zero, one_smul, zero_sub] at h3
    exact h2.hasFDerivAt.comp 0 (phaseL k).hasFDerivAt
  rw [dir_eq h1]
  change phaseL k e • -sinF k = _
  rw [phaseL_apply, smul_neg]
  exact (neg_smul _ _).symm

theorem dir_sinF (k : ℤ) (e : Shifts) : dir e (sinF k) = (2 * π * k * e.2.2) • cosF k := by
  have h1 : HasFDerivAt (orb (sinF k)) ((ContinuousLinearMap.toSpanSingleton ℝ (cosF k)).comp
      (phaseL k)) 0 := by
    rw [orb_sinF]
    have h2 : HasDerivAt (fun θ : ℝ => sin θ • cosF k + cos θ • sinF k) (cosF k) (phaseL k 0) := by
      rw [map_zero]
      have h3 := ((Real.hasDerivAt_sin 0).smul_const (cosF k)).add
        ((Real.hasDerivAt_cos 0).smul_const (sinF k))
      rwa [sin_zero, neg_zero, zero_smul, cos_zero, one_smul, add_zero] at h3
    exact h2.hasFDerivAt.comp 0 (phaseL k).hasFDerivAt
  rw [dir_eq h1]
  change phaseL k e • cosF k = _
  rw [phaseL_apply]

theorem orbitNorm_trig_le {φ : ℝ → ℝ} (hφ : ∀ n, |iteratedDeriv n φ 0| ≤ 1) {ρ : ℝ≥0} (hρ : ρ ≤ 1) :
    orbitNorm ρ φ ≤ 3 := by
  have h1 : orbitNorm ρ φ ≤ ∑' n : ℕ, ((1 / n.factorial : ℝ≥0) : ℝ≥0∞) := by
    refine ENNReal.tsum_le_tsum fun n => ?_
    have h2 : ‖iteratedFDeriv ℝ n φ 0‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hφ n)
    calc _ ≤ 1 * ((1 / n.factorial : ℝ≥0) : ℝ≥0∞) := by
          gcongr
          unfold orbitWeight
          gcongr
          exact pow_le_one₀ zero_le hρ
      _ = _ := one_mul _
  refine h1.trans ?_
  have h2 : HasSum (fun n : ℕ => (1 / n.factorial : ℝ)) (exp 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    simpa [← Real.exp_eq_exp_ℝ] using this
  have h3 : HasSum (fun n : ℕ => (1 / n.factorial : ℝ≥0)) (Real.toNNReal (exp 1)) := by
    rw [← NNReal.hasSum_coe, Real.coe_toNNReal _ (exp_pos 1).le]
    simpa using h2
  rw [← ENNReal.coe_tsum h3.summable, h3.tsum_eq]
  have h4 : Real.toNNReal (exp 1) ≤ 3 :=
    Real.toNNReal_le_iff_le_coe.2 (exp_one_lt_d9.trans (by norm_num)).le
  exact_mod_cast h4

theorem anorm_trig_le {φ χ : ℝ → ℝ} (hφ : ∀ n, |iteratedDeriv n φ 0| ≤ 1)
    (hχ : ∀ n, |iteratedDeriv n χ 0| ≤ 1) (sφ : ContDiff ℝ ∞ φ) (sχ : ContDiff ℝ ∞ χ) {ρ : ℝ≥0}
    (hρ : ρ ≤ 1) {x y : BCLab} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    orbitNorm ρ (fun θ => φ θ • x + χ θ • y) ≤ 6 := by
  have h : ∀ {φ : ℝ → ℝ} (_ : ∀ n, |iteratedDeriv n φ 0| ≤ 1) (_ : ContDiff ℝ ∞ φ) {x : BCLab}
      (_ : ‖x‖ ≤ 1), orbitNorm ρ (fun θ => φ θ • x) ≤ 3 := by
    intro φ hφ sφ x hx
    refine (orbitNorm_clm_comp_le ρ (ContinuousLinearMap.toSpanSingleton ℝ x) sφ).trans ?_
    calc _ ≤ 1 * (3 : ℝ≥0∞) := by
          gcongr
          · rw [← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hx
          · exact orbitNorm_trig_le hφ hρ
      _ = 3 := one_mul _
  refine (orbitNorm_add_le ρ (sφ.smul contDiff_const) (sχ.smul contDiff_const)).trans
    ((add_le_add (h hφ sφ hx) (h hχ sχ hy)).trans ?_)
  norm_num

theorem anorm_cosF_le {ρ : ℝ≥0} {k : ℤ} (h : 7 * ρ * k.natAbs ≤ 1) : anorm ρ (cosF k) ≤ 6 := by
  unfold anorm
  rw [orb_cosF]
  have h1 : ‖phaseL k‖₊ ≤ 7 * (k.natAbs : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    refine (norm_phaseL_le k).trans (le_of_eq ?_)
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine (orbitNorm_comp_clm_le h1 ρ (u := fun θ : ℝ => cos θ • cosF k - sin θ • sinF k)
    ((Real.contDiff_cos.smul contDiff_const).sub (Real.contDiff_sin.smul contDiff_const))).trans ?_
  have h2 : (fun θ : ℝ => cos θ • cosF k - sin θ • sinF k) =
      fun θ => cos θ • cosF k + sin θ • -sinF k := by
    funext θ; rw [smul_neg, sub_eq_add_neg]
  rw [h2]
  exact anorm_trig_le (fun n => Real.abs_iteratedDeriv_cos_le_one n 0)
    (fun n => Real.abs_iteratedDeriv_sin_le_one n 0) Real.contDiff_cos Real.contDiff_sin
    (by rw [mul_right_comm]; exact h) (norm_cosF_le k) (by rw [norm_neg]; exact norm_sinF_le k)

theorem anorm_sinF_le {ρ : ℝ≥0} {k : ℤ} (h : 7 * ρ * k.natAbs ≤ 1) : anorm ρ (sinF k) ≤ 6 := by
  unfold anorm
  rw [orb_sinF]
  have h1 : ‖phaseL k‖₊ ≤ 7 * (k.natAbs : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    refine (norm_phaseL_le k).trans (le_of_eq ?_)
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine (orbitNorm_comp_clm_le h1 ρ (u := fun θ : ℝ => sin θ • cosF k + cos θ • sinF k)
    ((Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const))).trans ?_
  exact anorm_trig_le (fun n => Real.abs_iteratedDeriv_sin_le_one n 0)
    (fun n => Real.abs_iteratedDeriv_cos_le_one n 0) Real.contDiff_sin Real.contDiff_cos
    (by rw [mul_right_comm]; exact h) (norm_cosF_le k) (norm_sinF_le k)

end Characters

end TruthMines.BoussinesqPlaneBlowup
