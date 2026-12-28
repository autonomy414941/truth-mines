module

public import TruthMines.Results.ThermalPressure.Rotation
public import TruthMines.Results.ThermalPressure.Approximation
public import Mathlib.Data.Finset.NoncommProd

/-!
# Approximate identities and the product of temporal Wilson factors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory

/-!
## A small first moment on the group at one link
-/

section

open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic
open scoped ENNReal InnerProductSpace ComplexConjugate

theorem chord_continuous : Continuous (fun x : Spin => chord x 1) := by
  have h (x : Spin) : chord x 1 = Real.sqrt (2 * (1 - halfTrace x)) := by
    simpa only [chord_sq, inv_one, mul_one] using (Real.sqrt_sq (chord_nonneg x 1)).symm
  simp only [h]
  exact (continuous_const.mul (continuous_const.sub continuous_halfTrace)).sqrt

theorem chord_conjugate (g x : Spin) : chord (g*x*g⁻¹) 1 = chord x 1 := by
  rw [← chord_right g (g*x*g⁻¹) 1, inv_mul_cancel_right, one_mul, ← chord_left g x 1, mul_one]

/-- Absolute first moment of the link displacement. -/
def moment (q : LinkFn) : ℝ := ∫ x, ‖q x‖ * chord x 1 ∂linkHaar

theorem moment_nonneg (q : LinkFn) : 0 ≤ moment q :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (chord_nonneg _ _)

/-- The signed smoothing has bounded total variation, small displacement
and nearly unit integral. -/
structure Near (δ : ℝ) (q : LinkFn) : Prop where
  bound : size q ≤ 2
  localize : moment q ≤ δ
  total : ‖(∫ x, q x ∂linkHaar) - 1‖ ≤ δ

theorem Near.flip {δ : ℝ} {q : LinkFn} (h : Near δ q) : Near δ (flipLink q) := by
  constructor
  · unfold size
    conv_lhs => rw [← integral_inv_eq_self]
    simpa only [size, flipLink, ContinuousMap.coe_mk, RCLike.norm_conj, inv_inv] using h.bound
  · unfold moment
    conv_lhs => rw [← integral_inv_eq_self]
    simpa only [moment, flipLink, ContinuousMap.coe_mk, inv_inv, RCLike.norm_conj,
      show ∀ x : Spin, chord x⁻¹ 1 = chord x 1 from fun x => by
        simpa only [inv_one] using chord_inverse x 1] using h.localize
  unfold flipLink
  simp only [ContinuousMap.coe_mk, integral_conj]
  rw [integral_inv_eq_self, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]
  exact h.total

private theorem tent {δ : ℝ} (hd : 0 < δ) :
    ∃ f : LinkFn, Central f ∧ size f = 1 ∧ moment f ≤ δ ∧ ∫ x, f x ∂linkHaar = 1 := by
  let a (x : Spin) := max (δ - chord x 1) 0
  have ha : Continuous a := (continuous_const.sub chord_continuous).max continuous_const
  have hp (x : Spin) : 0 ≤ a x := le_max_right ..
  let z := ∫ x, a x ∂linkHaar
  have hz : 0 < z := integral_pos_of_integrable_nonneg_nonzero (x := (1:Spin)) ha
    (compact_int ha) hp (by simp [a, hd.ne', hd.le])
  let f : LinkFn := ⟨fun x => (↑(a x / z) : ℂ), Complex.continuous_ofReal.comp (ha.div_const z)⟩
  have hi : ∫ x, a x / z ∂linkHaar = 1 := by rw [integral_div]; exact div_self hz.ne'
  have hn (x : Spin) : ‖f x‖ = a x / z := by
    rw [show f x = (↑(a x / z) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hp x) hz.le)]
  refine ⟨f, ?_, by simpa only [size, hn] using hi, ?_, ?_⟩
  · intro g x
    simp only [f, ContinuousMap.coe_mk, a, chord_conjugate]
  · have hm (x : Spin) : ‖f x‖ * chord x 1 ≤ a x / z * δ := by
      rw [hn]
      rcases le_total (chord x 1) δ with h|h
      · exact mul_le_mul_of_nonneg_left h (div_nonneg (hp _) hz.le)
      rw [show a x = 0 from max_eq_right (sub_nonpos.mpr h), zero_div, zero_mul, zero_mul]
    refine (integral_mono (compact_int (f.continuous.norm.mul chord_continuous))
      (compact_int ((ha.div_const z).mul continuous_const)) hm).trans ?_
    simp only [Pi.mul_apply]
    rw [integral_mul_const, hi, one_mul]
  change ∫ x, (↑(a x / z) : ℂ) ∂linkHaar = 1
  rw [integral_complex_ofReal, hi, Complex.ofReal_one]

private theorem near_of_l1 {δ : ℝ} (hd : 0 < δ) (f g : LinkFn) (hs : size f = 1)
    (hm : moment f ≤ δ / 4) (hi : ∫ x, f x ∂linkHaar = 1)
    (ha : ∫ x, ‖f x - g x‖ ∂linkHaar < min 1 (δ / 4)) :
    Near δ g := by
  have h (x : Spin) : ‖g x‖ ≤ ‖f x‖ + ‖f x - g x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (f x) (f x - g x)
  have hI : Integrable (fun x => ‖f x - g x‖) linkHaar :=
    compact_int (f.continuous.sub g.continuous).norm
  have hF : Integrable (fun x => ‖f x‖) linkHaar := compact_int f.continuous.norm
  have hG : Integrable (fun x => ‖g x‖) linkHaar := compact_int g.continuous.norm
  obtain ⟨ha1, ha2⟩ := lt_min_iff.mp ha
  constructor
  · have ht := integral_mono hG (hF.add hI) h
    simp only [Pi.add_apply] at ht
    rw [integral_add hF hI] at ht
    unfold size at *
    linarith
  · have hf : Integrable (fun x => ‖f x‖ * chord x 1) linkHaar :=
      compact_int (f.continuous.norm.mul chord_continuous)
    have hg : Integrable (fun x => ‖g x‖ * chord x 1) linkHaar :=
      compact_int (g.continuous.norm.mul chord_continuous)
    have hb (x : Spin) : ‖g x‖ * chord x 1 ≤ ‖f x‖ * chord x 1 + ‖f x - g x‖ * 2 := by
      linarith [mul_le_mul_of_nonneg_right (h x) (chord_nonneg x 1),
        mul_le_mul_of_nonneg_left (chord_le_two x 1) (norm_nonneg (f x - g x))]
    have ht := integral_mono hg (hf.add (hI.mul_const 2)) hb
    simp only [Pi.add_apply] at ht
    rw [integral_add hf (hI.mul_const 2), integral_mul_const] at ht
    unfold moment at *
    linarith
  rw [norm_sub_rev, ← hi, ← integral_sub (compact_int f.continuous) (compact_int g.continuous)]
  exact (norm_integral_le_integral_norm _).trans (by linarith)

/-- The inverse depends on β and accuracy, but neither on the spatial
volume nor on the length of the thermal cylinder. -/
theorem approx_step {β δ : ℝ} (hβ : 0 < β) (hd : 0 < δ) :
    ∃ q : LinkFn, Central q ∧ Near δ (smooth β q) := by
  obtain ⟨f, hf, hs, hm, hi⟩ := tent (δ := δ/4) (by positivity)
  obtain ⟨q, hq, ha⟩ := smooth_dense hβ f hf (δ := min 1 (δ/4)) (by positivity)
  exact ⟨q, hq, near_of_l1 hd f _ hs hm hi ha⟩

end

/-!
## Factoring product Haar rotations one link at a time
-/

section

open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
section

/-- Retain the rotations on s, and act trivially elsewhere. -/
def mask (s : Finset (Edge L)) (U : Slice L) : Slice L :=
  fun e => if e ∈ s then U e else 1

theorem mask_continuous (s : Finset (Edge L)) : Continuous (mask s) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ s
  · simp only [mask, ite_eq_left hi]
    exact continuous_apply _
  simp only [mask, ite_eq_right hi]
  exact continuous_const

theorem mask_insert {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s) (U : Slice L) :
    mask (insert e s) U = Pi.mulSingle e (U e) * mask s U := by
  funext i
  by_cases hi : i = e
  · subst i
    simp [mask, he]
  simp [mask, hi]

theorem mask_change {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s)
    (U : Slice L) (x : Spin) :
    mask s (U * Pi.mulSingle e x) = mask s U := by
  funext i
  by_cases hi : i ∈ s
  · have h : i ≠ e := by rintro rfl; contradiction
    simp [mask, hi, Pi.mulSingle_eq_of_ne h]
  simp [mask, hi]

/-- Density of a product of identical central convolutions. -/
def density (s : Finset (Edge L)) (q : LinkFn) (U : Slice L) : ℂ := ∏ i ∈ s, q (U i)

theorem density_continuous (s : Finset (Edge L)) (q : LinkFn) : Continuous (density s q) := by
  exact continuous_finsetProd _ fun e _ => q.continuous.comp (continuous_apply _)

theorem density_change {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s)
    (q : LinkFn) (U : Slice L) (x : Spin) :
    density s q (U * Pi.mulSingle e x) = density s q U := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : i ≠ e := by rintro rfl; contradiction
  simp [Pi.mulSingle_eq_of_ne h]

end

/-- Apply all the selected rotations under product Haar measure. -/
def sweep (s : Finset (Edge L)) (q : LinkFn) (v : All L) : All L :=
  ∫ U, density s q U • rightRegular (law L) (mask s U) v ∂law L

theorem sweep_int (s : Finset (Edge L)) (q : LinkFn) (v : All L) :
    Integrable (fun U => density s q U • rightRegular (law L) (mask s U) v) (law L) :=
  compact_int ((density_continuous s q).smul
    ((continuous_rightRegular (law L) v).comp (mask_continuous s)))

theorem sweep_insert {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s)
    (q : LinkFn) (v : All L) :
    sweep (insert e s) q v = convolve e q (sweep s q v) := by
  let F : Slice L → All L := fun U => density (insert e s) q U •
    rightRegular (law L) (mask (insert e s) U) v
  have hf : Continuous F := (density_continuous _ q).smul
    ((continuous_rightRegular (law L) v).comp (mask_continuous _))
  have h : Continuous (Function.uncurry (fun x (U : Slice L) => F (U * Pi.mulSingle e x))) :=
    hf.comp (continuous_snd.mul ((continuous_single e).comp continuous_fst))
  have av : sweep (insert e s) q v =
      ∫ x, ∫ U, F (U * Pi.mulSingle e x) ∂law L ∂linkHaar := by
    simp only [integral_mul_right_eq_self F, integral_const, probReal_univ, one_smul]
    rfl
  rw [av, integral_integral_swap (compact_int h), sweep,
    ← (convolve e q).integral_comp_comm (sweep_int s q v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [convolve_apply, ← integral_mul_left_eq_self (fun x =>
    q x • turn e x (density s q U • rightRegular (law L) (mask s U) v)) (U e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : density (insert e s) q (U * Pi.mulSingle e x) =
      q (U e * x) * density s q U := by
    rw [← density_change he q U x]
    unfold density
    rw [Finset.prod_insert he, Pi.mul_apply, Pi.mulSingle_eq_same]
  dsimp only [F]
  rw [hd, mask_insert he, mask_change he, Pi.mul_apply, Pi.mulSingle_eq_same,
    ← right_mul, map_smul, smul_smul]
  rfl

theorem right_one (v : All L) : rightRegular (law L) 1 v = v := by
  refine on_dense (f := rightRegular (law L) 1) (h := id)
    (rightRegular _ _).continuous continuous_id ?_ v
  intro F
  change sliceToLp (rightTranslate (1 : Slice L) F) = sliceToLp F
  congr 1
  ext U : 1
  exact congrArg F (mul_one U)

theorem sweep_empty (q : LinkFn) (v : All L) : sweep ∅ q v = v := by
  have ht (U : Slice L) : mask ∅ U = 1 := by ext i : 1; simp [mask]
  simp only [sweep, density, Finset.prod_empty, ht, right_one, one_smul,
    integral_const, probReal_univ]

end

/-!
## Products of central single-link operators
-/

section

open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

variable {q d : LinkFn}

/-- Product of the same central convolution on a prescribed edge set.
The ambient operator algebra need not be commutative. -/
def layer (s : Finset (Edge L)) (hq : Central q) : Op L :=
  s.noncommProd (fun e => linkOp e hq) fun _ _ _ _ _ => linkOp_commute _ _ hq hq

@[simp] theorem layer_empty (hq : Central q) : layer (L := L) ∅ hq = 1 := rfl

theorem layer_insert {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s) (hq : Central q) :
    layer (insert e s) hq = linkOp e hq * layer s hq := by
  exact Finset.noncommProd_insert_of_notMem s e (fun i => linkOp i hq)
    (fun _ _ _ _ _ => linkOp_commute _ _ hq hq) he

theorem layer_split (s : Finset (Edge L)) (hq : Central q) :
    layer Finset.univ hq = layer s hq * layer sᶜ hq := by
  conv_lhs => rw [← Finset.union_compl s]
  exact Finset.noncommProd_union_of_disjoint (disjoint_compl_right (a := s)) _ _

theorem commute_layer (s : Finset (Edge L)) (hq : Central q) (A : Op L)
    (ha : ∀ e ∈ s, Commute A (linkOp e hq)) : Commute A (layer s hq) :=
  Finset.noncommProd_commute s _ _ A ha

theorem layer_commute (s t : Finset (Edge L)) (hq : Central q) (hd : Central d) :
    Commute (layer s hq) (layer t hd) := by
  apply commute_layer
  intro e _
  exact (commute_layer _ _ _ (fun f _ => linkOp_commute e f hd hq)).symm

theorem layer_smooth (s : Finset (Edge L)) (β : ℝ) (hq : Central q) :
    layer s (stepK_central β) * layer s hq = layer s (hq.smooth β) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hc := commute_layer s (stepK_central β) (linkOp e hq)
      (fun f _ => linkOp_commute _ _ _ _)
    rw [layer_insert he, layer_insert he, layer_insert he, mul_assoc, ← mul_assoc (layer s _),
      ← hc.eq, mul_assoc (linkOp e hq), ih, ← mul_assoc, linkOp_smooth]

theorem layer_apply (s : Finset (Edge L)) (hq : Central q) (v : State L) :
    (layer s hq v).1 = sweep s q v.1 := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty, one_apply_eq_self, sweep_empty]
  | @insert e s he ih =>
    rw [layer_insert he, mul_apply_eq_comp, linkOp_apply, ih, sweep_insert he]

theorem layer_univ (hq : Central q) (v : State L) :
    (layer Finset.univ hq v).1 =
      ∫ U, (∏ e, q (U e)) • rightRegular (law L) U v.1 ∂law L := by
  have ht (U : Slice L) : mask Finset.univ U = U := by ext i : 1; simp [mask]
  simp only [layer_apply, sweep, density, ht]

end

/-!
## Identification of the kinetic product with the Wilson transfer
-/

section

open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Kinetic density on a whole spatial slice. -/
def stepDensity (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L, ℂ) :=
  ⟨density Finset.univ (stepK β), density_continuous _ _⟩

theorem stepDensity_eq (β : ℝ) (U V : Slice L) :
    stepDensity L β (U⁻¹*V) = (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) := by
  change (∏ e, stepK β ((U e)⁻¹ * V e)) = _
  simp only [← kinetic_right, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
    wilsonKernelEnergy, halfTrace, Nat.cast_ofNat]

private theorem full_translate (q : C(Slice L, ℂ)) (F : C(Slice L, ℂ)) :
    rightConvolution (law L) q (sliceToLp F) =
      sliceToLp (∫ U, q U • rightTranslate U F ∂law L) := by
  have hc : Continuous (fun U => rightTranslate U F) := by
    let t : C(Slice L × Slice L, ℂ) :=
      ⟨fun p => F (p.2*p.1), F.continuous.comp (continuous_snd.mul continuous_fst)⟩
    exact t.curry.continuous
  have hi : Integrable (fun U => q U • rightTranslate U F) (law L) :=
    compact_int (q.continuous.smul hc)
  rw [rightConvolution_apply, ← sliceToLp.integral_comp_comm hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [map_smul]
  rfl

private theorem kinetic_on {β : ℝ} (hβ : 0 ≤ β) (F : C(Slice L, ℂ)) :
    rightConvolution (law L) (stepDensity L β) (sliceToLp F) =
      wilsonTransferL2 β 1 (sliceToLp F) := by
  rw [full_translate]
  have hc : Continuous (fun U => rightTranslate U F) := by
    let t : C(Slice L × Slice L, ℂ) :=
      ⟨fun p => F (p.2*p.1), F.continuous.comp (continuous_snd.mul continuous_fst)⟩
    exact t.curry.continuous
  unfold wilsonTransferL2
  rw [ContinuousLinearMap.comp_apply]
  apply congrArg sliceToLp
  ext U : 1
  have hi : Integrable (fun U => (stepDensity L β) U • rightTranslate U F) (law L) :=
    compact_int ((stepDensity L β).continuous.smul hc)
  rw [ContinuousMap.integral_apply hi,
    wilsonTransferContinuous_eq_integral hβ]
  have he : (∫ V, (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
      ((1 : C(Slice L, ℂ)) U * star ((1 : C(Slice L, ℂ)) V) * (sliceToLp F) V) ∂law L) =
      ∫ V, stepDensity L β (U⁻¹ * V) * F V ∂law L := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) F] with V hv
    simp only [stepDensity_eq, ContinuousMap.one_apply, star_one, one_mul]
    change sliceToLp F V = _ at hv
    rw [hv]
  refine Eq.trans ?_ he.symm
  conv_rhs => rw [← integral_mul_left_eq_self (fun V => stepDensity L β (U⁻¹*V) * F V) U]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left]
  rfl

theorem kinetic_all {β : ℝ} (hβ : 0 ≤ β) (v : All L) :
    rightConvolution (law L) (stepDensity L β) v = wilsonTransferL2 β 1 v :=
  on_dense (rightConvolution (law L) (stepDensity L β)).continuous
    (wilsonTransferL2 β 1).continuous (kinetic_on hβ) v

theorem kinetic_layer {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    (layer Finset.univ (stepK_central β) v).1 = wilsonTransferL2 β 1 v.1 := by
  rw [layer_univ]
  exact kinetic_all hβ v.1

end

end TruthMines.ThermalPressure
