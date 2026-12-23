import TruthMines.BoussinesqPlaneBlowup.Sobolev
import TruthMines.BoussinesqPlaneBlowup.TwoPointOperator

/-!
# Products of fields

Pointwise products of fields and of time-dependent fields, as bounded bilinear maps that commute
with translations, and the evaluation of a time-dependent field at a time and a label.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

open WaveField

theorem mul_ae (f g : WaveField) :
    (mulL2 (bc f) (l2 g) : Lab → ℝ) =ᵐ[volume] (bc f * bc g : BCLab) := by
  filter_upwards [coeFn_mulL2 (bc f) (l2 g), l2_ae g] with x h1 h2
  rw [h1, h2, BoundedContinuousFunction.mul_apply]

/-- The pointwise product of two fields, before it is made a bilinear map. -/
noncomputable def mulField (f g : WaveField) : WaveField :=
  WaveField.mk (mulL2 (bc f) (l2 g)) (bc f * bc g) (mul_ae f g)

theorem bc_mulField (f g : WaveField) (x : Lab) : bc (mulField f g) x = bc f x * bc g x := rfl

theorem bc_add_apply (f g : WaveField) (x : Lab) : bc (f + g) x = bc f x + bc g x := by
  rw [map_add, BoundedContinuousFunction.add_apply]

theorem bc_smul_apply (c : ℝ) (f : WaveField) (x : Lab) : bc (c • f) x = c * bc f x := by
  rw [map_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul]

theorem norm_mulField_le (f g : WaveField) : ‖mulField f g‖ ≤ 1 * ‖f‖ * ‖g‖ := by
  rw [one_mul]
  change max ‖mulL2 (bc f) (l2 g)‖ ‖bc f * bc g‖ ≤ _
  refine max_le ((norm_mulL2_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · gcongr; exacts [norm_bc_le f, norm_l2_le g]
  · gcongr; exacts [norm_bc_le f, norm_bc_le g]

/-- The pointwise product of two fields. -/
noncomputable def fmul : WaveField →L[ℝ] WaveField →L[ℝ] WaveField :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ mulField
      (fun f₁ f₂ g => WaveField.ext fun x => by
        rw [bc_add_apply, bc_mulField, bc_mulField, bc_mulField, bc_add_apply, add_mul])
      (fun c f g => WaveField.ext fun x => by
        rw [bc_smul_apply, bc_mulField, bc_mulField, bc_smul_apply, mul_assoc])
      (fun f g₁ g₂ => WaveField.ext fun x => by
        rw [bc_add_apply, bc_mulField, bc_mulField, bc_mulField, bc_add_apply, mul_add])
      (fun c f g => WaveField.ext fun x => by
        rw [bc_smul_apply, bc_mulField, bc_mulField, bc_smul_apply, mul_left_comm]))
    1 norm_mulField_le

theorem bc_fmul (f g : WaveField) (x : Lab) : bc (fmul f g) x = bc f x * bc g x := rfl

theorem l2_fmul (f g : WaveField) : l2 (fmul f g) = mulL2 (bc f) (l2 g) := rfl

theorem fmul_shift (v : Shifts) (f g : WaveField) :
    fmul (shift v f) (shift v g) = shift v (fmul f g) := WaveField.ext fun _ => rfl

theorem norm_fmul_le_one : ‖fmul‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem l2_injective : Function.Injective l2 := by
  intro f g h
  refine WaveField.ext fun x => ?_
  have h1 : (bc f : Lab → ℝ) =ᵐ[volume] bc g :=
    (l2_ae f).symm.trans ((by rw [h] : (l2 f : Lab → ℝ) =ᵐ[volume] l2 g).trans (l2_ae g))
  exact congrFun ((bc f).continuous.ae_eq_iff_eq volume (bc g).continuous |>.mp h1) x

variable {τ : ℝ}

/-- Time-dependent fields. -/
def TF (τ : ℝ) : Type := C(Time τ, WaveField)

noncomputable instance : NormedAddCommGroup (TF τ) :=
  inferInstanceAs (NormedAddCommGroup C(Time τ, WaveField))

noncomputable instance : NormedSpace ℝ (TF τ) :=
  inferInstanceAs (NormedSpace ℝ C(Time τ, WaveField))

instance : CompleteSpace (TF τ) := inferInstanceAs (CompleteSpace C(Time τ, WaveField))

noncomputable instance : Shift (TF τ) := inferInstanceAs (Shift C(Time τ, WaveField))

/-- The field at a given time. -/
noncomputable def atTime (t : Time τ) : TF τ →L[ℝ] WaveField :=
  show C(Time τ, WaveField) →L[ℝ] WaveField from ContinuousMap.evalCLM ℝ t

/-- The value of a time-dependent field at a time and a label. -/
noncomputable def ev (f : TF τ) (t : Time τ) (x : Lab) : ℝ := bc (atTime t f) x

theorem TF.ext_time {f g : TF τ} (h : ∀ t, atTime t f = atTime t g) : f = g :=
  ContinuousMap.ext h

theorem TF.ext {f g : TF τ} (h : ∀ t x, ev f t x = ev g t x) : f = g :=
  TF.ext_time fun t => WaveField.ext fun x => h t x

theorem norm_atTime_le (t : Time τ) (f : TF τ) : ‖atTime t f‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm (show C(Time τ, WaveField) from f) t

theorem TF.norm_le {f : TF τ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖atTime t f‖ ≤ C) : ‖f‖ ≤ C :=
  (ContinuousMap.norm_le (show C(Time τ, WaveField) from f) hC).mpr h

theorem atTime_shift (t : Time τ) (v : Shifts) (f : TF τ) :
    atTime t (shift v f) = shift v (atTime t f) := rfl

/-- The product of time-dependent fields. -/
noncomputable def tmul (τ : ℝ) : TF τ →L[ℝ] TF τ →L[ℝ] TF τ :=
  show C(Time τ, WaveField) →L[ℝ] C(Time τ, WaveField) →L[ℝ] C(Time τ, WaveField) from
    (applyTime τ).comp (mapTime τ fmul)

/-- The product of time-dependent fields. -/
notation:70 a:70 " ⋆ " b:71 => tmul _ a b

theorem atTime_tmul (t : Time τ) (f g : TF τ) : atTime t (f ⋆ g) = fmul (atTime t f) (atTime t g) :=
  rfl

theorem ev_mul (f g : TF τ) (t : Time τ) (x : Lab) : ev (f ⋆ g) t x = ev f t x * ev g t x := rfl

theorem ev_add (f g : TF τ) (t : Time τ) (x : Lab) : ev (f + g) t x = ev f t x + ev g t x := by
  rw [ev, map_add, bc_add_apply]; rfl

theorem ev_smul (c : ℝ) (f : TF τ) (t : Time τ) (x : Lab) : ev (c • f) t x = c * ev f t x := by
  rw [ev, map_smul, bc_smul_apply]; rfl

theorem ev_neg (f : TF τ) (t : Time τ) (x : Lab) : ev (-f) t x = -ev f t x := by
  rw [← neg_one_smul ℝ f, ev_smul, neg_one_mul]

theorem ev_sub (f g : TF τ) (t : Time τ) (x : Lab) : ev (f - g) t x = ev f t x - ev g t x := by
  rw [sub_eq_add_neg, ev_add, ev_neg, sub_eq_add_neg]

theorem ev_zero (t : Time τ) (x : Lab) : ev (0 : TF τ) t x = 0 := by
  rw [ev, map_zero, map_zero]; rfl

theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → TF τ) (t : Time τ) (x : Lab) :
    ev (∑ i ∈ s, f i) t x = ∑ i ∈ s, ev (f i) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add, ih]

theorem abs_ev_le (f : TF τ) (t : Time τ) (x : Lab) : |ev f t x| ≤ ‖f‖ :=
  (abs_apply_le _ _).trans (norm_atTime_le t f)

theorem ev_shift (v : Shifts) (f : TF τ) (t : Time τ) (x : Lab) :
    ev (shift v f) t x = ev f t (x + toLab v) := rfl

theorem tmul_shift (v : Shifts) (f g : TF τ) :
    tmul τ (shift v f) (shift v g) = shift v (tmul τ f g) :=
  TF.ext_time fun t => fmul_shift v (atTime t f) (atTime t g)

theorem norm_tmul_apply_le (f g : TF τ) : ‖tmul τ f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine TF.norm_le (by positivity) fun t => ?_
  calc ‖fmul (atTime t f) (atTime t g)‖ ≤ ‖fmul‖ * ‖atTime t f‖ * ‖atTime t g‖ :=
        fmul.le_opNorm₂ _ _
    _ ≤ 1 * ‖f‖ * ‖g‖ := by
      gcongr
      exacts [norm_fmul_le_one, norm_atTime_le t f, norm_atTime_le t g]
    _ = _ := by rw [one_mul]

theorem norm_tmul_le : ‖tmul τ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun f g => by
    rw [one_mul]; exact norm_tmul_apply_le f g

/-! ### Time jets -/

/-- A time-dependent field with two further fields that stand for its time derivatives. -/
def Jet (τ : ℝ) : Type := TF τ × TF τ × TF τ

noncomputable instance : NormedAddCommGroup (Jet τ) :=
  inferInstanceAs (NormedAddCommGroup (TF τ × TF τ × TF τ))

noncomputable instance : NormedSpace ℝ (Jet τ) :=
  inferInstanceAs (NormedSpace ℝ (TF τ × TF τ × TF τ))

instance : CompleteSpace (Jet τ) := inferInstanceAs (CompleteSpace (TF τ × TF τ × TF τ))

noncomputable instance : Shift (Jet τ) := inferInstanceAs (Shift (TF τ × TF τ × TF τ))

/-- The field itself. -/
noncomputable def d0 : Jet τ →L[ℝ] TF τ :=
  show TF τ × TF τ × TF τ →L[ℝ] TF τ from ContinuousLinearMap.fst ℝ _ _

/-- The first time derivative. -/
noncomputable def d1 : Jet τ →L[ℝ] TF τ :=
  show TF τ × TF τ × TF τ →L[ℝ] TF τ from
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The second time derivative. -/
noncomputable def d2 : Jet τ →L[ℝ] TF τ :=
  show TF τ × TF τ × TF τ →L[ℝ] TF τ from
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- A jet from its three entries. -/
def mkJet (a b c : TF τ) : Jet τ := (a, b, c)

@[simp] theorem d0_mkJet (a b c : TF τ) : d0 (mkJet a b c) = a := rfl
@[simp] theorem d1_mkJet (a b c : TF τ) : d1 (mkJet a b c) = b := rfl
@[simp] theorem d2_mkJet (a b c : TF τ) : d2 (mkJet a b c) = c := rfl

theorem Jet.ext {a b : Jet τ} (h0 : d0 a = d0 b) (h1 : d1 a = d1 b) (h2 : d2 a = d2 b) : a = b :=
  Prod.ext h0 (Prod.ext h1 h2)

theorem d0_shift (v : Shifts) (a : Jet τ) : d0 (shift v a) = shift v (d0 a) := rfl
theorem d1_shift (v : Shifts) (a : Jet τ) : d1 (shift v a) = shift v (d1 a) := rfl
theorem d2_shift (v : Shifts) (a : Jet τ) : d2 (shift v a) = shift v (d2 a) := rfl

theorem norm_d0_le (a : Jet τ) : ‖d0 a‖ ≤ ‖a‖ := le_max_left _ _
theorem norm_d1_le (a : Jet τ) : ‖d1 a‖ ≤ ‖a‖ := (le_max_left _ _).trans (le_max_right _ _)
theorem norm_d2_le (a : Jet τ) : ‖d2 a‖ ≤ ‖a‖ := (le_max_right _ _).trans (le_max_right _ _)

theorem Jet.norm_le {a : Jet τ} {C : ℝ} (h0 : ‖d0 a‖ ≤ C) (h1 : ‖d1 a‖ ≤ C) (h2 : ‖d2 a‖ ≤ C) :
    ‖a‖ ≤ C := max_le h0 (max_le h1 h2)

/-- The product of two jets, by the Leibniz rule. -/
noncomputable def mulJet (a b : Jet τ) : Jet τ :=
  mkJet (d0 a ⋆ d0 b) (d1 a ⋆ d0 b + d0 a ⋆ d1 b)
    (d2 a ⋆ d0 b + (2 : ℝ) • (d1 a ⋆ d1 b) + d0 a ⋆ d2 b)

theorem norm_mulJet_le (a b : Jet τ) : ‖mulJet a b‖ ≤ 4 * ‖a‖ * ‖b‖ := by
  have key : ∀ {f g : TF τ}, ‖f‖ ≤ ‖a‖ → ‖g‖ ≤ ‖b‖ → ‖f ⋆ g‖ ≤ ‖a‖ * ‖b‖ := fun hf hg =>
    (norm_tmul_apply_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _))
  have h0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  have h2 : ‖(2 : ℝ) • (d1 a ⋆ d1 b)‖ ≤ 2 * (‖a‖ * ‖b‖) := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (key (norm_d1_le a) (norm_d1_le b)) zero_le_two
  refine Jet.norm_le ?_ ?_ ?_ <;> rw [mulJet]
  · rw [d0_mkJet]
    linarith [key (norm_d0_le a) (norm_d0_le b)]
  · rw [d1_mkJet]
    linarith [norm_add_le (d1 a ⋆ d0 b) (d0 a ⋆ d1 b), key (norm_d1_le a) (norm_d0_le b),
      key (norm_d0_le a) (norm_d1_le b)]
  · rw [d2_mkJet]
    linarith [norm_add_le (d2 a ⋆ d0 b + (2 : ℝ) • (d1 a ⋆ d1 b)) (d0 a ⋆ d2 b),
      norm_add_le (d2 a ⋆ d0 b) ((2 : ℝ) • (d1 a ⋆ d1 b)), key (norm_d2_le a) (norm_d0_le b),
      key (norm_d0_le a) (norm_d2_le b)]

/-- The product of two jets as a bounded bilinear map. -/
noncomputable def jmul (τ : ℝ) : Jet τ →L[ℝ] Jet τ →L[ℝ] Jet τ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ mulJet
      (fun a b c => by
        refine Jet.ext ?_ ?_ ?_ <;>
          simp only [mulJet, map_add, d0_mkJet, d1_mkJet, d2_mkJet, add_apply, smul_add]
        all_goals abel)
      (fun r a b => by
        refine Jet.ext ?_ ?_ ?_ <;>
          simp only [mulJet, map_smul, d0_mkJet, d1_mkJet, d2_mkJet, smul_apply, smul_add,
            smul_comm r (2 : ℝ)])
      (fun a b c => by
        refine Jet.ext ?_ ?_ ?_ <;>
          simp only [mulJet, map_add, d0_mkJet, d1_mkJet, d2_mkJet, smul_add]
        all_goals abel)
      (fun r a b => by
        refine Jet.ext ?_ ?_ ?_ <;>
          simp only [mulJet, map_smul, d0_mkJet, d1_mkJet, d2_mkJet, smul_add,
            smul_comm r (2 : ℝ)]))
    4 norm_mulJet_le

theorem d0_jmul (a b : Jet τ) : d0 (jmul τ a b) = d0 a ⋆ d0 b := rfl

theorem d1_jmul (a b : Jet τ) : d1 (jmul τ a b) = d1 a ⋆ d0 b + d0 a ⋆ d1 b := rfl

theorem d2_jmul (a b : Jet τ) :
    d2 (jmul τ a b) = d2 a ⋆ d0 b + (2 : ℝ) • (d1 a ⋆ d1 b) + d0 a ⋆ d2 b := rfl

theorem jmul_shift (v : Shifts) (a b : Jet τ) :
    jmul τ (shift v a) (shift v b) = shift v (jmul τ a b) := by
  refine Jet.ext ?_ ?_ ?_
  · rw [d0_shift, d0_jmul, d0_jmul, d0_shift, d0_shift, tmul_shift]
  · rw [d1_shift, d1_jmul, d1_jmul, d0_shift, d0_shift, d1_shift, d1_shift, tmul_shift, tmul_shift,
      map_add]
  · rw [d2_shift, d2_jmul, d2_jmul, d0_shift, d0_shift, d1_shift, d1_shift, d2_shift, d2_shift,
      tmul_shift, tmul_shift, tmul_shift, map_add, map_add, map_smul]

theorem norm_jmul_le : ‖jmul τ‖ ≤ 4 := LinearMap.mkContinuous₂_norm_le _ (by norm_num) _

end TruthMines.BoussinesqPlaneBlowup
