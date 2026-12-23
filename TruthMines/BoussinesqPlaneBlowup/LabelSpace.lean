import TruthMines.BoussinesqPlaneBlowup.ShiftLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Fields on the label space

The label space is the product of the plane and a circle, which carries the fast phase. A field is
a bounded continuous function that is square integrable. Fields form a complete normed space with
translations and a bounded product.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

/-- Two labels and a phase. -/
abbrev Lab := ℝ × ℝ × UnitAddCircle

/-- The projection of the translation group to the label space. -/
def toLab : Shifts →+ Lab where
  toFun v := (v.1, v.2.1, (v.2.2 : UnitAddCircle))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_toLab : Continuous toLab :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp continuous_snd)))

instance : (volume : Measure (ℝ × UnitAddCircle)).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure UnitAddCircle)).IsAddRightInvariant

instance : (volume : Measure Lab).IsAddRightInvariant :=
  inferInstanceAs
    ((volume : Measure ℝ).prod (volume : Measure (ℝ × UnitAddCircle))).IsAddRightInvariant

theorem measurePreserving_toLab (v : Shifts) :
    MeasurePreserving (fun x : Lab => x + toLab v) volume volume :=
  measurePreserving_add_right volume (toLab v)

/-- Square integrable functions of the labels. -/
noncomputable abbrev L2Lab := Lp ℝ 2 (volume : Measure Lab)

noncomputable instance : Shift L2Lab where
  shift v := Lp.compMeasurePreservingₗᵢ ℝ (fun x : Lab => x + toLab v) (measurePreserving_toLab v)
  shift_zero f := by
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving f (measurePreserving_toLab 0)).trans ?_
    exact Filter.Eventually.of_forall fun x => by simp
  shift_add v w f := by
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving f (measurePreserving_toLab (v + w))).trans ?_
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : Lab => x + toLab w) (measurePreserving_toLab w) f)
      (measurePreserving_toLab v)
    have h2 := (measurePreserving_toLab v).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_toLab w))
    refine Filter.EventuallyEq.symm (h1.trans (h2.trans ?_))
    exact Filter.Eventually.of_forall fun x => by
      simp only [Function.comp_apply, map_add]
      rw [add_assoc]

theorem coeFn_shift_L2 (v : Shifts) (f : L2Lab) :
    ((shift v f : L2Lab) : Lab → ℝ) =ᵐ[volume] fun x => f (x + toLab v) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_toLab v)

/-- Bounded continuous functions of the labels. -/
abbrev BCLab := Lab →ᵇ ℝ

/-- Translation of labels as a continuous map. -/
def trLab (v : Shifts) : C(Lab, Lab) := ⟨fun x => x + toLab v, continuous_add_const _⟩

noncomputable instance : Shift BCLab where
  shift v :=
    { toFun := fun f => f.compContinuous (trLab v)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      norm_map' := fun f => by
        refine le_antisymm ?_ ?_
        · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
            f.norm_coe_le_norm _
        · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
          have h : f x = (f.compContinuous (trLab v)) (x - toLab v) := by
            change f x = f (x - toLab v + toLab v)
            rw [sub_add_cancel]
          rw [h]
          exact BoundedContinuousFunction.norm_coe_le_norm _ _ }
  shift_zero f := by
    ext x; change f (x + toLab 0) = f x; rw [map_zero, add_zero]
  shift_add v w f := by
    ext x; change f (x + toLab (v + w)) = f (x + toLab v + toLab w)
    rw [toLab.map_add, add_assoc]

theorem shift_BC_apply (v : Shifts) (f : BCLab) (x : Lab) : shift v f x = f (x + toLab v) := rfl

/-- Compatible pairs: a square integrable class and its bounded continuous representative. -/
def fieldSubmodule : Submodule ℝ (L2Lab × BCLab) where
  carrier := {p | (p.1 : Lab → ℝ) =ᵐ[volume] p.2}
  zero_mem' := Lp.coeFn_zero ℝ 2 volume
  add_mem' := fun {p q} hp hq => (Lp.coeFn_add p.1 q.1).trans
    (Filter.EventuallyEq.add (f := (p.1 : Lab → ℝ)) (f' := (q.1 : Lab → ℝ)) hp hq)
  smul_mem' := fun c p hp => by
    have h : (p.1 : Lab → ℝ) =ᵐ[volume] p.2 := hp
    exact (Lp.coeFn_smul c p.1).trans (h.const_smul c)

theorem isClosed_fieldSubmodule : IsClosed (fieldSubmodule : Set (L2Lab × BCLab)) := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  have h1 : Filter.Tendsto (fun n => (p n).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hq
  have h2 : Filter.Tendsto (fun n => (p n).2) Filter.atTop (nhds q.2) :=
    (continuous_snd.tendsto q).comp hq
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h4 : ∀ᵐ x, ∀ n, ((p n).1 : Lab → ℝ) x = (p n).2 x := ae_all_iff.mpr hp
  filter_upwards [h3, h4] with x hx1 hx2
  have h5 : Filter.Tendsto (fun n => (p (ns n)).2 x) Filter.atTop (nhds (q.2 x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto q.2).comp
      (h2.comp hns.tendsto_atTop)
  refine tendsto_nhds_unique hx1 (h5.congr fun n => (hx2 (ns n)).symm)

/-- Bounded continuous square integrable functions of the labels. -/
def WaveField : Type := ↥fieldSubmodule

noncomputable instance : NormedAddCommGroup WaveField :=
  inferInstanceAs (NormedAddCommGroup ↥fieldSubmodule)

noncomputable instance : NormedSpace ℝ WaveField :=
  inferInstanceAs (NormedSpace ℝ ↥fieldSubmodule)

instance : CompleteSpace WaveField :=
  isClosed_fieldSubmodule.completeSpace_coe

namespace WaveField

/-- The class of a field in `L²`. -/
noncomputable def l2 : WaveField →L[ℝ] L2Lab :=
  show ↥fieldSubmodule →L[ℝ] L2Lab from
    (ContinuousLinearMap.fst ℝ L2Lab BCLab).comp fieldSubmodule.subtypeL

/-- The bounded continuous function underlying a field. -/
noncomputable def bc : WaveField →L[ℝ] BCLab :=
  show ↥fieldSubmodule →L[ℝ] BCLab from
    (ContinuousLinearMap.snd ℝ L2Lab BCLab).comp fieldSubmodule.subtypeL

theorem l2_ae (f : WaveField) : (l2 f : Lab → ℝ) =ᵐ[volume] bc f := f.2

theorem ext {f g : WaveField} (h : ∀ x, bc f x = bc g x) : f = g := by
  have h2 : bc f = bc g := BoundedContinuousFunction.ext h
  have h1 : l2 f = l2 g := Lp.ext ((l2_ae f).trans ((l2_ae g).trans
    (Filter.Eventually.of_forall fun x => by rw [h2])).symm |>.trans
      (Filter.EventuallyEq.refl _ _))
  exact Subtype.ext (Prod.ext h1 h2)

theorem norm_eq (f : WaveField) : ‖f‖ = max ‖l2 f‖ ‖bc f‖ := rfl

theorem norm_l2_le (f : WaveField) : ‖l2 f‖ ≤ ‖f‖ := le_max_left _ _

theorem norm_bc_le (f : WaveField) : ‖bc f‖ ≤ ‖f‖ := le_max_right _ _

theorem abs_apply_le (f : WaveField) (x : Lab) : |bc f x| ≤ ‖f‖ :=
  ((bc f).norm_coe_le_norm x).trans (norm_bc_le f)

/-- A field given by a compatible pair. -/
def mk (f : L2Lab) (g : BCLab) (h : (f : Lab → ℝ) =ᵐ[volume] g) : WaveField := ⟨(f, g), h⟩

theorem l2_mk {f : L2Lab} {g : BCLab} (h : (f : Lab → ℝ) =ᵐ[volume] g) : l2 (mk f g h) = f := rfl

theorem bc_mk {f : L2Lab} {g : BCLab} (h : (f : Lab → ℝ) =ᵐ[volume] g) : bc (mk f g h) = g := rfl

noncomputable instance instShift : Shift WaveField where
  shift v :=
    { toFun := fun f => mk (shift v (l2 f)) (shift v (bc f)) <| by
        refine (coeFn_shift_L2 v (l2 f)).trans ?_
        exact (measurePreserving_toLab v).quasiMeasurePreserving.ae_eq_comp (l2_ae f)
      map_add' := fun f g => Subtype.ext
        (Prod.ext ((shift v).map_add (l2 f) (l2 g)) ((shift v).map_add (bc f) (bc g)))
      map_smul' := fun c f => Subtype.ext
        (Prod.ext ((shift v).map_smul c (l2 f)) ((shift v).map_smul c (bc f)))
      norm_map' := fun f => by
        change max ‖shift v (l2 f)‖ ‖shift v (bc f)‖ = max ‖l2 f‖ ‖bc f‖
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map] }
  shift_zero f := Subtype.ext (Prod.ext (Shift.shift_zero (l2 f)) (Shift.shift_zero (bc f)))
  shift_add v w f :=
    Subtype.ext (Prod.ext (Shift.shift_add v w (l2 f)) (Shift.shift_add v w (bc f)))

theorem l2_shift (v : Shifts) (f : WaveField) : l2 (shift v f) = shift v (l2 f) := rfl

theorem bc_shift (v : Shifts) (f : WaveField) : bc (shift v f) = shift v (bc f) := rfl

theorem bc_shift_apply (v : Shifts) (f : WaveField) (x : Lab) :
    bc (shift v f) x = bc f (x + toLab v) := rfl

end WaveField

/-- Product of a bounded continuous function and a square integrable function. -/
theorem memLp_mul (f : BCLab) (g : L2Lab) : MemLp (fun x => f x * g x) 2 (volume : Measure Lab) :=
  MemLp.of_le_mul (c := ‖f‖) (Lp.memLp g)
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

/-- Product of a bounded continuous function and a square integrable function. -/
noncomputable def mulL2 : BCLab →L[ℝ] L2Lab →L[ℝ] L2Lab :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f g => (memLp_mul f g).toLp _)
      (fun f₁ f₂ g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul (f₁ + f₂) g).coeFn_toLp, (memLp_mul f₁ g).coeFn_toLp,
          (memLp_mul f₂ g).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul f₁ g).toLp _) ((memLp_mul f₂ g).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, BoundedContinuousFunction.add_apply, add_mul])
      (fun c f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul (c • f) g).coeFn_toLp, (memLp_mul f g).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul f g).toLp _)] with x h1 h2 h4
        rw [h1, h4, Pi.smul_apply, h2, BoundedContinuousFunction.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_assoc])
      (fun f g₁ g₂ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul f (g₁ + g₂)).coeFn_toLp, (memLp_mul f g₁).coeFn_toLp,
          (memLp_mul f g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((memLp_mul f g₁).toLp _) ((memLp_mul f g₂).toLp _)] with x h1 h2 h3 h5 h4
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add])
      (fun c f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul f (c • g)).coeFn_toLp, (memLp_mul f g).coeFn_toLp,
          Lp.coeFn_smul c g, Lp.coeFn_smul c ((memLp_mul f g).toLp _)] with x h1 h2 h5 h4
        rw [h1, h4, Pi.smul_apply, h2, h5, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))
    1 (fun f g => by
      rw [one_mul]
      refine Lp.norm_le_mul_norm_of_ae_le_mul (g := g) ?_
      filter_upwards [(memLp_mul f g).coeFn_toLp] with x h1
      change ‖((memLp_mul f g).toLp _ : Lab → ℝ) x‖ ≤ _
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

theorem coeFn_mulL2 (f : BCLab) (g : L2Lab) :
    (mulL2 f g : Lab → ℝ) =ᵐ[volume] fun x => f x * g x :=
  (memLp_mul f g).coeFn_toLp

theorem norm_mulL2_le (f : BCLab) (g : L2Lab) : ‖mulL2 f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ((mulL2.le_opNorm₂ f g)).trans ?_
  gcongr
  exact (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ zero_le_one _)
    (norm_nonneg _)).trans (one_mul _).le

theorem mulL2_shift (v : Shifts) (f : BCLab) (g : L2Lab) :
    mulL2 (shift v f) (shift v g) = shift v (mulL2 f g) := by
  refine Lp.ext ?_
  have h := (measurePreserving_toLab v).quasiMeasurePreserving.ae_eq_comp (coeFn_mulL2 f g)
  filter_upwards [coeFn_mulL2 (shift v f) (shift v g), coeFn_shift_L2 v g,
    coeFn_shift_L2 v (mulL2 f g), h] with x h1 h2 h3 h4
  rw [h1, h3, h2, shift_BC_apply]
  exact h4.symm

end TruthMines.BoussinesqPlaneBlowup
