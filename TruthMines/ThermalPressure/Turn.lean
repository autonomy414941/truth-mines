module

public import TruthMines.ThermalPressure.Central
public import TruthMines.WilsonWeakCoupling.Gauss
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SliceObs

/-!
# One-link translations in the full slice Hilbert space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

abbrev Edge (L : ℕ) := SliceLink (cube L)
abbrev All (L : ℕ) [NeZero L] := WilsonLinkL2 2 (Edge L)
abbrev Op (L : ℕ) [NeZero L] := State L →L[ℂ] State L

omit [NeZero L] in
theorem continuous_single (e : Edge L) :
    Continuous (fun h : Spin => (Pi.mulSingle e h : Slice L)) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = e
  · subst i
    simp only [Pi.mulSingle_eq_same]
    exact continuous_id
  simp only [Pi.mulSingle_eq_of_ne hi]
  exact continuous_const

theorem on_dense {E : Type*} [TopologicalSpace E] [T2Space E]
    {f h : All L → E} (hf : Continuous f) (hh : Continuous h)
    (he : ∀ X : C(Slice L, ℂ), f (sliceToLp X) = h (sliceToLp X)) (v : All L) :
    f v = h v := by
  have hd := ContinuousMap.toLp_denseRange ℂ (law L) ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact congrFun (hd.equalizer hf hh (funext he)) v

/-- Right translation of one link in the full kinematic Hilbert space. -/
def turn (e : Edge L) (h : Spin) : All L →L[ℂ] All L :=
  (rightRegular (law L) (Pi.mulSingle e h)).toContinuousLinearMap

theorem turn_norm (e : Edge L) (h : Spin) (v : All L) : ‖turn e h v‖ = ‖v‖ :=
  (rightRegular (law L) (Pi.mulSingle e h)).norm_map _

theorem turn_continuous (e : Edge L) (v : All L) :
    Continuous (fun h => turn e h v) :=
  (continuous_rightRegular (law L) v).comp (continuous_single e)

theorem turn_on (e : Edge L) (h : Spin) (F : C(Slice L, ℂ)) :
    turn e h (sliceToLp F) = sliceToLp (rightTranslate (Pi.mulSingle e h) F) := rfl

theorem right_mul (g h : Slice L) (v : All L) :
    rightRegular (law L) g (rightRegular (law L) h v) = rightRegular (law L) (g*h) v := by
  refine on_dense (f := fun v => rightRegular (law L) g (rightRegular (law L) h v))
    ((rightRegular _ _).continuous.comp (rightRegular _ _).continuous)
    (rightRegular _ _).continuous ?_ v
  intro F
  change sliceToLp (rightTranslate g (rightTranslate h F)) = sliceToLp (rightTranslate (g*h) F)
  congr 1
  ext U : 1
  exact congrArg F (mul_assoc U g h)

theorem turn_mul (e : Edge L) (x y : Spin) (v : All L) :
    turn e x (turn e y v) = turn e (x*y) v := by
  unfold turn
  rw [Pi.mulSingle_mul]
  exact right_mul _ _ _

theorem turn_one (e : Edge L) (v : All L) : turn e 1 v = v := by
  refine on_dense (f := turn e 1) (h := id) (turn e 1).continuous continuous_id ?_ v
  intro F
  rw [turn_on, Pi.mulSingle_one, id_eq]
  congr 1
  ext U : 1
  exact congrArg F (mul_one U)

theorem turn_pair {e f : Edge L} (h : e ≠ f) (x y : Spin) (v : All L) :
    turn e x (turn f y v) = turn f y (turn e x v) := by
  have hc := Pi.mulSingle_commute (f := fun _ : Edge L => Spin) h x y
  exact (right_mul _ _ _).trans ((congrArg (fun g => rightRegular (law L) g v) hc.eq).trans
    (right_mul _ _ _).symm)

theorem turn_inner (e : Edge L) (x : Spin) (v w : All L) :
    ⟪v, turn e x w⟫_ℂ = ⟪turn e x⁻¹ v, w⟫_ℂ := by
  have hi : ⟪turn e x⁻¹ v, turn e x⁻¹ (turn e x w)⟫_ℂ = ⟪v, turn e x w⟫_ℂ :=
    (rightRegular (law L) (Pi.mulSingle e x⁻¹)).inner_map_map _ _
  rwa [turn_mul, inv_mul_cancel, turn_one, eq_comm] at hi

theorem turn_gauge (e : Edge L) (x : Spin) (g : Gauge L) (v : All L) :
    gaugePullLp g (turn e x v) =
      turn e ((g (sliceGraphTarget e))⁻¹ * x * ((g (sliceGraphTarget e))⁻¹)⁻¹) (gaugePullLp g v) := by
  let y := (g (sliceGraphTarget e))⁻¹ * x * ((g (sliceGraphTarget e))⁻¹)⁻¹
  refine on_dense (f := fun v => gaugePullLp g (turn e x v))
    (h := fun v => turn e y (gaugePullLp g v)) ((gaugePullLp g).continuous.comp
      (turn e x).continuous) ((turn e y).continuous.comp (gaugePullLp g).continuous) ?_ v
  intro F
  rw [turn_on, gaugePullLp_toLp, gaugePullLp_toLp, turn_on]
  congr 1
  ext U : 1
  change F (sliceGauge g U * Pi.mulSingle e x) = F (sliceGauge g (U * Pi.mulSingle e y))
  congr 1
  funext i
  rw [Pi.mul_apply, sliceGauge_apply, sliceGauge_apply, Pi.mul_apply]
  by_cases hi : i = e
  · subst i
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    unfold y sliceGraphTarget
    rw [inv_inv]
    group
  rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, mul_one, mul_one]

end TruthMines.ThermalPressure
