module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSliceObservables

/-!
# Spatial Wilson words with shared boundary slices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader


/-- Continuous gauge-invariant function of one spatial slice. -/
def SliceObs (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N : ℕ) :=
  {F : C(SliceSpace S N, ℂ) // ∀ g U, F (sliceGauge g U) = F U}

variable {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}

namespace SliceObs

instance : One (SliceObs S N) := ⟨⟨1, fun _ _ => rfl⟩⟩
instance : Mul (SliceObs S N) := ⟨fun f g => ⟨f.1 * g.1,
  fun u x => by simp only [ContinuousMap.mul_apply, f.2, g.2]⟩⟩
instance : Star (SliceObs S N) :=
  ⟨fun f => ⟨star f.1, starSliceObservable_gauge _ f.2⟩⟩

/-- The physical spatial multiplication operator. -/
def M (f : SliceObs S N) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  physicalSliceMultiplier f.1 f.2

@[simp] theorem M_one : M (1 : SliceObs S N) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [physicalSliceMultiplier_apply_ae (1 : SliceObs S N).1
    (1 : SliceObs S N).2 v] with x hx
  exact hx.trans (one_mul _)

@[simp] theorem M_mul (f g : SliceObs S N) : M (f*g) = M f * M g := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [physicalSliceMultiplier_apply_ae (f*g).1 (f*g).2 v,
    physicalSliceMultiplier_apply_ae f.1 f.2 (M g v),
    physicalSliceMultiplier_apply_ae g.1 g.2 v] with x hfg hf hg
  refine hfg.trans (Eq.trans ?_ hf.symm)
  change f.1 x * g.1 x * _ = f.1 x * (physicalSliceMultiplier g.1 g.2 v).1 x
  rw [hg, mul_assoc]

@[simp] theorem M_star (f : SliceObs S N) : M (star f) = star (M f) :=
  (physicalSliceMultiplier_adjoint f.1 f.2).symm

/-- A list of multipliers with one transfer after each multiplier. -/
def steps (β : ℝ) (l : List (SliceObs S N)) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (l.map (fun f => M f * spatialPhysicalWilsonTransfer β)).prod

@[simp] theorem steps_nil (β : ℝ) :
    steps β ([] : List (SliceObs S N)) = 1 := rfl

@[simp] theorem steps_cons (β : ℝ) (f : SliceObs S N) (l : List (SliceObs S N)) :
    steps β (f :: l) = M f * spatialPhysicalWilsonTransfer β * steps β l := rfl

@[simp] theorem steps_append (β : ℝ) (l k : List (SliceObs S N)) :
    steps β (l ++ k) = steps β l * steps β k := by
  simp [steps, List.prod_append]

@[simp] theorem steps_free (β : ℝ) (n : ℕ) :
    steps β (List.replicate n (1 : SliceObs S N)) = spatialPhysicalWilsonTransfer β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

end SliceObs

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

