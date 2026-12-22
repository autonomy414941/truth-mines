module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FutureObservables
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Logic.Function.DependsOn

/-!
# Spatial boundary observables for an infinite lattice

The time-zero slice contains only spatial links. A time-directed link whose
base has time zero is not fixed by the site reflection. The existing Mathlib
predicate `DependsOn` describes the coordinates; no slice law or new field
space is introduced.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.TimeZero

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- All spatial links based at time zero, with no spatial-volume restriction. -/
def spatialLinks : Set LinkZ4 := {e | e.2 ≠ 0 ∧ e.1 0 = 0}

/-- Every continuous gauge-invariant observable on the true spatial time-zero slice. -/
def algebra (G : Type*) [Group G] [TopologicalSpace G] :
    StarSubalgebra ℂ C(LinkField G,ℂ) where
  carrier := {f | GaugeInvariant f ∧ DependsOn (fun u => f u) spatialLinks}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  one_mem' := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨fun g u => congrArg₂ (·+·) (hf.1 g u) (hg.1 g u),
    fun _ _ huv => congrArg₂ (·+·) (hf.2 huv) (hg.2 huv)⟩
  mul_mem' := fun hf hg => ⟨fun g u => congrArg₂ (·*·) (hf.1 g u) (hg.1 g u),
    fun _ _ huv => congrArg₂ (·*·) (hf.2 huv) (hg.2 huv)⟩
  algebraMap_mem' := fun _ => ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  star_mem' := fun hf => ⟨fun g u => congrArg star (hf.1 g u),
    fun _ _ huv => congrArg star (hf.2 huv)⟩

/-- Scalar continuous changes of an observable still depend on precisely the same
slice and respect the actual gauge transformations. -/
theorem comp_mem (f : algebra G) (a : C(ℂ,ℂ)) : a.comp f.val ∈ algebra G :=
  ⟨fun g u => congrArg a (f.property.1 g u),
   fun _ _ h => congrArg a (f.property.2 h)⟩

omit [TopologicalSpace G] in
/-- Site reflection fixes every link used by the boundary, pointwise. -/
theorem reflection_spatial (u : LinkField G) (e : LinkZ4) (he : e ∈ spatialLinks) :
    reflection u e = u e := by
  rcases e with ⟨x,i⟩
  obtain ⟨hi,ht⟩ := he
  change i ≠ 0 at hi
  change x 0 = 0 at ht
  have h : reflectSite x = x := by
    ext j
    by_cases hj : j = 0
    · subst j; simp [reflectSite,ht]
    · simp [reflectSite, Function.update_of_ne hj]
  simp [reflection,hi,h]

theorem reflection_apply (f : algebra G) (u : LinkField G) : f.val (reflection u) = f.val u :=
  f.property.2 (reflection_spatial u)

/-- In particular every boundary observable belongs to the original future domain. -/
def toFuture (f : algebra G) : futureObservables G :=
  ⟨f.val,f.property.1,0,fun _ _ h => f.property.2 fun e he =>
    h e (by rw [he.2]) (by rw [he.2]; norm_num)⟩

/-- Boundary multiplication preserves each existing bounded future time window. -/
def multiplyFuture (f : algebra G) : futureObservables G →ₗ[ℂ] futureObservables G where
  toFun h := ⟨f.val * h.val, fun g u => congrArg₂ (·*·) (f.property.1 g u) (h.property.1 g u),
    by
      obtain ⟨b,hb⟩ := h.property.2
      refine ⟨b,fun u v huv => congrArg₂ (·*·) (f.property.2 ?_) (hb u v huv)⟩
      intro e he
      exact huv e (by rw [he.2]) (by rw [he.2]; positivity)⟩
  map_add' h k := Subtype.ext (mul_add _ _ _)
  map_smul' z h := by
    apply Subtype.ext
    ext u
    change f.val u * (z * h.val u) = z * (f.val u * h.val u)
    ring

end TruthMines.Core.MeasureTheory.GaugeTheory.TimeZero
