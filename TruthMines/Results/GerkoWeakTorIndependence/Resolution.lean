module

public import TruthMines.Results.GerkoWeakTorIndependence.Algebra
public import TruthMines.Core.RingTheory.PeriodicResolution
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex

open TruthMines.Core.RingTheory.PeriodicResolution

abbrev unitR := TruthMines.Core.RingTheory.PeriodicResolution.unitR R

abbrev A := quotientObj x
abbrev B := quotientObj y

def P : ProjectiveResolution A := perResolution x x_sq ann_x
def Q : ProjectiveResolution B := perResolution y y_sq ann_y

/-- The third quotient: the actual S-module, restricted along the
projection of the trivial square-zero extension. -/
def projection : R →+* S where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Module R S := Module.compHom S projection

abbrev C := ModuleCat.of R S

@[simp] theorem actionS (r : R) (s : S) : r • s = r.fst*s := rfl

end TruthMines.Results.GerkoWeakTorIndependence
