module

public import TruthMines.Results.FiveBody.BinaryMap
public import TruthMines.Results.FiveBody.NewtonOccupation
public import TruthMines.Results.FiveBody.TripleVolume
public import TruthMines.Results.FiveBody.System

/-!
# The two interior groupings of five ordered labels

In the first grouping the third particle joins the first binary.
In the second grouping the last two particles form another binary.
Either choice leaves three centers with velocities and two internal
Jacobi vectors with momenta.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

abbrev Bundle := (PairPhase × PairPhase) × PairPhase × (PairPhase × PairPhase)
abbrev Centers := Fin 3 → PairPhase

def unpack (z : Bundle) : Fin 5 → PairPhase :=
  ![z.1.1,z.1.2,z.2.1,z.2.2.1,z.2.2.2]

def pack {ι : Type*} (e : Fin 5 ≃ ι) : FullPhase ι ≃ₗ[ℝ] Bundle where
  toFun z :=
    (((z.1 (e 0),z.2 (e 0)),(z.1 (e 1),z.2 (e 1))),
      (z.1 (e 2),z.2 (e 2)),(z.1 (e 3),z.2 (e 3)),(z.1 (e 4),z.2 (e 4)))
  invFun z := (fun i => (unpack z (e.symm i)).1,fun i => (unpack z (e.symm i)).2)
  left_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      obtain ⟨j,rfl⟩ := e.surjective i <;> simp only [e.symm_apply_apply] <;> fin_cases j <;> rfl
  right_inv z := by simp only [e.symm_apply_apply]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def regroup : Bundle ≃ₗ[ℝ] Bundle where
  toFun z := ((z.1.1,z.2.1),z.1.2,z.2.2)
  invFun z := ((z.1.1,z.2.1),z.1.2,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gatherTriple : Bundle ≃ₗ[ℝ] (Centers × Interior) where
  toFun z := (![z.1.1,z.2.2.1,z.2.2.2],z.1.2,z.2.1)
  invFun z := ((z.1 0,z.2.1),z.2.2,z.1 1,z.1 2)
  left_inv _ := rfl
  right_inv z := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_add' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

def gatherTwo : Bundle ≃ₗ[ℝ] (Centers × Interior) where
  toFun z := (![z.1.1,z.2.1,z.2.2.1],z.2.2.2,z.1.2)
  invFun z := ((z.1 0,z.2.2),z.1 1,z.1 2,z.2.1)
  left_inv _ := rfl
  right_inv z := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_add' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

def oneTriple (m : Masses) : Bundle ≃ₗ[ℝ] (Centers × Interior) :=
  (m.pair.split.prodCongr (LinearEquiv.refl ℝ _)).trans
    (regroup.trans ((m.triple.split.prodCongr (LinearEquiv.refl ℝ _)).trans gatherTriple))

def twoBinaries (m : Masses) : Bundle ≃ₗ[ℝ] (Centers × Interior) :=
  (m.pair.split.prodCongr ((LinearEquiv.refl ℝ _).prodCongr m.outer.split)).trans gatherTwo

theorem oneTriple_apply (m : Masses) (a b c d e : PairPhase) :
    oneTriple m ((a,b),c,d,e) =
      (![m.triple.combine (m.pair.combine a b) c,d,e],
       m.triple.relative (m.pair.combine a b) c,m.pair.relative a b) := rfl

theorem twoBinaries_apply (m : Masses) (a b c d e : PairPhase) :
    twoBinaries m ((a,b),c,d,e) =
      (![m.pair.combine a b,c,m.outer.combine d e],m.outer.relative d e,m.pair.relative a b) := rfl

end PhaseChange
end TruthMines.FiveBody
