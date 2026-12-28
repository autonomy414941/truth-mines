module

public import TruthMines.Results.FiveBody.InnerMap
public import TruthMines.Results.FiveBody.DirectVolume

/-!
# Jacobi coordinates for the three remaining centers

Any two of the three centers can be paired first, independently of
the choice of the interior hierarchy. The resulting order of variables
is the one used in the angular volume estimates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

abbrev Arrangement := Equiv.Perm (Fin 3)
abbrev Three := (PairPhase × PairPhase) × PairPhase

def arrange (e : Arrangement) : Centers ≃ₗ[ℝ] Three where
  toFun z := ((z (e 0),z (e 1)),z (e 2))
  invFun z := fun i => ![z.1.1,z.1.2,z.2] (e.symm i)
  left_inv z := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [e.symm_apply_apply]
    fin_cases j <;> rfl
  right_inv z := by simp only [e.symm_apply_apply]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rearrange : Three ≃ₗ[ℝ] Three where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def collect : Three ≃ₗ[ℝ] PairPhase × Exterior where
  toFun z := (z.1.1,z.1.2.1,z.2,z.1.2.2)
  invFun z := ((z.1,(z.2.1,z.2.2.2)),z.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exterior (a b : PairMass) (e : Arrangement) : Centers ≃ₗ[ℝ] PairPhase × Exterior :=
  (arrange e).trans ((a.split.prodCongr (LinearEquiv.refl ℝ _)).trans
    (rearrange.trans ((b.split.prodCongr (LinearEquiv.refl ℝ _)).trans collect)))

theorem exterior_apply (a b : PairMass) (e : Arrangement) (z : Centers) :
    exterior a b e z =
      let c := a.combine (z (e 0)) (z (e 1))
      let y := b.relative c (z (e 2))
      (b.combine c (z (e 2)),y.1,a.relative (z (e 0)) (z (e 1)),y.2) := rfl

/-- All four Jacobi vectors and momenta, with center and total velocity. -/
def coordinates {ι : Type*} (p : Fin 5 ≃ ι) (I : Bundle ≃ₗ[ℝ] Centers × Interior)
    (a b : PairMass) (e : Arrangement) : FullPhase ι ≃ₗ[ℝ] PairPhase × Phase :=
  (pack p).trans (I.trans (((exterior a b e).prodCongr (LinearEquiv.refl ℝ _)).trans
    (LinearEquiv.prodAssoc ℝ _ _ _)))

def directOrder : Phase ≃ₗ[ℝ] DirectPhase where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option synthInstance.maxSize 4096 in
scoped instance configHaar {ι : Type*} [Fintype ι] : Measure.IsAddHaarMeasure (volume : Measure (Config ι)) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : ι => (volume : Measure Space)))
  infer_instance

end PhaseChange
end TruthMines.FiveBody
