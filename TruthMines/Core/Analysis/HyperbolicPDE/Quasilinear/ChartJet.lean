module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Coordinate first derivatives and Hessian symmetry on the real spacetime chart -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
local notation "Spacetime" => EuclideanSpace ℝ (Fin 4)

/-- All first coordinate derivatives of a field, using the genuine Fréchet derivative. -/
def chartJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Spacetime → F) (x : Spacetime) (a : Fin 4) : F :=
  fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))

local notation "ST" => EuclideanSpace ℝ (Fin 4)
private abbrev ej (i:Fin 4) : ST := EuclideanSpace.single i (1:ℝ)
private abbrev part {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a:Fin 4) (f:ST→F) : ST→F := fun x=>chartJet f x a

/-- Coordinate Hessian symmetry for any real normed-vector-valued field on the spacetime chart. -/
theorem chartJet_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:ST→F} {x:ST} (h:ContDiffAt ℝ 2 f x) (a b:Fin 4) :
    chartJet (fun y=>chartJet f y b) x a=chartJet (fun y=>chartJet f y a) x b := by
  have d := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have ev (i j:Fin 4) : part i (part j f) x=fderiv ℝ (fderiv ℝ f) x (ej i) (ej j) := by
    let l := ContinuousLinearMap.apply ℝ F (ej j)
    change fderiv ℝ (l ∘ fderiv ℝ f) x (ej i)=_
    rw [(l.hasFDerivAt.comp x d.hasFDerivAt).fderiv]
    rfl
  change part a (part b f) x=part b (part a f) x
  rw [ev,ev]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
