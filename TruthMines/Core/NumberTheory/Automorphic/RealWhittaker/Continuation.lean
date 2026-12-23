module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Jacquet
public import Mathlib.Analysis.Analytic.Basic
/-! # The entire continuation of the normalized real spherical Jacquet integral -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

abbrev RealSphericalFamily :=
  (n:ℕ) → (Fin n→ℂ) → Gn n ℝ → ℂ

/-- A genuine entire-in-spectrum continuation is required, not the value of
a total Bochner integral outside absolute convergence. -/
def ExtendsChamberJacquet (W:RealSphericalFamily):Prop :=
  (∀n,genuine n) where
    genuine (n:ℕ):Prop :=
      (∀g:Gn n ℝ,AnalyticOnNhd ℂ (fun a=>W n a g) Set.univ) ∧
      (∀(a:Fin n→ℂ),StrictAnti (fun i=>(a i).re) → ∀g:Gn n ℝ,
        Integrable (jacquetIntegrand a g) ∧ W n a g=sphericalWhittaker a g) ∧
      (∀(a:Fin n→ℂ)(u:inversionUnipotent ℝ (Fin.revPerm (n:=n)))(g:Gn n ℝ),
        W n a (u.val*g)=(realGenericCharacter n u:ℂ)*W n a g) ∧
      (∀(a:Fin n→ℂ)(g k:Gn n ℝ),
        (k:Matrix (Fin n) (Fin n) ℝ)∈Matrix.orthogonalGroup (Fin n) ℝ → W n a (g*k)=W n a g)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
