module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Continuation
public import Mathlib.Analysis.Meromorphic.Complex
public import Mathlib.Data.Fin.Tuple.Basic
/-! # Statement of the two real spherical Stade evaluations

The integrands use the actual Whittaker functions on positive real diagonal
matrices. Logarithmic simple-root variables have product Lebesgue measure,
i.e. multiplicative measure in the positive variables. The explicit factor
is the quotient-Haar convention in Ishii--Stade, Proposition 2.1. The
positive diagonal is shared by the two opposite Whittaker characters; in
particular no complex conjugation of independent spectral parameters occurs.

The terminal group theorem in `GroupStade` identifies these coordinate
integrals with the actual quotient integrals as well as the gamma product.
-/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

/-- In root coordinates, the i-th actual diagonal entry is the product of
all positive simple-root coordinates from i to the end. -/
def logTorus {n:ℕ}(t:Fin n→ℝ):Gn n ℝ :=
  Gn.diag (fun i=>Units.mk0 (Real.exp (∑j∈Finset.Ici i,t j)) (Real.exp_pos _).ne')

def rootHaarWeight {m:ℕ}(z:ℂ)(t:Fin m→ℝ):ℂ :=
  Complex.exp (∑i:Fin m,((i.val:ℂ)+1)*(z-((m:ℂ)-((i.val:ℂ)+1)))*(t i:ℂ))

def realRankinFactor {m n:ℕ}(a:Fin n→ℂ)(b:Fin m→ℂ)(s:ℂ):ℂ :=
  ∏i:Fin n,∏j:Fin m,Complex.Gammaℝ (s+a i+b j)

def pairPositive {m n:ℕ}(a:Fin n→ℂ)(b:Fin m→ℂ)(s:ℂ):Prop :=
  ∀i j,0<(s+a i+b j).re

def equalRankKernel (W:RealSphericalFamily){r:ℕ}(a b:Fin (r+1)→ℂ)(s:ℂ)(t:Fin (r+1)→ℝ):ℂ :=
  W (r+1) a (logTorus t)*W (r+1) b (logTorus t)*
  (Real.exp (-Real.pi*(Real.exp (t (Fin.last r)))^2):ℂ)*rootHaarWeight s t

def adjacentRankKernel (W:RealSphericalFamily){m:ℕ}(a:Fin (m+1)→ℂ)(b:Fin m→ℂ)
    (s:ℂ)(t:Fin m→ℝ):ℂ :=
  W (m+1) a (logTorus (Fin.snoc t 0))*W m b (logTorus t)*rootHaarWeight (s-1/2) t

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
