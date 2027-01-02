/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Native diagonal base curvature of a split cylinder

The metric here is the two-dimensional meridional and longitudinal
block, in coordinate order `(z,x)`. Its curvature is not the
curvature of the transverse sphere. All derivatives are those of
the actual metric on an open principal chart.
-/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- The literal diagonal base block of (8.8). -/
def splitDiagonalMetric (R₂:ℝ)(α f:ℝ→ℝ)(p:OrbitPlane):Matrix OrbitSlot OrbitSlot ℝ :=
  Matrix.diagonal ![R₂/f p.1,(α p.1)^2]

/-- The Levi-Civita coefficients of the diagonal block, upper index first. -/
def splitDiagonalSymbols (R₂:ℝ)(α f:ℝ→ℝ)(z:ℝ)(k i j:OrbitSlot):ℝ :=
  if k=0 then
    if i=0 ∧ j=0 then -(deriv f z)/(2*f z)
    else if i=1 ∧ j=1 then -(f z*α z*deriv α z)/R₂ else 0
  else if i≠j then deriv α z/α z else 0

/-- Gaussian curvature of the base block, not of the transverse sphere. -/
def splitDiagonalBaseCurvature (R₂:ℝ)(α f:ℝ→ℝ)(z:ℝ):ℝ :=
  -(f z*deriv (deriv α) z+deriv f z*deriv α z/2)/(R₂*α z)

private theorem split_partial_fst {F:ℝ→ℝ}{p:OrbitPlane}
    (hF:DifferentiableAt ℝ F p.1)(k:OrbitSlot):
    Coordinate.partialAlong planarBasis k (fun w:OrbitPlane=>F w.1) p =
      if k=0 then deriv F p.1 else 0 := by
  have d:HasFDerivAt (fun w:OrbitPlane=>F w.1)
      ((fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hF.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold Coordinate.partialAlong
  rw [d.fderiv]
  fin_cases k
  · rfl
  · simp [planarBasis]

theorem splitDiagonal_inverse {R₂:ℝ}{α f:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (hR:0<R₂)(hα:∀z∈Ioo (-1:ℝ) 1,0<α z)(hf:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O){p:OrbitPlane}(hp:p∈O):
    (g p)⁻¹=Matrix.diagonal ![f p.1/R₂,((α p.1)^2)⁻¹] := by
  have hz:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have A:=hα _ hz
  have F:=hf _ hz
  rw [hg hp]
  apply Matrix.inv_eq_left_inv
  rw [splitDiagonalMetric,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    field_simp [hR.ne',A.ne',F.ne']

private theorem splitDiagonal_metric_partial {R₂:ℝ}{α f:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O){p:OrbitPlane}(hp:p∈O)
    (k i j:OrbitSlot):
    Coordinate.partialAlong planarBasis k (fun w=>g w i j) p =
      if k=0 then (Matrix.diagonal ![-R₂*deriv f p.1/(f p.1)^2,
        2*α p.1*deriv α p.1] : Matrix OrbitSlot OrbitSlot ℝ) i j else 0 := by
  have hz:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have da: DifferentiableAt ℝ α p.1 :=
    (hα.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have df: DifferentiableAt ℝ f p.1 :=
    (hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have E : (fun w=>g w i j) =ᶠ[𝓝 p] fun w=>splitDiagonalMetric R₂ α f w i j := by
    filter_upwards [Oo.mem_nhds hp] with w hw
    rw [hg hw]
  unfold Coordinate.partialAlong at *
  rw [E.fderiv_eq]
  have dz:(f p.1)≠0:=(Fpos _ hz).ne'
  have D1:deriv (fun t=>R₂/f t) p.1 = -R₂*deriv f p.1/(f p.1)^2 := by
    exact deriv_const_div R₂ df dz
  have D2:deriv (fun t=>α t^2) p.1 = 2*α p.1*deriv α p.1 := by
    rw [deriv_fun_pow da]
    norm_num
  have P1:=split_partial_fst ((differentiableAt_const R₂).div df dz) k
  have P2:=split_partial_fst (da.pow 2) k
  change fderiv ℝ (fun w:OrbitPlane=>R₂/f w.1) p (planarBasis k) =
    (if k=0 then deriv (fun t=>R₂/f t) p.1 else 0) at P1
  change fderiv ℝ (fun w:OrbitPlane=>α w.1^2) p (planarBasis k) =
    (if k=0 then deriv (fun t=>α t^2) p.1 else 0) at P2
  rw [D1] at P1
  rw [D2] at P2
  fin_cases i <;> fin_cases j
  · simpa [splitDiagonalMetric,Matrix.diagonal_apply] using P1
  · simp [splitDiagonalMetric,Matrix.diagonal_apply]
  · simp [splitDiagonalMetric,Matrix.diagonal_apply]
  · simpa [splitDiagonalMetric,Matrix.diagonal_apply] using P2

/-- Actual native Christoffel coefficients on the open chart. -/
theorem splitDiagonal_christoffel {R₂:ℝ}{α f:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))
    (hR:0<R₂)
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Apos:∀z∈Ioo (-1:ℝ) 1,0<α z)(Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O){p:OrbitPlane}(hp:p∈O)
    (k i j:OrbitSlot):
    Coordinate.christoffel (Coordinate.partialAlong planarBasis) g p k i j =
      splitDiagonalSymbols R₂ α f p.1 k i j := by
  have hz:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have A:=Apos _ hz
  have F:=Fpos _ hz
  simp only [Coordinate.christoffel,splitDiagonal_inverse hR Apos Fpos hO hg hp,
    splitDiagonal_metric_partial Oo hO hα hf Fpos hg hp,Fin.sum_univ_two]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [splitDiagonalSymbols] <;>
    field_simp [hR.ne',A.ne',F.ne']

private def splitDiagonalSymbolRate (R₂:ℝ)(α f:ℝ→ℝ)(z:ℝ)(k i j:OrbitSlot):ℝ :=
  if k=0 then
    if i=0 ∧ j=0 then -(deriv (deriv f) z*f z-(deriv f z)^2)/(2*(f z)^2)
    else if i=1 ∧ j=1 then
      -(deriv f z*α z*deriv α z+f z*(deriv α z)^2+f z*α z*deriv (deriv α) z)/R₂
    else 0
  else if i≠j then (deriv (deriv α) z*α z-(deriv α z)^2)/(α z)^2 else 0

private theorem splitDiagonalSymbols_deriv {R₂:ℝ}{α f:ℝ→ℝ}
    (hR:0<R₂)(hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))
    (hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1)){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1)
    (A:0<α z)(F:0<f z)(k i j:OrbitSlot):
    HasDerivAt (fun t=>splitDiagonalSymbols R₂ α f t k i j)
      (splitDiagonalSymbolRate R₂ α f z k i j) z := by
  have da: DifferentiableAt ℝ α z :=
    (hα.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have df: DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have dda: DifferentiableAt ℝ (deriv α) z :=
    ((hα.deriv_of_isOpen isOpen_Ioo (m:=1) (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have ddf: DifferentiableAt ℝ (deriv f) z :=
    ((hf.deriv_of_isOpen isOpen_Ioo (m:=1) (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have H0:HasDerivAt (fun t=>-(deriv f t)/(2*f t))
      (-(deriv (deriv f) z*f z-(deriv f z)^2)/(2*(f z)^2)) z := by
    convert (ddf.hasDerivAt.neg.div (df.hasDerivAt.const_mul 2) (by positivity)) using 1
    simp only [Pi.neg_apply]
    field_simp [F.ne']
    ring
  have H1:HasDerivAt (fun t=>-(f t*α t*deriv α t)/R₂)
      (-(deriv f z*α z*deriv α z+f z*(deriv α z)^2+f z*α z*deriv (deriv α) z)/R₂) z := by
    convert (((df.hasDerivAt.mul da.hasDerivAt).mul dda.hasDerivAt).neg.div_const R₂) using 1
    simp only [Pi.mul_apply]
    ring
  have H2:HasDerivAt (fun t=>deriv α t/α t)
      ((deriv (deriv α) z*α z-(deriv α z)^2)/(α z)^2) z := by
    convert dda.hasDerivAt.div da.hasDerivAt A.ne' using 1
    ring
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first
    | simpa [splitDiagonalSymbols,splitDiagonalSymbolRate] using H0
    | simpa [splitDiagonalSymbols,splitDiagonalSymbolRate] using H1
    | simpa [splitDiagonalSymbols,splitDiagonalSymbolRate] using H2
    | simpa [splitDiagonalSymbols,splitDiagonalSymbolRate] using (hasDerivAt_const z (0:ℝ))

private theorem splitDiagonal_christoffel_partial {R₂:ℝ}{α f:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))
    (hR:0<R₂)
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Apos:∀z∈Ioo (-1:ℝ) 1,0<α z)(Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O){p:OrbitPlane}(hp:p∈O)
    (d k i j:OrbitSlot):
    Coordinate.partialAlong planarBasis d
      (fun w=>Coordinate.christoffel (Coordinate.partialAlong planarBasis) g w k i j) p =
      if d=0 then splitDiagonalSymbolRate R₂ α f p.1 k i j else 0 := by
  have E:(fun w=>Coordinate.christoffel (Coordinate.partialAlong planarBasis) g w k i j)=ᶠ[𝓝 p]
      fun w=>splitDiagonalSymbols R₂ α f w.1 k i j := by
    filter_upwards [Oo.mem_nhds hp] with w hw
    exact splitDiagonal_christoffel Oo hO hR hα hf Apos Fpos hg hw k i j
  have hz:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have H:=splitDiagonalSymbols_deriv hR hα hf hz (Apos _ hz) (Fpos _ hz) k i j
  have L:=split_partial_fst H.differentiableAt d
  rw [H.deriv] at L
  unfold Coordinate.partialAlong at *
  rw [E.fderiv_eq]
  exact L

/-- The Ricci tensor computed with the actual native Christoffel
germs equals the base Gaussian curvature times the literal metric. -/
theorem splitDiagonal_ricci {R₂:ℝ}{α f:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))
    (hR:0<R₂)
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Apos:∀z∈Ioo (-1:ℝ) 1,0<α z)(Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O){p:OrbitPlane}(hp:p∈O)
    (i j:OrbitSlot):
    Coordinate.ricci
      (Coordinate.riemann (Coordinate.partialAlong planarBasis)
        (Coordinate.christoffel (Coordinate.partialAlong planarBasis) g)) p i j =
      splitDiagonalBaseCurvature R₂ α f p.1*g p i j := by
  have hz:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have A:=Apos _ hz
  have F:=Fpos _ hz
  simp only [Coordinate.ricci,Coordinate.riemann,
    splitDiagonal_christoffel_partial Oo hO hR hα hf Apos Fpos hg hp,
    splitDiagonal_christoffel Oo hO hR hα hf Apos Fpos hg hp,
    Fin.sum_univ_two,hg hp]
  fin_cases i <;> fin_cases j <;>
    simp [splitDiagonalMetric,splitDiagonalSymbols,splitDiagonalSymbolRate,
      splitDiagonalBaseCurvature] <;>
    field_simp [hR.ne',A.ne',F.ne'] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
