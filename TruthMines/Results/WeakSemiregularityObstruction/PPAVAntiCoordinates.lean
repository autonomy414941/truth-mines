module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false





section AntiCoordinates

open Set.powersetCard

variable {g : ℕ}
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)

local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

/-- The determinant of conjugate complex coordinates, as a genuinely
real-multilinear alternating covector. This is the inverse of coefficient
evaluation in an antiholomorphic coordinate basis. -/
private def ttAntiDetRaw (B : Module.Basis (Fin g) ℂ PV) (k : ℕ)
    (s : Set.powersetCard (Fin g) k) : Alt k PV :=
  let P : PV →ₗ[ℝ] (Fin k→ℂ) :=
    LinearMap.pi fun j => Complex.conjCLE.toLinearMap.comp
      ((B.coord (ofFinEmbEquiv.symm s j)).restrictScalars ℝ)
  let D : (Fin k → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  altOfLinear
    { ((D.toMultilinearMap.restrictScalars ℝ).compLinearMap fun _=>P) with
      map_eq_zero_of_eq' := fun v i j h hij =>
        D.map_eq_zero_of_eq (fun q=>P (v q)) (congrArg P h) hij }

private theorem ttAntiDetRaw_eval (B : Module.Basis (Fin g) ℂ PV) (k : ℕ)
    (s : Set.powersetCard (Fin g) k) (v : Fin k→PV) :
    ttAntiDetRaw B k s v =
      (Matrix.of fun i j => (starRingEnd ℂ)
        (B.coord (ofFinEmbEquiv.symm s j) (v i))).det := rfl

private theorem ttAntiDetRaw_weight (B : Module.Basis (Fin g) ℂ PV) (k : ℕ)
    (s : Set.powersetCard (Fin g) k) :
    K (ttAntiDetRaw B k s)=weight k 0 • ttAntiDetRaw B k s := by
  apply (hodgeWeight_iff_rotationCharacter _ 0).2
  intro v t
  rw [ttAntiDetRaw_eval,ttAntiDetRaw_eval]
  have hm : (Matrix.of fun i j =>
      (starRingEnd ℂ) (B.coord (ofFinEmbEquiv.symm s j) (rotateSlots v t i))) =
      (Complex.exp (-(t:ℂ)*Complex.I)) •
        (Matrix.of fun i j => (starRingEnd ℂ) (B.coord (ofFinEmbEquiv.symm s j) (v i))) := by
    ext i j
    change (starRingEnd ℂ) (B.coord (ofFinEmbEquiv.symm s j) (rotateSlots v t i))=_
    rw [show rotateSlots v t i=Complex.exp (t • Complex.I) • v i by rfl,map_smul,smul_eq_mul,map_mul]
    congr 1
    change (starRingEnd ℂ) (Complex.exp (t • Complex.I))=_
    rw [←Complex.exp_conj]
    congr 1
    simp [Complex.real_smul,Complex.conj_I]
  rw [hm,Matrix.det_smul,Fintype.card_fin,←Complex.exp_nat_mul]
  congr 1
  simp [weight,Complex.real_smul]
  ring

private def ttAntiDet (B : Module.Basis (Fin g) ℂ PV) (k : ℕ)
    (s : Set.powersetCard (Fin g) k) : torusPureCovectors (E:=PV) 0 k :=
  ⟨cast (congrArg (fun n=>Alt n PV) (Nat.zero_add k).symm) (ttAntiDetRaw B k s),by
    apply (mem_torusPureCovectors_iff 0 k _).2
    apply (hodgeWeight_iff_rotationCharacter _ 0).2
    intro v t
    rw [covector_cast_eval (Nat.zero_add k).symm (ttAntiDetRaw B k s),
      covector_cast_eval (Nat.zero_add k).symm (ttAntiDetRaw B k s)]
    rw [show weight (0+k) 0=weight k 0 by rw [Nat.zero_add]]
    have h := (hodgeWeight_iff_rotationCharacter _ 0).1 (ttAntiDetRaw_weight B k s)
        (v ∘ finCongr (Nat.zero_add k).symm) t
    exact h⟩

private def ttAntiEval (B : Module.Basis (Fin g) ℂ PV) (k : ℕ) :
    torusPureCovectors (E:=PV) 0 k →ₗ[ℂ] (Set.powersetCard (Fin g) k→ℂ) where
  toFun ξ s := ξ.val (fun j=>B (ofFinEmbEquiv.symm s (Fin.cast (Nat.zero_add k) j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ttAntiDet_eval (B : Module.Basis (Fin g) ℂ PV) (k : ℕ)
    (s t : Set.powersetCard (Fin g) k) :
    ttAntiEval B k (ttAntiDet B k s) t=if s=t then 1 else 0 := by
  change (cast (congrArg (fun n=>Alt n PV) (Nat.zero_add k).symm) (ttAntiDetRaw B k s))
    (fun j=>B (ofFinEmbEquiv.symm t (Fin.cast (Nat.zero_add k) j)))=_
  rw [covector_cast_eval (Nat.zero_add k).symm (ttAntiDetRaw B k s)]
  have he : (fun j : Fin (0+k)=>B (ofFinEmbEquiv.symm t (Fin.cast (Nat.zero_add k) j))) ∘
      finCongr (Nat.zero_add k).symm = fun j : Fin k=>B (ofFinEmbEquiv.symm t j) := by
    funext j
    exact congrArg (fun i : Fin k=>B (ofFinEmbEquiv.symm t i)) (Fin.ext rfl)
  rw [he,ttAntiDetRaw_eval]
  have hm : (Matrix.of fun i j => (starRingEnd ℂ)
      (B.coord (ofFinEmbEquiv.symm s j) (B (ofFinEmbEquiv.symm t i)))) =
      Matrix.of fun i j => B.coord (ofFinEmbEquiv.symm s j) (B (ofFinEmbEquiv.symm t i)) := by
    ext i j
    simp only [Matrix.of_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  rw [hm,←exteriorPower.ιMultiDual_apply_ιMulti]
  change exteriorPower.ιMultiDual ℂ k B s (exteriorPower.ιMulti_family ℂ k B t)=_
  split_ifs with h
  · subst t; exact exteriorPower.ιMultiDual_apply_diag ℂ k B s
  · exact exteriorPower.ιMultiDual_apply_nondiag ℂ k B s t h

private theorem ttAntiEval_surj (B : Module.Basis (Fin g) ℂ PV) (k : ℕ) :
    Function.Surjective (ttAntiEval B k) := by
  intro f
  refine ⟨∑ s, f s • ttAntiDet B k s,?_⟩
  ext t
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ttAntiDet_eval,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private def ttAntiWedgeBasis (B : Module.Basis (Fin g) ℂ PV) (k : ℕ) :
    Module.Basis (Set.powersetCard (Fin g) k) ℂ
      (torusPureCovectors (E:=PV) 0 k) :=
  (((Pi.basisFun ℂ (Fin g)).map (coordAntiCovectorEquiv B)).exteriorPower k).map
    ((antiPowerToDolbeaultEquiv L₀ k).trans (torusDolbeaultEquiv L₀ 0 k).symm)

private def ttAntiCoeffEquiv (B : Module.Basis (Fin g) ℂ PV) (k : ℕ) :
    torusPureCovectors (E:=PV) 0 k ≃ₗ[ℂ] (Set.powersetCard (Fin g) k→ℂ) := by
  letI : FiniteDimensional ℂ (torusPureCovectors (E:=PV) 0 k) :=
    Module.Finite.of_basis (ttAntiWedgeBasis B k)
  have hd : Module.finrank ℂ (torusPureCovectors (E:=PV) 0 k)=
      Module.finrank ℂ (Set.powersetCard (Fin g) k→ℂ) := by
    rw [Module.finrank_eq_card_basis (ttAntiWedgeBasis B k),
      Module.finrank_eq_card_basis (Pi.basisFun ℂ (Set.powersetCard (Fin g) k))]
  exact LinearEquiv.ofBijective (ttAntiEval B k)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
      (ttAntiEval_surj B k),ttAntiEval_surj B k⟩

end AntiCoordinates

section CentralCoordinateDifferential

local notation "PV" => AbelianCover 3

private def ttNormalizedCoordinateEquiv : PV ≃L[ℂ] PV where
  toLinearEquiv :=
    { ppavZCoord.toLinearMap with
      invFun := d5ZCoordInv
      left_inv := d5ZCoord_left_inv
      right_inv := d5ZCoord_right_inv }
  continuous_toFun := ppavZCoord.continuous
  continuous_invFun := d5ZCoordInv.continuous

private def ttNormalizedBasis : Module.Basis (Fin 3) ℂ PV :=
  (Pi.basisFun ℂ (Fin 3)).map ttNormalizedCoordinateEquiv.symm.toLinearEquiv

private theorem ttNormalizedBasis_apply (j : Fin 3) :
    ttNormalizedBasis j=d5ZCoordInv (Pi.single j 1) := by
  change d5ZCoordInv ((Pi.basisFun ℂ (Fin 3)) j)=_
  congr 1
  exact Pi.basisFun_apply _ _ _

private def ttEvalCovectorCLM {g k : ℕ} (v : Fin k→AbelianCover g) :
    Alt k (AbelianCover g)→L[ℝ]ℂ :=
  letI : FiniteDimensional ℝ (Alt k (AbelianCover g)) := finiteCovectors k
  ({toFun := fun f=>f v,map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl} :
    Alt k (AbelianCover g)→ₗ[ℝ]ℂ).toContinuousLinearMap

private theorem ttEvalCovector_derivative {g k : ℕ} {f : AbelianCover g→Alt k (AbelianCover g)}
    {y : AbelianCover g} (hf : DifferentiableAt ℝ f y)
    (u : AbelianCover g) (v : Fin k→AbelianCover g) :
    fderiv ℝ (fun z=>f z v) y u=fderiv ℝ f y u v := by
  let L := ttEvalCovectorCLM v
  have h := (L.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h u

/-- Evaluation of the actual affine antiholomorphic derivative in the
normalized elliptic coordinates gives exactly the D5 rectangular
operator, with the normalization factor `-4i` and no omitted direction. -/
private theorem ttRectD_from_minusPart {k : ℕ} (f : PV→Alt k PV) (y : PV)
    (hf : DifferentiableAt ℝ f y) (j : Fin 3) (v : Fin k→PV) :
    d5RectD j (fun z=>f (d5ZCoordInv z) v) (ppavZCoord y) =
      (-4*Complex.I)*
        (DerivativeTypes.minusPart (fderiv ℝ f y) (ttNormalizedBasis j)) v := by
  have hF : DifferentiableAt ℝ (fun z=>f z v) y :=
    (ttEvalCovectorCLM v).differentiableAt.comp y hf
  have hF' : HasFDerivAt (fun z=>f z v) (fderiv ℝ (fun z=>f z v) y)
      ((d5ZCoordInv.restrictScalars ℝ) (ppavZCoord y)) := by
    change HasFDerivAt _ _ (d5ZCoordInv (ppavZCoord y))
    rw [d5ZCoord_left_inv]
    exact hF.hasFDerivAt
  have h := hF'.comp (ppavZCoord y) (d5ZCoordInv.restrictScalars ℝ).hasFDerivAt
  have hD : fderiv ℝ (fun z=>f (d5ZCoordInv z) v) (ppavZCoord y) =
    (fderiv ℝ (fun z=>f z v) y).comp (d5ZCoordInv.restrictScalars ℝ) := h.fderiv
  unfold d5RectD
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    ttEvalCovector_derivative hf,ttNormalizedBasis_apply,DerivativeTypes.minusPart,
    smul_apply,add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,Slots.J_apply,smul_eq_mul]
  have hI : d5ZCoordInv (Pi.single j Complex.I) =
    Complex.I • d5ZCoordInv (Pi.single j 1) := by
    rw [←map_smul]
    congr 1
    ext i
    by_cases hi:i=j <;> simp [Pi.single_apply,hi]
  rw [hI]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem ttD_coordinate_alternate {k : ℕ} (f : PV→Alt k PV)
    (y : PV) (hf : DifferentiableAt ℝ f y) (j : Fin (k+1)→Fin 3) :
    (-4*Complex.I)*chartDbar f y (ttNormalizedBasis ∘ j) =
      ∑ s : Fin (k+1), (-1:ℂ)^s.val *
        d5RectD (j s) (fun z=>f (d5ZCoordInv z) (s.removeNth (ttNormalizedBasis ∘ j)))
          (ppavZCoord y) := by
  unfold chartDbar
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [ttRectD_from_minusPart f y hf]
  simp [Function.comp_apply,smul_eq_mul]
  ring

end CentralCoordinateDifferential

end
end TruthMines.Results.WeakSemiregularityObstruction
