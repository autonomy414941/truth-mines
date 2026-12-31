module
import all TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Nonvanishing
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVGeneralEndD

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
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






section TrueCurvatureTraceTransgression

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local notation "X" => ComplexTorus L₀
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "wedge" => rawEndWedge L₀ V₀
local notation "powF" => rawEndPower L₀ V₀
local notation "castF" => rawEndCast L₀ V₀
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private theorem ttRawSmoothPure_add {k p : ℕ} {η ξ : RawEndForm L₀ V₀ k}
    (hη : rawEndSmoothPure L₀ V₀ p η) (hξ : rawEndSmoothPure L₀ V₀ p ξ) :
    rawEndSmoothPure L₀ V₀ p (η+ξ) := by
  refine ⟨?_,?_⟩
  · intro x a b
    rw [entryAlt_add]
    exact (hη.1 x a b).add (hξ.1 x a b)
  · intro x v t
    change η x (rotateSlots v t)+ξ x (rotateSlots v t)=_
    rw [hη.2,hξ.2]
    change _ = Complex.exp (t • weight k p) • (η x v+ξ x v)
    rw [smul_add]

private theorem ttRawSmoothPure_neg {k p : ℕ} {η : RawEndForm L₀ V₀ k}
    (hη : rawEndSmoothPure L₀ V₀ p η) : rawEndSmoothPure L₀ V₀ p (-η) := by
  refine ⟨?_,?_⟩
  · intro x a b
    rw [←neg_one_smul ℂ η,entryAlt_smul]
    exact (hη.1 x a b).const_smul (-1:ℂ)
  · intro x v t
    change -(η x (rotateSlots v t))=_
    rw [hη.2]
    change _ = Complex.exp (t • weight k p) • (-η x v)
    rw [smul_neg]

private theorem ttRawSmoothPure_sub {k p : ℕ} {η ξ : RawEndForm L₀ V₀ k}
    (hη : rawEndSmoothPure L₀ V₀ p η) (hξ : rawEndSmoothPure L₀ V₀ p ξ) :
    rawEndSmoothPure L₀ V₀ p (η-ξ) := by
  rw [sub_eq_add_neg]
  exact ttRawSmoothPure_add hg hη (ttRawSmoothPure_neg hg hξ)

private theorem ttRawPower_one (A : RawEndForm L₀ V₀ 2) : powF A 1=A := by
  rw [rawEndPower,rawEndPower_zero_eq_scalar]
  apply ttNativeRaw_ext hg
  intro x a b
  have hy : Q (Quotient.out x)∈(trivializationAt (Fin 4→ℂ) V₀ x).baseSet := by
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x];exact mem_baseSet_trivializationAt _ _ _
  rw [entryAlt_rawEndWedge L₀ V₀ x a b _ _ _ hy]
  ext v
  rw [ContinuousAlternatingMap.sum_apply,Finset.sum_eq_single a]
  · rw [entryAlt_scalarId L₀ V₀ _ x a a _ hy,if_pos rfl]
    simpa [oneZeroCovector,TorusLefschetz.unitCov] using wedgeCovector_degreeZero_eval
      ((oneZeroCovector (g:=g)).val) (entryAlt L₀ V₀ x a b A (Quotient.out x)) v
  · intro j _ hj
    rw [entryAlt_scalarId L₀ V₀ _ x a j _ hy,if_neg (Ne.symm hj)]
    change wedgeCovectorBilinear (E:=PV) 0 2 0 _ v=0
    rw [map_zero]
    rfl
  · simp

/-- Explicit transgression for positive powers, built in the same
recursive parenthesization as the frozen rawEndPower. -/
private def ttPowerPrimitive (A K : RawEndForm L₀ V₀ 2) (Δ : RawEndForm L₀ V₀ 1) :
    (n : ℕ)→RawEndForm L₀ V₀ (2*n+1)
  | 0 => Δ
  | n+1 => wedge (ttPowerPrimitive A K Δ n) A + wedge (powF K (n+1)) Δ

private theorem ttPowerPrimitive_good (A K : RawEndForm L₀ V₀ 2) (Δ : RawEndForm L₀ V₀ 1)
    (hA : rawEndSmoothPure L₀ V₀ 1 A) (hK : rawEndSmoothPure L₀ V₀ 1 K)
    (hKc : rawEndCenterClosed L₀ V₀ K) (hΔ : rawEndSmoothPure L₀ V₀ 1 Δ) :
    ∀ n, rawEndSmoothPure L₀ V₀ (n+1) (ttPowerPrimitive hg A K Δ n) := by
  intro n
  induction n with
  | zero => exact hΔ
  | succ n ih =>
    exact ttRawSmoothPure_add hg (rawEndWedge_smoothPure L₀ V₀ ih hA)
      (rawEndWedge_smoothPure L₀ V₀ (rawEndPower_smoothClosed L₀ V₀ K hK hKc (n+1)).1 hΔ)

private theorem ttPowerPrimitive_D (A K : RawEndForm L₀ V₀ 2) (Δ : RawEndForm L₀ V₀ 1)
    (hA : rawEndSmoothPure L₀ V₀ 1 A) (hK : rawEndSmoothPure L₀ V₀ 1 K)
    (hAc : rawEndCenterClosed L₀ V₀ A) (hKc : rawEndCenterClosed L₀ V₀ K)
    (hΔ : rawEndSmoothPure L₀ V₀ 1 Δ) (hD : ttEndD hg Δ=A-K) :
    ∀ n, ttEndD hg (ttPowerPrimitive hg A K Δ n)=powF A (n+1)-powF K (n+1) := by
  intro n
  induction n with
  | zero =>
    change ttEndD hg Δ=powF A 1-powF K 1
    rw [ttRawPower_one,ttRawPower_one,hD]
  | succ n ih =>
    let H := ttPowerPrimitive hg A K Δ n
    have hH : rawEndSmoothPure L₀ V₀ (n+1) H := ttPowerPrimitive_good hg A K Δ hA hK hKc hΔ n
    have hKP := rawEndPower_smoothClosed L₀ V₀ K hK hKc (n+1)
    change ttEndD hg (wedge H A+wedge (powF K (n+1)) Δ)=_
    have hHA := rawEndWedge_smoothPure L₀ V₀ (p:=n+1) (r:=1) hH hA
    have hKD := rawEndWedge_smoothPure L₀ V₀ (p:=n+1) (r:=1) hKP.1 hΔ
    rw [ttEndD_add hg hHA hKD,
      ttEndD_wedge hg (show n+1≤2*n+1 by omega) (by decide : 1≤2) hH hA,
      ttEndD_wedge hg (show n+1≤2*(n+1) by omega) (by decide : 1≤1) hKP.1 hΔ,
      ttEndD_zero_of_closed hg A hAc,ttEndD_zero_of_closed hg _ hKP.2,hD]
    change _=wedge (powF A (n+1)) A-wedge (powF K (n+1)) K
    rw [show ttEndD hg H=powF A (n+1)-powF K (n+1) from ih]
    simp only [rawEndCast_refl,map_zero,LinearMap.zero_apply,smul_zero,add_zero,zero_add]
    have hsign : (-1:ℂ)^(2*(n+1))=1 := by rw [pow_mul];norm_num
    rw [hsign,one_smul]
    simp only [map_sub,LinearMap.sub_apply]
    change wedge (powF A (n+1)) A-wedge (powF K (n+1)) A+
      (wedge (powF K (n+1)) A-wedge (powF K (n+1)) K)=
      wedge (powF A (n+1)) A-wedge (powF K (n+1)) K
    abel

/-- All positive trace powers acting on an arbitrary genuine closed
native two-form change by the derivative of a genuine trace primitive. -/
private theorem ttTracePowerPrimitive_D (A K : RawEndForm L₀ V₀ 2) (Δ : RawEndForm L₀ V₀ 1)
    (η : RawEndForm L₀ V₀ 2)
    (hA : rawEndSmoothPure L₀ V₀ 1 A) (hK : rawEndSmoothPure L₀ V₀ 1 K)
    (hAc : rawEndCenterClosed L₀ V₀ A) (hKc : rawEndCenterClosed L₀ V₀ K)
    (hΔ : rawEndSmoothPure L₀ V₀ 1 Δ) (hD : ttEndD hg Δ=A-K)
    (hη : rawEndSmoothPure L₀ V₀ 0 η) (hcη : rawEndCenterClosed L₀ V₀ η) (n : ℕ) :
    ttEndD hg (wedge (ttPowerPrimitive hg A K Δ n) η)=
      wedge (powF A (n+1)) η-wedge (powF K (n+1)) η := by
  rw [ttEndD_wedge hg (show n+1≤2*n+1 by omega) (by decide : 0≤2)
    (ttPowerPrimitive_good hg A K Δ hA hK hKc hΔ n) hη,
    ttPowerPrimitive_D hg A K Δ hA hK hAc hKc hΔ hD n,
    ttEndD_zero_of_closed hg η hcη]
  simp only [rawEndCast_refl,map_zero,smul_zero,add_zero,map_sub,LinearMap.sub_apply]
  rfl

end TrueCurvatureTraceTransgression

end
end TruthMines.Results.WeakSemiregularityObstruction
