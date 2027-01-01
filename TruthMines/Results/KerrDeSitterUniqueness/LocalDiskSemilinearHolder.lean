/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauder
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
public import TruthMines.Core.Analysis.HolderSpaces.Product
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Finite Euclidean field assembly in the canonical bounded Hölder spaces

The component construction uses native linear maps and their existing
bounded Hölder postcomposition. Actual smooth semilinear compositions
use the canonical local jet composition theorem on the whole plane,
with the source's true bounded derivative providing its Lipschitz bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
open Set Filter Metric
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

abbrev SemilinearField (n:ℕ) := EuclideanSpace ℝ (Fin n)

def scalarFieldInclusion {n:ℕ} (i:Fin n) : ℝ→L[ℝ]SemilinearField n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1:ℝ))

@[simp] theorem scalarFieldInclusion_apply {n:ℕ} (i j:Fin n) (a:ℝ) :
    scalarFieldInclusion i a j=if i=j then a else 0 := by
  by_cases h:i=j
  · subst j
    simp [scalarFieldInclusion,ContinuousLinearMap.smulRight_apply]
  · simp [scalarFieldInclusion,ContinuousLinearMap.smulRight_apply,h]

/-- Assembly of finite scalar functions as an actual Euclidean field. -/
def assembleHolderField {n m:ℕ} {α:ℝ≥0}
    (U:Fin n→BoundedHolder Plane ℝ m α) : BoundedHolder Plane (SemilinearField n) m α :=
  ∑ i,BoundedHolder.postcompCLM (scalarFieldInclusion i) (U i)

@[simp] theorem assembleHolderField_apply {n m:ℕ} {α:ℝ≥0}
    (U:Fin n→BoundedHolder Plane ℝ m α) (x:Plane) (j:Fin n) :
    assembleHolderField U x j=U j x := by
  change EuclideanSpace.proj j ((BoundedHolder.evalCLM (m:=m) (α:=α) x)
    (∑ i,BoundedHolder.postcompCLM (scalarFieldInclusion i) (U i)))=_
  rw [map_sum,map_sum]
  simp_rw [BoundedHolder.evalCLM_apply,BoundedHolder.postcompCLM_apply,EuclideanSpace.coe_proj,
    scalarFieldInclusion_apply]
  simp

def holderFieldComponent {n m:ℕ} {α:ℝ≥0} (U:BoundedHolder Plane (SemilinearField n) m α)
    (i:Fin n) : BoundedHolder Plane ℝ m α :=
  BoundedHolder.postcompCLM (EuclideanSpace.proj (𝕜:=ℝ) i) U

@[simp] theorem holderFieldComponent_apply {n m:ℕ} {α:ℝ≥0}
    (U:BoundedHolder Plane (SemilinearField n) m α) (i:Fin n) (x:Plane) :
    holderFieldComponent U i x=U x i := BoundedHolder.postcompCLM_apply _ U x

/-- Pairing actual bounded Hölder functions via the two canonical
continuous linear inclusions. -/
def holderPair {m:ℕ} {α:ℝ≥0} {A B:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U:BoundedHolder Plane A m α) (V:BoundedHolder Plane B m α) :
    BoundedHolder Plane (A×B) m α :=
  BoundedHolder.postcompCLM (ContinuousLinearMap.inl ℝ A B) U+
    BoundedHolder.postcompCLM (ContinuousLinearMap.inr ℝ A B) V

@[simp] theorem holderPair_apply {m:ℕ} {α:ℝ≥0} {A B:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U:BoundedHolder Plane A m α) (V:BoundedHolder Plane B m α) (x:Plane) :
    holderPair U V x=(U x,V x) := by simp [holderPair]

/-- Compose a genuine bounded Hölder field of positive differentiability
order with a genuinely smooth compactly supported coefficient map. -/
theorem exists_holder_compact_postcomposition {m:ℕ} (hm:0<m) {α:ℝ≥0} (hα:α≤1)
    {A B:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U:BoundedHolder Plane A m α) {F:A→B} (hF:ContDiff ℝ ∞ F) (hc:HasCompactSupport F) :
    ∃ G:BoundedHolder Plane B m α, (G:Plane→B)=F∘(U:Plane→A) := by
  let V : BoundedHolder A B m α :=
    BoundedHolder.ofFun F (hasBoundedHolder_of_compactSupport hα hF hc)
  have hv : (V:A→B)=F := BoundedHolder.coe_ofFun _ _
  let D:=max 1 (2*‖U‖)
  have hD : 1≤D := le_max_left _ _
  have hU : HolderJetBoundsOn m α D (U:Plane→A) univ := by
    have H := HolderJetBoundsOn.ofBoundedHolder U hα
    refine ⟨H.smooth,fun j hj x hx=>(H.norm_le j hj x hx).trans (le_max_right _ _),?_⟩
    intro j hj x hx y hy
    exact (H.norm_sub_le j hj x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  have hLip : LipschitzWith ‖U‖₊ (U:Plane→A) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      (U.contDiff.differentiable (by exact_mod_cast hm.ne'))
    intro x
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one]
    exact ((U.norm_le_iff ‖U‖₊).1 le_rfl).1 1 (by omega) x
  obtain ⟨K,hK,hcomp⟩ := HolderJetBoundsOn.exists_comp_bound
    (E:=Plane) (F:=A) (G:=B) m α D ‖U‖₊ hD
  have hV : HolderJetBoundsOn m α (2*‖V‖) F univ := by
    rw [←hv]
    exact HolderJetBoundsOn.ofBoundedHolder V hα
  have H := hcomp hU hLip.lipschitzOnWith (mapsTo_univ _ _) (by positivity) hV
  exact ⟨BoundedHolder.ofFun _ (H.hasBoundedHolder (by positivity)),BoundedHolder.coe_ofFun _ _⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
