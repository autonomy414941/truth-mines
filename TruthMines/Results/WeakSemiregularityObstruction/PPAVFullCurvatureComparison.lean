module
import all TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Nonvanishing
import TruthMines.Core.AlgebraicGeometry.Hodge.LeftWedgeCompatibility
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVGeneralEndD
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTraceTransgression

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






section FullCurvatureComparison

open TorusDolbeaultSymbols TorusLefschetzWedge TorusLefschetz
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local notation "X" => ComplexTorus L₀
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "wedge" => rawEndWedge L₀ V₀
local notation "B₀" => Pi.basisFun ℂ (Fin g)
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private def ttBasisHolo (i : Fin g) : Alt 1 PV := leftWedge (holomorphicCoordinate B₀ i) unitCov

private theorem ttBasisHolo_eval (i j : Fin g) : ttBasisHolo i ![B₀ j]=if i=j then 1 else 0 := by
  rw [ttBasisHolo,leftWedge_unit]
  change (B₀).coord i (B₀ j)=_
  simp [Module.Basis.coord_apply,Pi.single_apply,eq_comm]

private theorem ttBasisHolo_weight (i : Fin g) : K (ttBasisHolo i)=weight 1 1 • ttBasisHolo i := by
  apply (hodgeWeight_iff_rotationCharacter _ 1).2
  intro v t
  rw [ttBasisHolo,leftWedge_unit,leftWedge_unit]
  change (B₀).coord i (Complex.exp (t • Complex.I) • v 0)=_
  rw [map_smul]
  have h : weight 1 1=Complex.I := by norm_num [weight]
  rw [h]
  rfl

private def ttBasisHoloPure (i : Fin g) : torusPureCovectors (E:=PV) 1 0 :=
  ⟨ttBasisHolo i,(mem_torusPureCovectors_iff 1 0 _).2 (ttBasisHolo_weight i)⟩

set_option maxHeartbeats 1800000 in
private theorem ttBasisHolo_interior_wedge (i j : Fin g) (ξ : RawEndForm L₀ V₀ 1)
    (hξ : rawEndSmoothPure L₀ V₀ 0 ξ) :
    rawEndHoloInterior L₀ V₀ (B₀ j) (wedge (rawScalarIdForm L₀ V₀ (ttBasisHolo i)) ξ)=
      (if i=j then 1 else 0 : ℂ) • ξ := by
  apply ttNativeRaw_ext hg
  intro x a b
  let y := Quotient.out x
  have hy : Q y ∈ (trivializationAt (Fin 4→ℂ) V₀ x).baseSet := by
    rw [show Q y=x from Quotient.out_eq x];exact mem_baseSet_trivializationAt _ _ _
  rw [entryAlt_rawEndHoloInterior,entryAlt_smul,Pi.smul_apply,entryAlt_rawEndWedge L₀ V₀ x a b _ _ y hy]
  have hsum : (∑ j : Fin 4,wedgeCovector (entryAlt L₀ V₀ x a j (rawScalarIdForm L₀ V₀ (ttBasisHolo i)) y)
      (entryAlt L₀ V₀ x j b ξ y))=wedgeCovector (ttBasisHolo i) (entryAlt L₀ V₀ x a b ξ y) := by
    rw [Finset.sum_eq_single a]
    · rw [entryAlt_scalarId L₀ V₀ _ x a a y hy,if_pos rfl]
    · intro j _ hj
      rw [entryAlt_scalarId L₀ V₀ _ x a j y hy,if_neg (Ne.symm hj)]
      change wedgeCovectorBilinear (E:=PV) 1 1 0 _=0
      rw [map_zero]
      rfl
    · simp
  rw [hsum]
  have he : wedgeCovector (ttBasisHolo i) (entryAlt L₀ V₀ x a b ξ y)=
    leftWedge (holomorphicCoordinate B₀ i) (entryAlt L₀ V₀ x a b ξ y) := by
    simpa only [ttBasisHolo, covector_cast_self] using
      (wedgeCovector_leftWedge_one (holomorphicCoordinate B₀ i) (entryAlt L₀ V₀ x a b ξ y))
  rw [he]
  have hh (w : PV) : holomorphicCoordinate B₀ i (Complex.I • w)=Complex.I*holomorphicCoordinate B₀ i w := by
    change (B₀).coord i (Complex.I • w)=Complex.I*(B₀).coord i w
    rw [map_smul]
    rfl
  have hc := holomorphicInterior_leftWedge_holo (holomorphicCoordinate B₀ i) hh (entryAlt L₀ V₀ x a b ξ y) (B₀ j)
  rw [holomorphicInterior_antiholomorphic_zero _ (entryAlt_rawWeight L₀ V₀ hξ x a b y)] at hc
  have hzero : leftWedge (holomorphicCoordinate B₀ i) (0:Alt 0 PV)=0 := by
    ext v
    simp [leftWedge_apply]
  rw [hzero,add_zero] at hc
  rw [hc]
  congr 1
  rw [←ttBasisHolo_eval,ttBasisHolo,leftWedge_unit]
  rfl

private theorem ttNative11_detect (η : RawEndForm L₀ V₀ 2) (hη : rawEndSmoothPure L₀ V₀ 1 η)
    (h : ∀ i : Fin g,rawEndHoloInterior L₀ V₀ (B₀ i) η=0) : η=0 := by
  apply ttNativeRaw_ext hg
  intro x a b
  let y := Quotient.out x
  let f := entryAlt L₀ V₀ x a b η y
  let T : PV→ₗ[ℂ]Alt 1 PV := ⟨⟨fun z=>holomorphicInterior z f,fun u v=>holomorphicInterior_add_vec u v f⟩,
    fun c u=>holomorphicInterior_smul_vec c u f⟩
  have hB (i : Fin g) : T (B₀ i)=0 := by
    change holomorphicInterior (B₀ i) f=0
    rw [←entryAlt_rawEndHoloInterior,h i]
    ext v
    change trivEntryLM L₀ V₀ x (Q y) a b 0=0
    rw [map_zero]
  have hT : T=0 := (B₀).ext hB
  have hz (z : PV) : holomorphicInterior z f=0 := LinearMap.congr_fun hT z
  have hcons (z : PV) (v : Fin 1→PV) : f (Matrix.vecCons (Complex.I • z) v)=-Complex.I*f (Matrix.vecCons z v) := by
    have hh := congrArg (fun b : Alt 1 PV=>b v) (hz z)
    simp only [holomorphicInterior_eq,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply,smul_eq_mul] at hh
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
    change f (Matrix.vecCons z v)=Complex.I*f (Matrix.vecCons (Complex.I • z) v) at he
    calc
      _=-Complex.I*(Complex.I*f (Matrix.vecCons (Complex.I • z) v)) := by rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
      _=_ := by rw [←he]
  have hslot (v : Fin 2→PV) (i : Fin 2) : f (Function.update v i (Complex.I • v i))=-Complex.I*f v := by
    rw [←Fin.insertNth_removeNth i (Complex.I • v i) v,f.map_insertNth,hcons,←smul_eq_mul,
      smul_comm ((-1:ℤ)^(i:ℕ)) (-Complex.I),←f.map_insertNth,Fin.insertNth_self_removeNth]
    rfl
  have hk : K f=0 := by
    have hh := entryAlt_rawWeight L₀ V₀ hη x a b y
    change K f=weight 2 1 • f at hh
    rw [show weight 2 1=0 by norm_num [weight]] at hh
    rw [show (0:ℂ) • f=0 from zero_smul ℂ f] at hh
    exact hh
  ext v
  have hv := congrArg (fun w : Alt 2 PV=>w v) hk
  rw [K_apply] at hv
  simp only [TorusHodge.Slots.J_apply,hslot,Fin.sum_univ_two] at hv
  have htwo : (2:ℂ)*(-Complex.I*f v)=0 := by
    change -Complex.I*f v+-Complex.I*f v=0 at hv
    linear_combination hv
  have he : f v=0 := (mul_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left (by norm_num))).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  change f v=trivEntryLM L₀ V₀ x (Q y) a b 0
  rw [he,map_zero]

private theorem ttEntry_sum {I : Type*} (s : Finset I) {k : ℕ}
    (F : I→RawEndForm L₀ V₀ k) (x : X) (a b : Fin 4) :
    entryAlt L₀ V₀ x a b (∑ i ∈ s,F i)=fun y=>∑ i ∈ s,entryAlt L₀ V₀ x a b (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    funext y
    rw [Finset.sum_empty]
    ext v
    change trivEntryLM L₀ V₀ x (Q y) a b 0=0
    rw [map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,entryAlt_add,ih]
    funext y
    rw [Pi.add_apply,Finset.sum_insert hi]

private theorem ttRawSmoothPure_zero (k p : ℕ) : rawEndSmoothPure L₀ V₀ p (0:RawEndForm L₀ V₀ k) := by
  refine ⟨fun x a b=>?_,?_⟩
  · have h : entryAlt L₀ V₀ x a b (0:RawEndForm L₀ V₀ k)=(fun _=>0) := by
      funext y
      ext v
      change trivEntryLM L₀ V₀ x (Q y) a b 0=0
      rw [map_zero]
    rw [h]
    exact contDiffOn_const
  · intro x v t
    change (0:V₀ x→ₗ[ℂ]V₀ x)=Complex.exp (t • weight k p) • 0
    simp

private theorem ttRawSmoothPure_sum {I : Type*} (s : Finset I) {k p : ℕ}
    (F : I→RawEndForm L₀ V₀ k) (hF : ∀ i ∈ s,rawEndSmoothPure L₀ V₀ p (F i)) :
    rawEndSmoothPure L₀ V₀ p (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact ttRawSmoothPure_zero hg k p
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ttRawSmoothPure_add hg (hF i (Finset.mem_insert_self _ _)) (ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj)))

private theorem ttEndD_sum {I : Type*} (s : Finset I) {k p : ℕ}
    (F : I→RawEndForm L₀ V₀ k) (hF : ∀ i ∈ s,rawEndSmoothPure L₀ V₀ p (F i)) :
    ttEndD hg (∑ i ∈ s,F i)=∑ i ∈ s,ttEndD hg (F i) := by
  apply ttNativeRaw_ext hg
  intro x a b
  rw [ttEndD_entry,ttEntry_sum,chartDbar_finset_sum,ttEntry_sum]
  · exact Finset.sum_congr rfl fun i _=>(ttEndD_entry hg (F i) x a b).symm
  · intro i hi
    have hy : Q (Quotient.out x) ∈ (trivializationAt (Fin 4→ℂ) V₀ x).baseSet := by
      rw [show Q (Quotient.out x)=x from Quotient.out_eq x];exact mem_baseSet_trivializationAt _ _ _
    have hS := (trivializationAt (Fin 4→ℂ) V₀ x).open_baseSet.preimage (show Continuous Q from QuotientAddGroup.continuous_mk)
    exact (((hF i hi).1 x a b).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)

private theorem ttEndD_neg {k p : ℕ} (η : RawEndForm L₀ V₀ k) (hη : rawEndSmoothPure L₀ V₀ p η) :
    ttEndD hg (-η)=-ttEndD hg η := by
  apply ttNativeRaw_ext hg
  intro x a b
  have hy : Q (Quotient.out x)∈(trivializationAt (Fin 4→ℂ) V₀ x).baseSet := by
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x];exact mem_baseSet_trivializationAt _ _ _
  have hS := (trivializationAt (Fin 4→ℂ) V₀ x).open_baseSet.preimage (show Continuous Q from QuotientAddGroup.continuous_mk)
  have hd := ((hη.1 x a b).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  rw [←neg_one_smul ℂ η,ttEndD_entry,entryAlt_smul]
  change chartDbar (fun y=>(-1:ℂ) • entryAlt L₀ V₀ x a b η y) (Quotient.out x)=_
  rw [chartDbar_smul_const _ hd,←neg_one_smul ℂ (ttEndD hg η),entryAlt_smul,Pi.smul_apply,ttEndD_entry]

private theorem ttEndD_holoScalar (i : Fin g) : ttEndD hg (rawScalarIdForm L₀ V₀ (ttBasisHolo i))=0 := by
  change ttEndD hg (rawScalarIdForm L₀ V₀ (ttBasisHoloPure i).val)=0
  rw [ttEndD_eq_native hg (⟨_,rawScalarIdForm_mem_pure L₀ V₀ (ttBasisHoloPure i)⟩ : BundleEndPureForm L₀ V₀ 1 0),
    rawScalarIdForm_D_zero]

set_option maxHeartbeats 4000000 in
/-- Construct a genuine globally smooth (1,0) connection correction from
its holomorphic-coordinate contractions, and prove its full (1,1)
Dolbeault differential. No local chart choice or contraction remains. -/
private theorem ttFullCurvatureDiff (A K : RawEndForm L₀ V₀ 2)
    (hA : rawEndSmoothPure L₀ V₀ 1 A) (hK : rawEndSmoothPure L₀ V₀ 1 K)
    (dx : Fin g→RawEndForm L₀ V₀ 0)
    (hX : ∀ i,rawEndSmoothPure L₀ V₀ 0 (dx i))
    (hDX : ∀ i,rawEndSmoothPure L₀ V₀ 0 (ttEndD hg (dx i)))
    (he : ∀ i,rawEndHoloInterior L₀ V₀ (B₀ i) (A-K)=ttEndD hg (dx i)) :
    ∃ Δ : RawEndForm L₀ V₀ 1, rawEndSmoothPure L₀ V₀ 1 Δ ∧ ttEndD hg Δ=A-K := by
  let H (i : Fin g) := rawScalarIdForm L₀ V₀ (ttBasisHolo i)
  have hH (i : Fin g) : rawEndSmoothPure L₀ V₀ 1 (H i) := rawScalarIdForm_mem_pure L₀ V₀ (ttBasisHoloPure i)
  let Δ : RawEndForm L₀ V₀ 1 := -(∑ i,wedge (H i) (dx i))
  have hsum : rawEndSmoothPure L₀ V₀ 1 (∑ i,wedge (H i) (dx i)) :=
    ttRawSmoothPure_sum hg Finset.univ _ (fun i _=>rawEndWedge_smoothPure L₀ V₀ (p:=1) (r:=0) (hH i) (hX i))
  refine ⟨Δ,ttRawSmoothPure_neg hg hsum,?_⟩
  have hD (i : Fin g) : ttEndD hg (wedge (H i) (dx i))=-wedge (H i) (ttEndD hg (dx i)) := by
    rw [ttEndD_wedge hg (by decide : 1≤1) (by decide : 0≤0) (hH i) (hX i)]
    change _=_
    rw [show ttEndD hg (H i)=0 from ttEndD_holoScalar hg i]
    simp only [rawEndCast_refl,map_zero,LinearMap.zero_apply,zero_add,pow_one]
    exact neg_one_smul ℂ (wedge (H i) (ttEndD hg (dx i)))
  have hΔ : ttEndD hg Δ=∑ i,wedge (H i) (ttEndD hg (dx i)) := by
    unfold Δ
    rw [ttEndD_neg hg _ hsum,ttEndD_sum hg Finset.univ _ (fun i _=>rawEndWedge_smoothPure L₀ V₀ (p:=1) (r:=0) (hH i) (hX i))]
    simp_rw [hD,Finset.sum_neg_distrib,neg_neg]
  let T : RawEndForm L₀ V₀ 2 := ∑ i,wedge (H i) (ttEndD hg (dx i))
  have hT : rawEndSmoothPure L₀ V₀ 1 T :=
    ttRawSmoothPure_sum hg Finset.univ _ (fun i _=>rawEndWedge_smoothPure L₀ V₀ (p:=1) (r:=0) (hH i) (hDX i))
  rw [hΔ]
  change T=A-K
  apply sub_eq_zero.mp
  apply ttNative11_detect hg _ (ttRawSmoothPure_sub hg hT (ttRawSmoothPure_sub hg hA hK))
  intro j
  rw [map_sub,he]
  change rawEndHoloInterior L₀ V₀ (B₀ j) (∑ i,wedge (H i) (ttEndD hg (dx i)))-ttEndD hg (dx j)=0
  rw [map_sum]
  have hc (i : Fin g) : rawEndHoloInterior L₀ V₀ (B₀ j) (wedge (H i) (ttEndD hg (dx i))) =
      (if i=j then 1 else 0 : ℂ) • ttEndD hg (dx i) :=
    ttBasisHolo_interior_wedge hg i j _ (hDX i)
  rw [Finset.sum_eq_single j]
  · rw [hc j,if_pos rfl,one_smul,sub_self]
  · intro i _ hi
    rw [hc i,if_neg hi]
    exact zero_smul ℂ _
  · simp

end FullCurvatureComparison

end
end TruthMines.Results.WeakSemiregularityObstruction
