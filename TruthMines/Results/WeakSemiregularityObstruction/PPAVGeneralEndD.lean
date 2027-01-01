module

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





section GeneralNativeDifferential
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "V₀" => ppavWitnessBundle g hg
local notation "X" => ComplexTorus L₀
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "wedge" => rawEndWedge L₀ V₀
local notation "castF" => rawEndCast L₀ V₀
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

/-- The same native endomorphism Dolbeault derivative in an arbitrary
total degree. The pure subtype of the frozen definition is not changed. -/
private def ttEndD {k : ℕ} (η : RawEndForm L₀ V₀ k) : RawEndForm L₀ V₀ (k+1) :=
  fun x=>∑ a : Fin 4,∑ b : Fin 4,(elemEndLM L₀ V₀ x a b).compAlternatingMap
    (chartDbar (entryAlt L₀ V₀ x a b η) (Quotient.out x)).toAlternatingMap

private theorem ttEndD_eq_native {p q : ℕ} (η : BundleEndPureForm L₀ V₀ p q) :
    ttEndD hg η.val=bundleEndDolbeaultD L₀ V₀ p q η := rfl

private theorem ttEndD_entry {k : ℕ} (η : RawEndForm L₀ V₀ k) (x : X) (a b : Fin 4) :
    entryAlt L₀ V₀ x a b (ttEndD hg η) (Quotient.out x)=
      chartDbar (entryAlt L₀ V₀ x a b η) (Quotient.out x) := by
  classical
  ext v
  change trivEntryLM L₀ V₀ x (Q (Quotient.out x)) a b
      (ttEndD hg η (Q (Quotient.out x)) v)=_
  rw [show Q (Quotient.out x)=x from Quotient.out_eq x]
  unfold ttEndD
  simp only [sum_apply,LinearMap.compAlternatingMap_apply,map_sum,elemEndLM_entry]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

private theorem ttEntry_cast_eval {k l : ℕ} (h : k=l) (η : RawEndForm L₀ V₀ k)
    (x : X) (a b : Fin 4) (y : PV) (v : Fin l→PV) :
    entryAlt L₀ V₀ x a b (castF h η) y v=entryAlt L₀ V₀ x a b η y (v ∘ finCongr h) := by
  cases h
  rw [rawEndCast_refl]
  rfl

private theorem ttEndD_cast {k l : ℕ} (h : k=l) (η : RawEndForm L₀ V₀ k) :
    ttEndD hg (castF h η)=castF (congrArg (·+1) h) (ttEndD hg η) := by
  cases h
  rw [rawEndCast_refl,rawEndCast_refl]

private theorem ttEndD_zero_of_closed {k : ℕ} (η : RawEndForm L₀ V₀ k)
    (h : rawEndCenterClosed L₀ V₀ η) : ttEndD hg η=0 := by
  funext x
  simp only [ttEndD,show ∀ a b,chartDbar (entryAlt L₀ V₀ x a b η) (Quotient.out x)=0 from h x,
    ContinuousAlternatingMap.toAlternatingMap_zero,LinearMap.compAlternatingMap_zero,Finset.sum_const_zero,Pi.zero_apply]

private theorem ttEndD_closed_of_zero {k : ℕ} (η : RawEndForm L₀ V₀ k)
    (h : ttEndD hg η=0) : rawEndCenterClosed L₀ V₀ η := by
  intro x a b
  rw [←ttEndD_entry,h]
  ext v
  change trivEntryLM L₀ V₀ x (Q (Quotient.out x)) a b 0=0
  rw [map_zero]

private theorem ttEndD_add {k p r : ℕ} {η ξ : RawEndForm L₀ V₀ k}
    (hη : rawEndSmoothPure L₀ V₀ p η) (hξ : rawEndSmoothPure L₀ V₀ r ξ) :
    ttEndD hg (η+ξ)=ttEndD hg η+ttEndD hg ξ := by
  apply ttNativeRaw_ext hg
  intro x a b
  have hy : Q (Quotient.out x) ∈ (trivializationAt (Fin 4→ℂ) V₀ x).baseSet := by
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x]
    exact mem_baseSet_trivializationAt _ _ _
  have hS := (trivializationAt (Fin 4→ℂ) V₀ x).open_baseSet.preimage (show Continuous Q from QuotientAddGroup.continuous_mk)
  have hη' := ((hη.1 x a b).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hξ' := ((hξ.1 x a b).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  rw [ttEndD_entry,entryAlt_add,chartDbar_add _ _ hη' hξ',entryAlt_add]
  change _=entryAlt L₀ V₀ x a b (ttEndD hg η) (Quotient.out x)+entryAlt L₀ V₀ x a b (ttEndD hg ξ) (Quotient.out x)
  rw [ttEndD_entry,ttEndD_entry]

private theorem ttEndD_wedge {k l p r : ℕ} {η : RawEndForm L₀ V₀ k} {ξ : RawEndForm L₀ V₀ l}
    (hp : p≤k) (hr : r≤l) (hη : rawEndSmoothPure L₀ V₀ p η) (hξ : rawEndSmoothPure L₀ V₀ r ξ) :
    ttEndD hg (wedge η ξ)=castF (Nat.add_right_comm k 1 l) (wedge (ttEndD hg η) ξ)+
      (-1:ℂ)^k • castF (Nat.add_assoc k l 1).symm (wedge η (ttEndD hg ξ)) := by
  apply ttNativeRaw_ext hg
  intro x a b
  let S := Q ⁻¹' (trivializationAt (Fin 4→ℂ) V₀ x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4→ℂ) V₀ x).open_baseSet.preimage QuotientAddGroup.continuous_mk
  have hy : Quotient.out x ∈ S := by
    change Q (Quotient.out x) ∈ (trivializationAt (Fin 4→ℂ) V₀ x).baseSet
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x]
    exact mem_baseSet_trivializationAt _ _ _
  rw [ttEndD_entry]
  have he : entryAlt L₀ V₀ x a b (wedge η ξ)=ᶠ[𝓝 (Quotient.out x)]
      (fun y=>∑ j : Fin 4,wedgeCovector (entryAlt L₀ V₀ x a j η y) (entryAlt L₀ V₀ x j b ξ y)) := by
    filter_upwards [hS.mem_nhds hy] with y hy
    exact entryAlt_rawEndWedge L₀ V₀ x a b η ξ y hy
  rw [chartDbar_congr he,chartDbar_finset_sum]
  · rw [entryAlt_add,entryAlt_smul]
    ext v
    simp only [ContinuousAlternatingMap.sum_apply,Pi.add_apply,Pi.smul_apply,
      ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,ttEntry_cast_eval,
      entryAlt_rawEndWedge L₀ V₀ x a b _ _ _ hy,Finset.smul_sum]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [chartDbar_wedge _ _ hS hy hp hr (hη.1 x a j) (hξ.1 x j b)
      (entryAlt_rawWeight L₀ V₀ hη x a j) (entryAlt_rawWeight L₀ V₀ hξ x j b),
      ←ttEndD_entry hg η x a j,←ttEndD_entry hg ξ x j b]
    rfl
  · intro j _
    exact ((contDiff_wedgeCovector k l).comp_contDiffOn
      ((hη.1 x a j).prodMk (hξ.1 x j b))).contDiffAt (hS.mem_nhds hy)
      |>.differentiableAt (by simp)

private theorem ttEndD_trace {k p : ℕ} {η : RawEndForm L₀ V₀ k}
    (hp : p≤k) (hη : rawEndSmoothPure L₀ V₀ p η)
    (hD : rawEndSmoothPure L₀ V₀ p (ttEndD hg η)) :
    TorusDolbeault.dTypeMinus p (rawTraceTorusForm L₀ V₀ hη)=rawTraceTorusForm L₀ V₀ hD := by
  apply TorusSmoothForm.ext_of_lift
  rw [chartDbar_torusLift _ hp ((mem_torusPureForms_iff _ _ _).1 (rawTraceTorusForm_pure L₀ V₀ hη)),
    rawTraceTorusForm_lift,rawTraceTorusForm_lift]
  funext y
  let x : X := Q y
  let z := Quotient.out x
  have hz : Q z=x := Quotient.out_eq x
  let l := z-y
  have hl : l∈L₀ := QuotientAddGroup.eq_iff_sub_mem.1 hz
  let f := fun w : PV=>rawEndTrace L₀ V₀ η (Q w)
  have hper : ∀ w : PV,f (w+l)=f w := by
    intro w
    change rawEndTrace L₀ V₀ η (Q (w+l))=rawEndTrace L₀ V₀ η (Q w)
    rw [QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff l).2 hl,add_zero]
  have hfd : fderiv ℝ f (y+l)=fderiv ℝ f y := by
    rw [←fderiv_comp_add_right,show (fun w=>f (w+l))=f from funext hper]
  have he : chartDbar f (y+l)=chartDbar f y := by
    unfold chartDbar
    rw [hfd]
  rw [show y+l=z by dsimp [l]; abel] at he
  change chartDbar f y=rawEndTrace L₀ V₀ (ttEndD hg η) x
  rw [←he,chartDbar_trace_center L₀ V₀ hη x]
  have hmem : Q (Quotient.out x) ∈ (trivializationAt (Fin 4→ℂ) V₀ x).baseSet := by
    rw [show Q (Quotient.out x)=x from hz]
    exact mem_baseSet_trivializationAt _ _ _
  have hh := rawEndTrace_eq_entries L₀ V₀ (ttEndD hg η) x (Quotient.out x) hmem
  rw [show Q (Quotient.out x)=x from hz] at hh
  rw [hh]
  exact Finset.sum_congr rfl fun a _=>(ttEndD_entry hg η x a a).symm

private theorem ttEndD_nativeAt_center {k : ℕ} (η : RawEndForm L₀ V₀ k)
    (y : PV) (x : X) (hy : Q y=x) :
    ttNativeAt hg (ttEndD hg η) x y=ttD (ttNativeAt hg η x) y := by
  let z := Quotient.out x
  have hz : Q z=x := Quotient.out_eq x
  let l : L₀ := ⟨z-y,QuotientAddGroup.eq_iff_sub_mem.mp (hz.trans hy.symm)⟩
  have hzy : y+l.val=z := by dsimp [l];abel
  have hp := ttNativeAt_D_period hg η x y l
  have hp' := ttNativeAt_period hg (ttEndD hg η) x y l
  rw [hzy] at hp hp'
  rw [←hp,←hp']
  funext a b
  exact ttEndD_entry hg η x a b

private theorem ttEndD_local {k p : ℕ} (η : RawEndForm L₀ V₀ k) (hη : rawEndSmoothPure L₀ V₀ p η)
    (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttNativeAt hg (ttEndD hg η) i y =
      ttD (ttNativeAt hg η i) y := by
  let x := Q y
  let U := Q ⁻¹' ppavBaseSet hg i ∩ Q ⁻¹' ppavBaseSet hg x
  have hx : Q y ∈ ppavBaseSet hg x := self_mem_ppavBaseSet hg x
  have hU : IsOpen U := ((isOpen_ppavBaseSet hg i).preimage
    QuotientAddGroup.continuous_mk).inter ((isOpen_ppavBaseSet hg x).preimage
    QuotientAddGroup.continuous_mk)
  have hy : y ∈ U := ⟨hi,hx⟩
  let A := ppavNativeTransitionMatrix L₀ V₀ x i
  let B := ppavNativeTransitionMatrix L₀ V₀ i x
  let F := ttNativeAt hg η x
  have hA (a b : Fin 4) : DifferentiableAt ℂ (fun z=>A z a b) y :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (ppavNativeTransition_holomorphic hg x i y hx hi) a) b
  have hB (a b : Fin 4) : DifferentiableAt ℂ (fun z=>B z a b) y :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (ppavNativeTransition_holomorphic hg i x y hi hx) a) b
  have hF (a b : Fin 4) : DifferentiableAt ℝ (fun z=>F z a b) y :=
    ((hη.1 x a b).contDiffAt
      (((isOpen_ppavBaseSet hg x).preimage QuotientAddGroup.continuous_mk).mem_nhds hx)).differentiableAt (by simp)
  have hL (a b : Fin 4) : DifferentiableAt ℝ (fun z=>ttLeft A F z a b) y :=
    DifferentiableAt.fun_sum (fun j _ => ((hA a j).restrictScalars ℝ).smul (hF j b))
  have hloc {k : ℕ} (ξ : RawEndForm L₀ V₀ k) (z : PV) (hz : z∈U) :
      ttNativeAt hg ξ i z =
        ttRight (ttLeft A (ttNativeAt hg ξ x)) B z := by
    ext a b v
    have he := ttNativeAt_change hg ξ i x z v hz.1 hz.2
    change _ = A z*ttEval (ttNativeAt hg ξ x) z v*B z at he
    rw [←ttEval_left,←ttEval_right] at he
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a b) he
  have he : ttD (ttNativeAt hg η i) y=ttD (ttRight (ttLeft A F) B) y := by
    apply Matrix.ext
    intro a b
    apply chartDbar_congr
    filter_upwards [hU.mem_nhds hy] with z hz
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt k PV)=>M a b) (hloc η z hz)
  rw [he,ttD_right_holo B (ttLeft A F) y hB hL]
  have hdir := ttD_left_holo A F y hA hF
  rw [hloc (ttEndD hg η) y hy]
  have hc := ttEndD_nativeAt_center hg η y x rfl
  have hleft : ttLeft A (ttNativeAt hg (ttEndD hg η) x) y =
      ttD (ttLeft A F) y := by
    rw [hdir]
    apply Matrix.ext
    intro a b
    exact congrArg (fun H : Matrix (Fin 4) (Fin 4) (Alt (k+1) PV)=>
      ∑ j : Fin 4, A y a j • H j b) hc
  apply Matrix.ext
  intro a b
  exact congrArg (fun H : Matrix (Fin 4) (Fin 4) (Alt (k+1) PV)=>
    ∑ j : Fin 4, B y j b • H a j) hleft


private theorem ttEndD_closed {k p : ℕ} (η : RawEndForm L₀ V₀ k)
    (hp : p≤k) (hη : rawEndSmoothPure L₀ V₀ p η) : rawEndCenterClosed L₀ V₀ (ttEndD hg η) := by
  intro x a b
  let U := Q ⁻¹' ppavBaseSet hg x
  have hU : IsOpen U := (isOpen_ppavBaseSet hg x).preimage QuotientAddGroup.continuous_mk
  have hx : Quotient.out x∈U := by
    change Q (Quotient.out x) ∈ ppavBaseSet hg x
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x]
    exact self_mem_ppavBaseSet hg x
  have he : entryAlt L₀ V₀ x a b (ttEndD hg η)=ᶠ[𝓝 (Quotient.out x)]
      chartDbar (entryAlt L₀ V₀ x a b η) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt (k+1) PV)=>M a b) (ttEndD_local hg η hη x y hy)
  rw [chartDbar_congr he]
  exact chartDbar_squared _ hU hx hp (hη.1 x a b) (entryAlt_rawWeight L₀ V₀ hη x a b)

end GeneralNativeDifferential

end
end TruthMines.Results.WeakSemiregularityObstruction
