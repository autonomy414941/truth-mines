module
import all TruthMines.Core.Geometry.Hodge.Semiregularity.Nonvanishing
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeBundlePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVGeneralEndD

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false






section NativePullProducts

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "X" => ComplexTorus L₀
local notation "X₃" => ComplexTorus L₃
local notation "E" => ppavWitnessBundle g hg
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "Q₃" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₃)))
local notation "pr" => ppavCoverProj g hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private def ttPullCentralPoint (x : X) : X₃ := Q₃ (pr (Quotient.out x))

private def ttPullU (x : X) : Matrix (Fin 4) (Fin 4) ℂ :=
  let y := Quotient.out x
  let z := pr y
  let x₃ := ttPullCentralPoint hg x
  ttA hg x y*ttB (g:=3) le_rfl x₃ z

private def ttPullV (x : X) : Matrix (Fin 4) (Fin 4) ℂ :=
  let y := Quotient.out x
  let z := pr y
  let x₃ := ttPullCentralPoint hg x
  ttA (g:=3) le_rfl x₃ z*ttB hg x y

private theorem ttPull_UV (x : X) : ttPullU hg x*ttPullV hg x=1 := by
  let y := Quotient.out x
  let z := pr y
  let x₃ := ttPullCentralPoint hg x
  have hy : Q y ∈ ppavBaseSet hg x := by rw [show Q y=x from Quotient.out_eq x]; exact self_mem_ppavBaseSet hg x
  have hz : Q₃ z ∈ ppavBaseSet (g:=3) le_rfl x₃ := self_mem_ppavBaseSet (g:=3) le_rfl _
  have hP : ttP (g:=3) le_rfl z=ttP hg y := by simp [ttP,d5CoverProj_three,z]
  have he : ttB (g:=3) le_rfl x₃ z*ttA (g:=3) le_rfl x₃ z*ttB hg x y=ttB hg x y := by
    conv_lhs=>rw [←ttPB hg x y hy,←hP,←Matrix.mul_assoc,ttBAP (g:=3) le_rfl x₃ z hz,hP,ttPB hg x y hy]
  change (ttA hg x y*ttB (g:=3) le_rfl x₃ z)*(ttA (g:=3) le_rfl x₃ z*ttB hg x y)=1
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (ttB (g:=3) le_rfl x₃ z),he,ttAB hg x y hy]

private theorem ttPull_VU (x : X) : ttPullV hg x*ttPullU hg x=1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp (ttPull_UV hg x)

private theorem ttNativePull_eval {k : ℕ} (η : RawEndForm L₃ E₃ k) (x : X) (v : Fin k→PV) :
    nativeEndMatrix L₀ E x x (ttNativePull hg η x v)=
      ttPullU hg x*nativeEndMatrix L₃ E₃ (ttPullCentralPoint hg x) (ttPullCentralPoint hg x)
        (η (ttPullCentralPoint hg x) (pr ∘ v))*ttPullV hg x := by
  let y := Quotient.out x
  let z := pr y
  let x₃ := ttPullCentralPoint hg x
  have hy : Q y ∈ ppavBaseSet hg x := by rw [show Q y=x from Quotient.out_eq x]; exact self_mem_ppavBaseSet hg x
  have hz : Q₃ z ∈ ppavBaseSet (g:=3) le_rfl x₃ := self_mem_ppavBaseSet (g:=3) le_rfl _
  have hP : ttP (g:=3) le_rfl z=ttP hg y := by simp [ttP,d5CoverProj_three,z]
  rw [ttNativePull,ttDescend_center,ttPull_eval,ttLift_eval_local (g:=3) le_rfl η x₃ z _ hz,
    ttNativeAt_eval]
  change ttA hg x y*(ttB (g:=3) le_rfl x₃ z*nativeEndMatrix L₃ E₃ x₃ x₃ (η x₃ (pr ∘ v))*
      ttA (g:=3) le_rfl x₃ z*ttP (g:=3) le_rfl z)*ttB hg x y=_
  rw [hP,Matrix.mul_assoc (ttB (g:=3) le_rfl x₃ z*nativeEndMatrix L₃ E₃ x₃ x₃ (η x₃ (pr ∘ v))) _ _,
    Matrix.mul_assoc (ttA hg x y),Matrix.mul_assoc _ _ (ttB hg x y)]
  simp only [Matrix.mul_assoc,ttPB hg x y hy,ttPullU,ttPullV,y,z,x₃]

private theorem ttNativePull_trace {k : ℕ} (η : RawEndForm L₃ E₃ k) (x : X) (v : Fin k→PV) :
    rawEndTrace L₀ E (ttNativePull hg η) x v =
      rawEndTrace L₃ E₃ η (ttPullCentralPoint hg x) (pr ∘ v) := by
  let y := Quotient.out x
  let z := pr y
  let x₃ := ttPullCentralPoint hg x
  have hmem : Q y ∈ (trivializationAt (Fin 4→ℂ) E x).baseSet := by
    rw [show Q y=x from Quotient.out_eq x]; exact mem_baseSet_trivializationAt _ _ _
  have hmem₃ : Q₃ z ∈ (trivializationAt (Fin 4→ℂ) E₃ x₃).baseSet := mem_baseSet_trivializationAt _ _ _
  have hh := rawEndTrace_eq_entries L₀ E (ttNativePull hg η) x y hmem
  rw [show Q y=x from Quotient.out_eq x] at hh
  have hh₃ := rawEndTrace_eq_entries L₃ E₃ η x₃ z hmem₃
  change rawEndTrace L₃ E₃ η x₃=_ at hh₃
  rw [hh,hh₃,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.sum_apply]
  have h₁ (a : Fin 4) : entryAlt L₀ E x a a (ttNativePull hg η) y v=
      nativeEndMatrix L₀ E x x (ttNativePull hg η x v) a a := by
    have h := ttNativeAt_eval hg (ttNativePull hg η) x y v
    rw [show Q y=x from Quotient.out_eq x] at h
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a a) h
  have h₂ (a : Fin 4) : entryAlt L₃ E₃ x₃ a a η z (pr ∘ v)=
      nativeEndMatrix L₃ E₃ x₃ x₃ (η x₃ (pr ∘ v)) a a := by
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a a) (ttNativeAt_eval (g:=3) le_rfl η x₃ z (pr ∘ v))
  simp_rw [h₁,h₂]
  change Matrix.trace (nativeEndMatrix L₀ E x x (ttNativePull hg η x v))=
    Matrix.trace (nativeEndMatrix L₃ E₃ x₃ x₃ (η x₃ (pr ∘ v)))
  rw [ttNativePull_eval,Matrix.trace_mul_comm,←Matrix.mul_assoc,ttPull_VU,Matrix.one_mul]

private def ttNativeMatrixLM (x : X) : (E x→ₗ[ℂ]E x)→ₗ[ℂ]Matrix (Fin 4) (Fin 4) ℂ where
  toFun := nativeEndMatrix L₀ E x x
  map_add' M N := by
    ext a b
    simp only [Matrix.add_apply,nativeEndMatrix_apply,map_add]
  map_smul' c M := by
    unfold nativeEndMatrix
    dsimp only
    rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,RingHom.id_apply]


private theorem ttNativePull_conj_mul (x : X) (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    (ttPullU hg x*M*ttPullV hg x)*(ttPullU hg x*N*ttPullV hg x)=ttPullU hg x*(M*N)*ttPullV hg x := by
  calc
    _=ttPullU hg x*M*(ttPullV hg x*ttPullU hg x)*N*ttPullV hg x := by simp only [Matrix.mul_assoc]
    _=_ := by rw [ttPull_VU,Matrix.mul_one]; simp only [Matrix.mul_assoc]

private theorem ttNativePull_eval_mul {k l : ℕ} (η : RawEndForm L₃ E₃ k) (ξ : RawEndForm L₃ E₃ l)
    (x : X) (u : Fin k→PV) (w : Fin l→PV) :
    ttPullU hg x*(nativeEndMatrix L₃ E₃ (ttPullCentralPoint hg x) (ttPullCentralPoint hg x)
        (η (ttPullCentralPoint hg x) (pr ∘ u))*
      nativeEndMatrix L₃ E₃ (ttPullCentralPoint hg x) (ttPullCentralPoint hg x)
        (ξ (ttPullCentralPoint hg x) (pr ∘ w)))*ttPullV hg x=
      nativeEndMatrix L₀ E x x (ttNativePull hg η x u)*
      nativeEndMatrix L₀ E x x (ttNativePull hg ξ x w) := by
  rw [ttNativePull_eval hg η x u,ttNativePull_eval hg ξ x w,ttNativePull_conj_mul]

private def ttConjLM (x : X) : Matrix (Fin 4) (Fin 4) ℂ→ₗ[ℂ]Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := ttPullU hg x*M*ttPullV hg x
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

private theorem ttNativePull_evalLM {k : ℕ} (η : RawEndForm L₃ E₃ k) (x : X) (v : Fin k→PV) :
    ttNativeMatrixLM hg x (ttNativePull hg η x v)=
      ttConjLM hg x (ttNativeMatrixLM (g:=3) le_rfl (ttPullCentralPoint hg x) (η (ttPullCentralPoint hg x) (pr ∘ v))) :=
  ttNativePull_eval hg η x v

/-- Shuffle product transport is algebraic; the two fibre coordinate
maps and conjugation enter only through additivity and multiplication. -/
private theorem ttShuffle_mul_transport
    {V W A B M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [Ring M] {k l : ℕ}
    (F : A→+M) (H : B→+M) (C : M→+M)
    (hF : ∀ a b,F (a*b)=F a*F b) (hH : ∀ a b,H (a*b)=H a*H b)
    (hC : ∀ a b,C (a*b)=C a*C b) (fproj : V→W)
    (f : AlternatingMap ℝ W A (Fin k)) (g : AlternatingMap ℝ W A (Fin l))
    (f' : AlternatingMap ℝ V B (Fin k)) (g' : AlternatingMap ℝ V B (Fin l))
    (hf : ∀ u,H (f' u)=C (F (f (fproj ∘ u))))
    (hh : ∀ w,H (g' w)=C (F (g (fproj ∘ w)))) (v : Fin (k+l)→V) :
    C (F ((LinearMap.mul' ℝ A).compAlternatingMap ((f.domCoprod g).domDomCongr finSumFinEquiv) (fproj∘v))) =
    H ((LinearMap.mul' ℝ B).compAlternatingMap ((f'.domCoprod g').domDomCongr finSumFinEquiv) v) := by
  classical
  simp only [LinearMap.compAlternatingMap_apply,AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'',smul_apply,MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply,LinearMap.mul'_apply,map_zsmul_unit]
    apply congrArg ((Equiv.Perm.sign σ) • ·)
    rw [hF,hH,hC]
    congr 1
    · exact (hf _).symm
    · exact (hh _).symm

set_option maxHeartbeats 1500000 in
private theorem ttNativePull_wedge {k l : ℕ} (η : RawEndForm L₃ E₃ k) (ξ : RawEndForm L₃ E₃ l) :
    ttNativePull hg (rawEndWedge L₃ E₃ η ξ)=rawEndWedge L₀ E (ttNativePull hg η) (ttNativePull hg ξ) := by
  classical
  funext x
  apply AlternatingMap.ext
  intro v
  apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
  change ttNativeMatrixLM hg x (ttNativePull hg (rawEndWedge L₃ E₃ η ξ) x v)=ttNativeMatrixLM hg x _
  rw [ttNativePull_evalLM]
  let x₃ := ttPullCentralPoint hg x
  exact ttShuffle_mul_transport
    (ttNativeMatrixLM (g:=3) le_rfl x₃).toAddMonoidHom (ttNativeMatrixLM hg x).toAddMonoidHom (ttConjLM hg x).toAddMonoidHom
    (fun a b=>nativeEndMatrix_mul L₃ E₃ (mem_baseSet_trivializationAt _ _ x₃) a b)
    (fun a b=>nativeEndMatrix_mul L₀ E (mem_baseSet_trivializationAt _ _ x) a b)
    (fun a b=>(ttNativePull_conj_mul hg x a b).symm)
    pr (η x₃) (ξ x₃) (ttNativePull hg η x) (ttNativePull hg ξ x)
    (fun u=>ttNativePull_evalLM hg η x u) (fun w=>ttNativePull_evalLM hg ξ x w) v

private theorem ttRawInterior_eval {k : ℕ} (η : RawEndForm L₀ E (k+1)) (u : PV) (x : X) (v : Fin k→PV) :
    rawEndHoloInterior L₀ E u η x v=(1/2:ℂ) • (η x (Matrix.vecCons u v)-Complex.I • η x (Matrix.vecCons (Complex.I • u) v)) := rfl

set_option maxHeartbeats 1200000 in
private theorem ttNativePull_holoInterior {k : ℕ} (η : RawEndForm L₃ E₃ (k+1)) (u : PV) :
    rawEndHoloInterior L₀ E u (ttNativePull hg η)=
      ttNativePull hg (rawEndHoloInterior L₃ E₃ (pr u) η) := by
  funext x
  apply AlternatingMap.ext
  intro v
  apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
  have h := ttNativePull_evalLM hg (rawEndHoloInterior L₃ E₃ (pr u) η) x v
  change ttNativeMatrixLM hg x (rawEndHoloInterior L₀ E u (ttNativePull hg η) x v)=
    ttNativeMatrixLM hg x (ttNativePull hg (rawEndHoloInterior L₃ E₃ (pr u) η) x v)
  rw [h,ttRawInterior_eval hg (ttNativePull hg η) u x v,
    ttRawInterior_eval (g:=3) le_rfl η (pr u) (ttPullCentralPoint hg x) (pr ∘ v)]
  have hc (z : PV) : pr ∘ Matrix.vecCons z v=Matrix.vecCons (pr z) (pr ∘ v) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  simp only [map_smul,map_sub,ttNativePull_evalLM,hc]

end NativePullProducts

end
end TruthMines.Results.WeakSemiregularityObstruction
