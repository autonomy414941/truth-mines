module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex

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
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000


section NativeExtComparison

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "δ" => ttDifferential

local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0

-- The fiber's native additive and complex-linear structure is its
-- constant underlying Fin 4→ℂ fiber. Giving these instances explicitly
-- avoids typeclass normalization of the entire Cramer cocycle.
local instance ttNativeFiberAdd (x : X) : AddCommGroup (E x) :=
  inferInstanceAs (AddCommGroup (Fin 4→ℂ))
local instance ttNativeFiberModule (x : X) : Module ℂ (E x) :=
  inferInstanceAs (Module ℂ (Fin 4→ℂ))

local instance ttNativeRawAddGroup (k : ℕ) :
    AddCommGroup (RawEndForm L₀ E k) := Pi.addCommGroup
local instance ttNativeRawModule (k : ℕ) :
    Module ℂ (RawEndForm L₀ E k) := Pi.module _ _ _

private def ttLiftSection {k : ℕ} (η : RawEndForm L₀ E k)
    (hη : rawEndSmoothPure L₀ E 0 η) : ttSections A A k :=
  ⟨ttLift hg η,ttLift_smooth hg hη,ttLift_pure hg hη,ttLift_deck hg η⟩

private theorem ttLiftSection_val {k : ℕ} (η : RawEndForm L₀ E k)
    (hη : rawEndSmoothPure L₀ E 0 η) :
    (ttLiftSection hg η hη).val=ttLift hg η := rfl

private theorem ttLift_G_zero_raw {k : ℕ} (η : RawEndForm L₀ E k) :
    ttLeft (ttG hg) (ttLift hg η)=0 := by
  apply ttForm_ext
  intro y v
  rw [ttEval_zero,ttEval_left,ttLift_eval_local hg η (Q y) y v (self_mem_ppavBaseSet hg _)]
  simp only [←Matrix.mul_assoc,ttGB hg _ y (self_mem_ppavBaseSet hg _),Matrix.zero_mul]

private theorem ttLiftSection_G_zero {k : ℕ} (η : RawEndForm L₀ E k)
    (hη : rawEndSmoothPure L₀ E 0 η) :
    ttGA hg A k (ttLiftSection hg η hη)=0 :=
  Subtype.ext (ttLift_G_zero_raw hg η)

private theorem ttLiftSection_P_right {k : ℕ} (η : RawEndForm L₀ E k)
    (hη : rawEndSmoothPure L₀ E 0 η) :
    ttAP hg A k (ttLiftSection hg η hη)=ttLiftSection hg η hη := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttRight (ttLift hg η) (ttP hg)) y v=ttEval (ttLift hg η) y v
  rw [ttEval_right]
  exact (ttLift_kernel hg η y v).2

private theorem ttSection_kernel {k : ℕ} (C : ttSections A A k)
    (h : ttGA hg A k C=0) (y : PV) (v : Fin k→PV) :
    ttP hg y*ttEval C.val y v=ttEval C.val y v := by
  have hp := ttPA_of_G_zero hg A k C h
  have he := congrArg (fun H : ttSections A A k=>ttEval H.val y v) hp
  change ttEval (ttLeft (ttP hg) C.val) y v=ttEval C.val y v at he
  rw [ttEval_left] at he
  exact he

private theorem ttSection_right {k : ℕ} (C : ttSections A A k)
    (h : ttAP hg A k C=C) (y : PV) (v : Fin k→PV) :
    ttEval C.val y v*ttP hg y=ttEval C.val y v := by
  have he := congrArg (fun H : ttSections A A k=>ttEval H.val y v) h
  change ttEval (ttRight C.val (ttP hg)) y v=ttEval C.val y v at he
  rw [ttEval_right] at he
  exact he

private def ttDescendSection {k : ℕ} (C : ttSections A A k)
    (h : ttGA hg A k C=0) :
    {η : RawEndForm L₀ E k // rawEndSmoothPure L₀ E 0 η} :=
  ⟨ttDescend hg C.val,ttDescend_smoothPure hg C.val C.property.2.2
    (ttSection_kernel hg C h) C.property.1 C.property.2.1⟩

private theorem ttDescendSection_val {k : ℕ} (C : ttSections A A k)
    (h : ttGA hg A k C=0) : (ttDescendSection hg C h).val=ttDescend hg C.val := by
  unfold ttDescendSection
  rfl

private theorem ttLift_descend_raw {k : ℕ} (C : ttForm g 10 10 k)
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J C)
    (h : ∀ y v,ttP hg y*ttEval C y v=ttEval C y v)
    (hP : ∀ y v,ttEval C y v*ttP hg y=ttEval C y v) :
    ttLift hg (ttDescend hg C)=C := by
  apply ttForm_ext
  intro y v
  let i := Q y
  have hi := self_mem_ppavBaseSet hg i
  have hlocal := ttDescend_local hg C hF h i y hi
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt k PV)=>
    (fun a b=>M a b v : Matrix (Fin 4) (Fin 4) ℂ)) hlocal
  change ttEval (ttNativeAt hg (ttDescend hg C) i) y v=
    ttEval (ttRight (ttLeft (ttA hg i) C) (ttB hg i)) y v at he
  rw [ttEval_right,ttEval_left] at he
  rw [ttLift_eval_local hg (ttDescend hg C) i y v hi,he]
  calc
    _ = ttB hg i y*ttA hg i y*ttEval C y v*
        (ttB hg i y*ttA hg i y*ttP hg y) := by simp only [Matrix.mul_assoc]
    _ = (ttB hg i y*ttA hg i y)*ttEval C y v*ttP hg y := by rw [ttBAP hg i y hi]
    _ = (ttB hg i y*ttA hg i y)*(ttP hg y*ttEval C y v)*ttP hg y := by rw [h]
    _ = _ := by
      rw [←Matrix.mul_assoc,ttBAP hg i y hi,h,hP]

private theorem ttLift_descendSection {k : ℕ} (C : ttSections A A k)
    (h : ttGA hg A k C=0) (hP : ttAP hg A k C=C) :
    ttLiftSection hg (ttDescendSection hg C h).val (ttDescendSection hg C h).property=C := by
  apply Subtype.ext
  rw [ttLiftSection_val,ttDescendSection_val]
  exact ttLift_descend_raw hg C.val C.property.2.2
    (ttSection_kernel hg C h) (ttSection_right hg C hP)

private theorem ttLift_add_raw {k : ℕ} (η ξ : RawEndForm L₀ E k) :
    ttLift hg (η+ξ)=ttLift hg η+ttLift hg ξ := by
  apply ttForm_ext
  intro y v
  let i := Q y
  have hi := self_mem_ppavBaseSet hg i
  rw [ttEval_add,ttLift_eval_local hg (η+ξ) i y v hi,
    ttLift_eval_local hg η i y v hi,ttLift_eval_local hg ξ i y v hi]
  have he : ttEval (ttNativeAt hg (η+ξ) i) y v=
      ttEval (ttNativeAt hg η i) y v+ttEval (ttNativeAt hg ξ i) y v := by
    rw [ttNativeAt_eval,ttNativeAt_eval,ttNativeAt_eval]
    change nativeEndMatrix L₀ E i (Q y) (η (Q y) v+ξ (Q y) v)=_
    unfold nativeEndMatrix
    dsimp only
    rw [LinearMap.add_comp,LinearMap.comp_add,map_add]
  rw [he,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]

private theorem ttLift_smul_raw {k : ℕ} (c : ℂ) (η : RawEndForm L₀ E k) :
    ttLift hg (c • η)=c • ttLift hg η := by
  apply ttForm_ext
  intro y v
  let i := Q y
  have hi := self_mem_ppavBaseSet hg i
  rw [ttEval_smul,ttLift_eval_local hg (c • η) i y v hi,
    ttLift_eval_local hg η i y v hi]
  have he : ttEval (ttNativeAt hg (c • η) i) y v=c • ttEval (ttNativeAt hg η i) y v := by
    rw [ttNativeAt_eval,ttNativeAt_eval]
    change nativeEndMatrix L₀ E i (Q y) (c • η (Q y) v)=_
    unfold nativeEndMatrix
    dsimp only
    rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul]
  rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]

private def ttLiftNative (q : ℕ) :
    BundleEndPureForm L₀ E 0 q →ₗ[ℂ] ttSections A A (0+q) where
  toFun η := ttLiftSection hg η.val η.property
  map_add' η ξ := Subtype.ext (ttLift_add_raw hg η.val ξ.val)
  map_smul' c η := Subtype.ext (ttLift_smul_raw hg c η.val)

private theorem ttLiftNative_val (q : ℕ) (η : BundleEndPureForm L₀ E 0 q) :
    (ttLiftNative hg q η).val=ttLift hg η.val := by
  unfold ttLiftNative
  exact ttLiftSection_val hg η.val η.property

private theorem ttRightP_val {k : ℕ} (C : ttSections A A k) :
    (ttAP hg A k C).val=ttRight C.val (ttP hg) := rfl

private theorem ttDifferential_val {k : ℕ} (C : ttSections A A k) :
    (δ A A k C).val=ttD C.val := rfl

private theorem ttLift_D_raw {q : ℕ} (η : BundleEndPureForm L₀ E 0 q) :
    ttRight (ttD (ttLift hg η.val)) (ttP hg)=
      ttLift hg (bundleEndDolbeaultD L₀ E 0 q η) := by
  apply ttForm_ext
  intro y v
  let i := Q y
  have hi := self_mem_ppavBaseSet hg i
  have h := ttLift_D_restrict hg η i y hi
  have he := congrArg (fun M : Matrix (Fin 10) (Fin 4) (Alt ((0+q)+1) PV)=>
    (fun a b=>M a b v : Matrix (Fin 10) (Fin 4) ℂ)) h
  change ttEval (ttRight (ttD (ttLift hg η.val)) (ttB hg i)) y v=
    ttEval (ttLeft (ttB hg i) (ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 q η) i)) y v at he
  rw [ttEval_right,ttEval_left] at he
  rw [ttEval_right,ttLift_eval_local hg (bundleEndDolbeaultD L₀ E 0 q η) i y v hi]
  calc
    _ = ttEval (ttD (ttLift hg η.val)) y v*(ttB hg i y*ttA hg i y*ttP hg y) := by
      rw [ttBAP hg i y hi]
    _ = (ttEval (ttD (ttLift hg η.val)) y v*ttB hg i y)*ttA hg i y*ttP hg y := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

private theorem ttLiftNative_D {q : ℕ} (η : BundleEndPureForm L₀ E 0 q)
    (hD : rawEndSmoothPure L₀ E 0 (bundleEndDolbeaultD L₀ E 0 q η)) :
    ttAP hg A ((0+q)+1) (δ A A (0+q) (ttLiftNative hg q η)) =
      ttLiftSection hg (bundleEndDolbeaultD L₀ E 0 q η) hD := by
  apply Subtype.ext
  rw [ttRightP_val,ttDifferential_val,ttLiftNative_val,ttLiftSection_val]
  exact ttLift_D_raw hg η

private theorem ttDescend_D_raw {q : ℕ} (C : ttForm g 10 10 (0+q))
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J C)
    (hC : ∀ y v,ttP hg y*ttEval C y v=ttEval C y v)
    (hs : ∀ a b,ContDiff ℝ ∞ (fun y=>C y a b)) (hp : ttPure C) :
    bundleEndDolbeaultD L₀ E 0 q ⟨ttDescend hg C,
      ttDescend_smoothPure hg C hF hC hs hp⟩ =
        ttDescend hg (ttRight (ttD C) (ttP hg)) := by
  funext x
  apply AlternatingMap.ext
  intro v
  apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
  let y := Quotient.out x
  have hy : Q y=x := Quotient.out_eq x
  have hi : Q y ∈ ppavBaseSet hg x := by rw [hy]; exact self_mem_ppavBaseSet hg _
  have h := ttDescend_D_local hg C hF hC hs hp x y hi
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt ((0+q)+1) PV)=>
    (fun a b=>M a b v : Matrix (Fin 4) (Fin 4) ℂ)) h
  change ttEval (ttNativeAt hg _ x) y v =
    ttEval (ttRight (ttLeft (ttA hg x) (ttD C)) (ttB hg x)) y v at he
  rw [ttNativeAt_eval,hy,ttEval_right,ttEval_left] at he
  rw [he,ttDescend_center]
  change ttA hg x y*ttEval (ttD C) y v*ttB hg x y =
    ttA hg x y*ttEval (ttRight (ttD C) (ttP hg)) y v*ttB hg x y
  rw [ttEval_right]
  calc
    _ = ttA hg x y*ttEval (ttD C) y v*(ttP hg y*ttB hg x y) := by rw [ttPB hg x y hi]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem ttDescendSection_D {q : ℕ} (C : ttSections A A (0+q))
    (hC : ttGA hg A (0+q) C=0) (_hP : ttAP hg A (0+q) C=C) :
    bundleEndDolbeaultD L₀ E 0 q
      ⟨(ttDescendSection hg C hC).val,(ttDescendSection hg C hC).property⟩ =
        ttDescend hg (ttAP hg A ((0+q)+1) (δ A A (0+q) C)).val := by
  have he : (⟨(ttDescendSection hg C hC).val,(ttDescendSection hg C hC).property⟩ :
      BundleEndPureForm L₀ E 0 q) = ⟨ttDescend hg C.val,
        ttDescend_smoothPure hg C.val C.property.2.2 (ttSection_kernel hg C hC)
          C.property.1 C.property.2.1⟩ := by
    apply Subtype.ext
    exact ttDescendSection_val hg C hC
  rw [he,ttRightP_val,ttDifferential_val]
  exact ttDescend_D_raw hg C.val C.property.2.2 (ttSection_kernel hg C hC)
    C.property.1 C.property.2.1

local instance ttSectionAdd {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    AddCommGroup ↥(ttSections C D k) := (ttSections C D k).addCommGroup
local instance ttSectionModule {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    Module ℂ ↥(ttSections C D k) := (ttSections C D k).module

local instance ttCyclesAdd (n : ℕ) :
    AddCommGroup ↥(LinearMap.ker (ttTotalD hg n)) :=
  (ttTotalD hg n).ker.addCommGroup
local instance ttCyclesModule (n : ℕ) :
    Module ℂ ↥(LinearMap.ker (ttTotalD hg n)) :=
  (ttTotalD hg n).ker.module

private theorem ttDescend_zero_raw (k : ℕ) :
    ttDescend hg (0 : ttForm g 10 10 k)=0 := by
  funext x
  apply AlternatingMap.ext
  intro v
  unfold ttDescend ttLeft ttRight
  simp [LinearMap.compAlternatingMap_apply,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]

private theorem ttLift_zero_raw (k : ℕ) :
    ttLift hg (0 : RawEndForm L₀ E k)=0 := by
  apply ttForm_ext
  intro y v
  rw [ttEval_zero,ttLift_eval_local hg (0:RawEndForm L₀ E k) (Q y) y v (self_mem_ppavBaseSet hg _),
    ttNativeAt_eval]
  change ttB hg (Q y) y * nativeEndMatrix L₀ E (Q y) (Q y) 0 * ttA hg (Q y) y * ttP hg y = 0
  rw [nativeEndMatrix_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]

private def ttDescendPure {q : ℕ} (C : ttSections A A (0+q))
    (hC : ttGA hg A (0+q) C=0) : BundleEndPureForm L₀ E 0 q :=
  ⟨(ttDescendSection hg C hC).val,(ttDescendSection hg C hC).property⟩

private theorem ttDescendPure_val {q : ℕ} (C : ttSections A A (0+q))
    (hC : ttGA hg A (0+q) C=0) :
    (ttDescendPure hg C hC).val=ttDescend hg C.val := by
  unfold ttDescendPure
  exact ttDescendSection_val hg C hC

private theorem ttDescendPure_D {q : ℕ} (C : ttSections A A (0+q))
    (hC : ttGA hg A (0+q) C=0) (hP : ttAP hg A (0+q) C=C) :
    bundleEndDolbeaultD L₀ E 0 q (ttDescendPure hg C hC) =
      ttDescend hg (ttAP hg A ((0+q)+1) (δ A A (0+q) C)).val := by
  unfold ttDescendPure
  exact ttDescendSection_D hg C hC hP

/-- An actual total cocycle is mapped into the frozen native cohomology.
The outer right and left projector conditions are proved, not assumed. -/
private def ttNativeCycle₂ (F : LinearMap.ker (ttTotalD hg 1)) :
    bundleEndDolbeaultClosed L₀ E 0 2 := by
  let C := ttRetract hg 1 F.val
  have hG := ttRetract_G_zero hg 1 F.val
  let η := ttDescendPure hg (q:=2) C hG
  have hη := ttDescendPure_D hg (q:=2) C hG (ttRetract_P_right hg 1 F.val)
  have hd := ttRetract_chain hg 1 F.val
  rw [show ttTotalD hg 1 F.val=0 from F.property,map_zero] at hd
  have he : ttAP hg A 3 (δ A A 2 C)=0 := hd.symm
  have h : bundleEndDolbeaultD L₀ E 0 2 η=0 := by
    change bundleEndDolbeaultD L₀ E 0 2 (ttDescendPure hg C hG)=0
    rw [hη,he]
    exact ttDescend_zero_raw hg 3
  exact ⟨η,h⟩

private theorem ttNativeCycle₂_val (F : LinearMap.ker (ttTotalD hg 1)) :
    (ttNativeCycle₂ hg F).val.val=ttDescend hg (ttRetract hg 1 F.val).val := by
  unfold ttNativeCycle₂
  exact ttDescendPure_val _ _ _

/-- Native closed forms have canonical genuinely closed two-column lifts. -/
private def ttNativeInclude₂ (η : bundleEndDolbeaultClosed L₀ E 0 2) :
    LinearMap.ker (ttTotalD hg 1) := by
  let C := ttLiftNative hg 2 η.val
  have hGC : ttGA hg A 2 C=0 := ttLiftSection_G_zero hg η.val.val η.val.property
  have hPC : ttAP hg A 2 C=C := ttLiftSection_P_right hg η.val.val η.val.property
  have hδCP : ttAP hg A 3 (δ A A 2 C)=0 := by
    have hD : rawEndSmoothPure L₀ E 0 (bundleEndDolbeaultD L₀ E 0 2 η.val) := by
      rw [show bundleEndDolbeaultD L₀ E 0 2 η.val=0 from η.property]
      exact (show (0 : BundleEndPureForm L₀ E 0 3).val ∈ BundleEndPureForm L₀ E 0 3 from (0 : BundleEndPureForm L₀ E 0 3).property)
    dsimp only [C]
    rw [ttLiftNative_D hg η.val hD]
    apply Subtype.ext
    rw [ttLiftSection_val,show bundleEndDolbeaultD L₀ E 0 2 η.val=0 from η.property]
    exact ttLift_zero_raw hg 3
  let U := ttAR hg A 3 (δ A A 2 C)
  have hδC : ttAG hg A 3 U=δ A A 2 C := by
    have hh := ttAP_id_sub_RG hg A 3 (δ A A 2 C)
    rw [hδCP] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have hGU : ttGA hg B 3 U=0 := by
    dsimp [U]
    rw [ttGA_AR,←ttD_GA,hGC,map_zero,map_zero]
  have hδU : δ A B 3 U=0 := by
    have hh := congrArg (δ A A 3) hδC
    rw [ttD_AG,ttDifferential_squared] at hh
    have hh' := congrArg (ttAR hg A 4) hh
    simpa only [ttAR_AG,map_zero] using hh'
  refine ⟨(U,C,0,0),?_⟩
  change ttTotalD hg 1 (U,C,0,0)=0
  apply Prod.ext hδU
  apply Prod.ext
  · change δ A A 2 C+ttSign 3 • ttAG hg A 3 U=0
    rw [hδC,show ttSign 3 = -1 by norm_num [ttSign],ttSec_neg_smul,one_smul,
      ttSec_add_neg_cancel]
  · apply Prod.ext
    · change δ B B 2 0+ttSign 3 • ttGA hg B 3 U=0
      simp [hGU]
    · change δ B A 1 0+ttSign 2 • (ttGA hg A 2 C-ttAG hg B 2 0)=0
      rw [map_zero,zero_add,hGC,map_zero,ttSec_sub_self,smul_zero]

private theorem ttNativeInclude₂_val (η : bundleEndDolbeaultClosed L₀ E 0 2) :
    (ttNativeInclude₂ hg η).val=
      (ttAR hg A 3 (δ A A 2 (ttLiftNative hg 2 η.val)),
        ttLiftNative hg 2 η.val,0,0) := by
  unfold ttNativeInclude₂
  rfl

private theorem ttNativeInclude₂_retract (η : bundleEndDolbeaultClosed L₀ E 0 2) :
    ttRetract hg 1 (ttNativeInclude₂ hg η).val=ttLiftNative hg 2 η.val := by
  rw [ttNativeInclude₂_val]
  let C := ttLiftNative hg 2 η.val
  change ttAP hg A 2 (ttPA hg A 2 (C+ttSign 2 • δ A A 1 (ttRA hg A 1 0)))=C
  simp only [map_zero,smul_zero,add_zero]
  rw [ttPA_of_G_zero hg A 2 C (ttLiftSection_G_zero hg η.val.val η.val.property)]
  exact ttLiftSection_P_right hg η.val.val η.val.property

private theorem ttNativeRetract_include₂ (η : bundleEndDolbeaultClosed L₀ E 0 2) :
    ttNativeCycle₂ hg (ttNativeInclude₂ hg η)=η := by
  apply Subtype.ext
  apply Subtype.ext
  rw [ttNativeCycle₂_val,ttNativeInclude₂_retract,ttLiftNative_val]
  exact ttDescend_lift hg η.val.val

/-- If a lifted native two-cocycle becomes a boundary in the true total
complex then it was a native boundary. In particular this gives an
injection on the frozen Ext², not just on a finite-dimensional model. -/
private theorem ttNativeInclude₂_exact_of_boundary
    (η : bundleEndDolbeaultClosed L₀ E 0 2)
    (u : ttTotal hg 0) (he : ttTotalD hg 0 u=(ttNativeInclude₂ hg η).val) :
    η ∈ bundleEndDolbeaultExact L₀ E 0 2 := by
  let C := ttRetract hg 0 u
  have hG := ttRetract_G_zero hg 0 u
  have hP := ttRetract_P_right hg 0 u
  let ξ : BundleEndPureForm L₀ E 0 1 :=
    ⟨(ttDescendSection hg C hG).val,(ttDescendSection hg C hG).property⟩
  have hd := ttRetract_chain hg 0 u
  rw [he] at hd
  have hc := ttNativeInclude₂_retract hg η
  rw [hc] at hd
  have heq : bundleEndDolbeaultD L₀ E 0 1 ξ=η.val.val := by
    rw [ttDescendSection_D hg C hG hP]
    change ttDescend hg (ttAP hg A 2 (δ A A 1 C)).val=_
    rw [←hd]
    exact ttDescend_lift hg η.val.val
  change _ ∈ LinearMap.range _
  refine ⟨ξ,?_⟩
  simpa [rawEndCast] using heq

private def ttNativeInclude₂LM :
    bundleEndDolbeaultClosed L₀ E 0 2 →ₗ[ℂ] LinearMap.ker (ttTotalD hg 1) where
  toFun := ttNativeInclude₂ hg
  map_add' η ξ := by
    apply Subtype.ext
    rw [ttNativeInclude₂_val]
    change (ttAR hg A 3 (δ A A 2 (ttLiftNative hg 2 (η.val+ξ.val))),
        ttLiftNative hg 2 (η.val+ξ.val),0,0) = _
    rw [Submodule.coe_add,ttNativeInclude₂_val,ttNativeInclude₂_val]
    simp only [map_add,Prod.mk_add_mk,zero_add]
  map_smul' c η := by
    apply Subtype.ext
    rw [ttNativeInclude₂_val]
    change (ttAR hg A 3 (δ A A 2 (ttLiftNative hg 2 (c • η.val))),
        ttLiftNative hg 2 (c • η.val),0,0) = _
    rw [Submodule.coe_smul,ttNativeInclude₂_val]
    simp only [map_smul,RingHom.id_apply,Prod.smul_mk,smul_zero]

private def ttNativeInclude₁ (ξ : BundleEndPureForm L₀ E 0 1) :
    ttTotal hg 0 :=
  let C := ttLiftNative hg 1 ξ
  (-ttAR hg A 2 (δ A A 1 C),C,0,0)

private theorem ttNativeInclude₁_D
    (ξ : BundleEndPureForm L₀ E 0 1) (η : bundleEndDolbeaultClosed L₀ E 0 2)
    (h : bundleEndDolbeaultD L₀ E 0 1 ξ=η.val.val) :
    ttTotalD hg 0 (ttNativeInclude₁ hg ξ)=(ttNativeInclude₂ hg η).val := by
  let F := ttTotalD hg 0 (ttNativeInclude₁ hg ξ)
  let H := (ttNativeInclude₂ hg η).val
  have hF : ttTotalD hg 1 F=0 := ttTotalD_squared hg 0 _
  have hH : ttTotalD hg 1 H=0 := (ttNativeInclude₂ hg η).property
  have hD : rawEndSmoothPure L₀ E 0 (bundleEndDolbeaultD L₀ E 0 1 ξ) :=
    h.symm ▸ η.val.property
  have hC : F.2.1=H.2.1 := by
    dsimp only [F,H]
    rw [ttNativeInclude₂_val]
    change δ A A 1 (ttLiftNative hg 1 ξ)+ttSign 2 •
      ttAG hg A 2 (-ttAR hg A 2 (δ A A 1 (ttLiftNative hg 1 ξ)))=ttLiftNative hg 2 η.val
    rw [show ttSign 2 = 1 by norm_num [ttSign],one_smul,ttSec_map_neg,
      ←sub_eq_add_neg,←ttAP_id_sub_RG,ttLiftNative_D hg ξ hD]
    apply Subtype.ext
    rw [ttLiftSection_val,ttLiftNative_val,h]
  have hG : ttGA hg A 1 (ttLiftNative hg 1 ξ)=0 :=
    ttLiftSection_G_zero hg ξ.val ξ.property
  have hB : F.2.2.1=H.2.2.1 := by
    dsimp only [F,H]
    rw [ttNativeInclude₂_val]
    change δ B B 1 0+ttSign 2 • ttGA hg B 2
      (-ttAR hg A 2 (δ A A 1 (ttLiftNative hg 1 ξ)))=0
    simp only [map_zero,zero_add,ttSec_map_neg,ttGA_AR,←ttD_GA,
      hG,map_zero,neg_zero,smul_zero]
  have hV : F.2.2.2=H.2.2.2 := by
    dsimp only [F,H]
    rw [ttNativeInclude₂_val]
    change δ B A 0 0+ttSign 1 •
      (ttGA hg A 1 (ttLiftNative hg 1 ξ)-ttAG hg B 1 0)=0
    simp only [map_zero,zero_add,hG,ttSec_sub_self,smul_zero]
  exact ttNormalized_unique hg 1 F H hF hH hC hB hV

private def ttBoundaries₂ : Submodule ℂ (LinearMap.ker (ttTotalD hg 1)) :=
  (LinearMap.range (ttTotalD hg 0)).comap (LinearMap.ker (ttTotalD hg 1)).subtype

private abbrev ttCohom₂ : Type := ↥(LinearMap.ker (ttTotalD hg 1)) ⧸ ttBoundaries₂ hg

private theorem ttNativeInclude₂_exact_iff
    (η : bundleEndDolbeaultClosed L₀ E 0 2) :
    ttNativeInclude₂ hg η ∈ ttBoundaries₂ hg ↔ η ∈ bundleEndDolbeaultExact L₀ E 0 2 := by
  constructor
  · rintro ⟨u,hu⟩
    exact ttNativeInclude₂_exact_of_boundary hg η u hu
  · rintro ⟨ξ,hξ⟩
    have h : bundleEndDolbeaultD L₀ E 0 1 ξ=η.val.val := by
      simpa [rawEndCast] using hξ
    exact ⟨ttNativeInclude₁ hg ξ,ttNativeInclude₁_D hg ξ η h⟩

private def ttNativeIncludeExt₂ :
    BundleDolbeaultExt L₀ E 2 →ₗ[ℂ] ttCohom₂ hg :=
  (bundleEndDolbeaultExact L₀ E 0 2).liftQ
    ((ttBoundaries₂ hg).mkQ.comp (ttNativeInclude₂LM hg)) (by
      intro η hη
      change (ttBoundaries₂ hg).mkQ (ttNativeInclude₂ hg η)=0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact (ttNativeInclude₂_exact_iff hg η).mpr hη)

private theorem ttNativeIncludeExt₂_mkQ (η : bundleEndDolbeaultClosed L₀ E 0 2) :
    ttNativeIncludeExt₂ hg ((bundleEndDolbeaultExact L₀ E 0 2).mkQ η)=
      (ttBoundaries₂ hg).mkQ (ttNativeInclude₂ hg η) := rfl

private theorem ttNativeIncludeExt₂_injective :
    Function.Injective (ttNativeIncludeExt₂ hg) := by
  apply (LinearMap.ker_eq_bot.mp _)
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨η,rfl⟩ := (bundleEndDolbeaultExact L₀ E 0 2).mkQ_surjective x
  have h : (ttBoundaries₂ hg).mkQ (ttNativeInclude₂ hg η)=0 := by
    change ttNativeIncludeExt₂ hg ((bundleEndDolbeaultExact L₀ E 0 2).mkQ η)=0 at hx
    rw [ttNativeIncludeExt₂_mkQ] at hx
    exact hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  change (bundleEndDolbeaultExact L₀ E 0 2).mkQ η=0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact (ttNativeInclude₂_exact_iff hg η).mp h

private theorem ttRetract_normalized₂ (H : LinearMap.ker (ttTotalD hg 1))
    (hv : H.val.2.2.2=0)
    (hg' : ttGA hg A 2 H.val.2.1=0)
    (hp : ttAP hg A 2 H.val.2.1=H.val.2.1) :
    ttRetract hg 1 H.val=H.val.2.1 := by
  change ttAP hg A 2 (ttPA hg A 2 (H.val.2.1+ttSign 2 •
    δ A A 1 (ttRA hg A 1 H.val.2.2.2)))=_
  rw [hv,map_zero,map_zero,smul_zero,add_zero,
    ttPA_of_G_zero hg A 2 H.val.2.1 hg',hp]

private theorem ttNativeLift_retract₂ (H : LinearMap.ker (ttTotalD hg 1)) :
    ttLiftNative hg 2 (ttNativeCycle₂ hg H).val=ttRetract hg 1 H.val := by
  apply Subtype.ext
  rw [ttLiftNative_val,ttNativeCycle₂_val]
  let C := ttRetract hg 1 H.val
  exact ttLift_descend_raw hg C.val C.property.2.2
    (ttSection_kernel hg C (ttRetract_G_zero hg 1 H.val))
    (ttSection_right hg C (ttRetract_P_right hg 1 H.val))

private theorem ttNativeInclude_normalized₂ (H : LinearMap.ker (ttTotalD hg 1))
    (hv : H.val.2.2.2=0) (hb : H.val.2.2.1=0)
    (hg' : ttGA hg A 2 H.val.2.1=0)
    (hp : ttAP hg A 2 H.val.2.1=H.val.2.1) :
    (ttNativeInclude₂ hg (ttNativeCycle₂ hg H)).val=H.val := by
  apply ttNormalized_unique hg 1 _ _ (ttNativeInclude₂ hg _).property H.property
  · rw [ttNativeInclude₂_val,ttNativeLift_retract₂,ttRetract_normalized₂ hg H hv hg' hp]
  · rw [ttNativeInclude₂_val]; exact hb.symm
  · rw [ttNativeInclude₂_val]; exact hv.symm

private theorem ttCohom₂_mkQ_eq (F H : LinearMap.ker (ttTotalD hg 1)) (u : ttTotal hg 0)
    (h : H.val=F.val-ttTotalD hg 0 u) :
    (ttBoundaries₂ hg).mkQ H=(ttBoundaries₂ hg).mkQ F := by
  apply sub_eq_zero.mp
  rw [←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨-u,?_⟩
  rw [map_neg]
  change -(ttTotalD hg 0 u)=H.val-F.val
  rw [h]
  abel

private theorem ttNativeIncludeExt₂_surjective_on_rep
    (F : LinearMap.ker (ttTotalD hg 1)) :
    ∃ η : bundleEndDolbeaultClosed L₀ E 0 2,
      (ttBoundaries₂ hg).mkQ (ttNativeInclude₂ hg η)=(ttBoundaries₂ hg).mkQ F := by
  obtain ⟨u,hu⟩ := ttNormalize hg 0 F.val F.property
  let H : LinearMap.ker (ttTotalD hg 1) :=
    ⟨F.val-ttTotalD hg 0 u,ttCycle_sub_boundary hg 0 F.property u⟩
  let η := ttNativeCycle₂ hg H
  have hinc := ttNativeInclude_normalized₂ hg H hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  refine ⟨η,ttCohom₂_mkQ_eq hg F (ttNativeInclude₂ hg η) u ?_⟩
  exact hinc

private theorem ttNativeIncludeExt₂_surjective :
    Function.Surjective (ttNativeIncludeExt₂ hg) := by
  intro x
  obtain ⟨F,rfl⟩ := (ttBoundaries₂ hg).mkQ_surjective x
  obtain ⟨η,hη⟩ := ttNativeIncludeExt₂_surjective_on_rep hg F
  refine ⟨(bundleEndDolbeaultExact L₀ E 0 2).mkQ η,?_⟩
  rw [ttNativeIncludeExt₂_mkQ]
  exact hη

/-- Native Ext² is linearly equivalent to the endomorphism total-cochain
cohomology of the actual holomorphic theta presentation. In particular
the smooth splitting is not used to falsely identify the holomorphic
summands individually. -/
private def ttNativeExt₂Equiv :
    BundleDolbeaultExt L₀ E 2 ≃ₗ[ℂ] ttCohom₂ hg :=
  LinearEquiv.ofBijective (ttNativeIncludeExt₂ hg)
    ⟨ttNativeIncludeExt₂_injective hg,ttNativeIncludeExt₂_surjective hg⟩

end NativeExtComparison

end
end TruthMines.Results.WeakSemiregularityObstruction
