module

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

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section EquivariantComplex

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "PV" => AbelianCover g

variable {m n p k : ℕ}

private abbrev ttGood (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (F : ttForm g m n k) : Prop :=
  (∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) ∧ ttPure F ∧ ttDeck C.J B.J F

private theorem ttEval_zero (y : PV) (v : Fin k→PV) :
    ttEval (0 : ttForm g m n k) y v=0 := by ext a b; simp [ttEval]

private theorem ttEval_add (F H : ttForm g m n k) (y : PV) (v : Fin k→PV) :
    ttEval (F+H) y v=ttEval F y v+ttEval H y v := by ext a b; simp [ttEval]

private theorem ttEval_sub (F H : ttForm g m n k) (y : PV) (v : Fin k→PV) :
    ttEval (F-H) y v=ttEval F y v-ttEval H y v := by ext a b; simp [ttEval]

private theorem ttEval_smul (c : ℂ) (F : ttForm g m n k) (y : PV) (v : Fin k→PV) :
    ttEval (c • F) y v=c • ttEval F y v := by ext a b; simp [ttEval]

private abbrev ttSections (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) : Submodule ℂ (ttForm g m n k) where
  carrier := {F | ttGood C B F}
  zero_mem' := by
    refine ⟨fun a b=>contDiff_const,?_,?_⟩
    · intro y a b
      change K (0 : Alt k PV)=weight k 0 • 0
      calc
        K (0 : Alt k PV) = (0 : Alt k PV) := map_zero _
        _ = _ := by ext v; simp [ContinuousAlternatingMap.smul_apply]
    · intro y l v; rw [ttEval_zero,ttEval_zero,Matrix.zero_mul,Matrix.mul_zero]
  add_mem' {F H} hF hH := by
    refine ⟨fun a b=>(hF.1 a b).add (hH.1 a b),?_,?_⟩
    · intro y a b
      change K (F y a b+H y a b)=weight k 0 • (F y a b+H y a b)
      rw [map_add,hF.2.1,hH.2.1,smul_add]
    · intro y l v
      rw [ttEval_add,ttEval_add,Matrix.add_mul,Matrix.mul_add,hF.2.2,hH.2.2]
  smul_mem' c {F} hF := by
    refine ⟨fun a b=>(hF.1 a b).const_smul c,?_,?_⟩
    · intro y a b
      change K (c • F y a b)=weight k 0 • (c • F y a b)
      rw [map_smul,hF.2.1,smul_comm]
    · intro y l v
      rw [ttEval_smul,ttEval_smul,Matrix.smul_mul,Matrix.mul_smul,hF.2.2]

private theorem ttSec_sub_self {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} (F : ttSections C D k) : F-F=0 :=
  sub_self F

private theorem ttSec_sub_zero {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} (F : ttSections C D k) : F-0=F :=
  sub_zero F

private theorem ttSec_smul_sub {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} (a : ℂ) (F H : ttSections C D k) :
    a • (F-H)=a • F-a • H := smul_sub a F H

private theorem ttSec_map_sub {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} {r s l : ℕ}
    {C' : HolomorphicCocycle L₀ (Fin r)} {D' : HolomorphicCocycle L₀ (Fin s)}
    (f : ttSections C D k →ₗ[ℂ] ttSections C' D' l) (F H : ttSections C D k) :
    f (F-H)=f F-f H := map_sub f F H

private theorem ttSec_map_smul {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} {r s l : ℕ}
    {C' : HolomorphicCocycle L₀ (Fin r)} {D' : HolomorphicCocycle L₀ (Fin s)}
    (f : ttSections C D k →ₗ[ℂ] ttSections C' D' l) (a : ℂ) (F : ttSections C D k) :
    f (a • F)=a • f F := map_smul f a F

private theorem ttSec_map_neg {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} {r s l : ℕ}
    {C' : HolomorphicCocycle L₀ (Fin r)} {D' : HolomorphicCocycle L₀ (Fin s)}
    (f : ttSections C D k →ₗ[ℂ] ttSections C' D' l) (F : ttSections C D k) :
    f (-F)=-(f F) := map_neg f F

private theorem ttSec_neg_smul {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} (a : ℂ) (F : ttSections C D k) :
    (-a) • F=-(a • F) := neg_smul a F

private theorem ttSec_smul_neg {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} (a : ℂ) (F : ttSections C D k) :
    a • (-F)=-(a • F) := smul_neg a F

private theorem ttSec_add_neg_cancel {C : HolomorphicCocycle L₀ (Fin m)}
    {D : HolomorphicCocycle L₀ (Fin n)} (F : ttSections C D k) :
    F+(-F)=0 := add_neg_cancel F

private theorem ttD_smooth {F : ttForm g m n k}
    (hs : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (hp : ttPure F)
    (a : Fin m) (b : Fin n) :
    ContDiff ℝ ∞ (fun y=>ttD F y a b) := by
  have he : (fun y=>ttD F y a b) =
      fun y=> boundedWeight (E:=PV) (k:=k+1) 0 (extDeriv (fun z=>F z a b) y) := by
    funext y
    exact chartDbar_eq_projection ((hs a b).differentiable (by simp) y) (Nat.zero_le _)
      (fun z=>hp z a b)
  rw [he]
  exact ((boundedWeight (E:=PV) (k:=k+1) 0).restrictScalars ℝ).contDiff.comp
    (TruthMines.Core.AlgebraicGeometry.Hodge.DeRham.extDeriv_contDiff (hs a b))

private theorem ttD_pure {F : ttForm g m n k}
    (hs : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (hp : ttPure F) :
    ttPure (ttD F) :=
  fun y a b=>chartDbar_pure ((hs a b).differentiable (by simp) y) (fun z=>hp z a b)

private theorem ttD_translate (F : ttForm g m n k) (l : PV) (y : PV) :
    ttD (fun z=>F (z+l)) y=ttD F (y+l) := by
  apply Matrix.ext
  intro a b
  change chartDbar (fun z : PV=>F (z+l) a b) y=chartDbar (fun z : PV=>F z a b) (y+l)
  unfold chartDbar
  let f : PV→Alt k PV := fun z=>F z a b
  change ContinuousAlternatingMap.alternatizeUncurryFin (DerivativeTypes.minusPart
    (fderiv ℝ (fun z=>f (z+l)) y))=ContinuousAlternatingMap.alternatizeUncurryFin
    (DerivativeTypes.minusPart (fderiv ℝ f (y+l)))
  rw [fderiv_comp_add_right]

private theorem ttD_deck (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) {F : ttForm g m n k}
    (hs : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (hF : ttDeck C.J B.J F) :
    ttDeck C.J B.J (ttD F) := by
  intro y l v
  let T : ttForm g m n k := fun z=>F (z+l.val)
  have he : ttRight T (B.J l)=ttLeft (C.J l) F := by
    apply ttForm_ext
    intro z u
    rw [ttEval_left,ttEval_right]
    exact hF z l u
  have hd := congrArg (fun H : ttForm g m n k=>ttD H y) he
  have hTdiff (a : Fin m) (b : Fin n) : DifferentiableAt ℝ (fun z=>T z a b) y :=
    ((hs a b).differentiable (by simp) (y+l.val)).comp y (differentiableAt_id.add_const l.val)
  rw [ttD_right_holo (B.J l) T y
      (fun a b=>(B.holomorphic l a b).differentiable (by simp) y) hTdiff,
    ttD_left_holo (C.J l) F y (fun a b=>(C.holomorphic l a b).differentiable (by simp) y)
      (fun a b=>(hs a b).differentiable (by simp) y)] at hd
  have hT := ttD_translate F l.val y
  have h := congrArg (fun M : Matrix (Fin m) (Fin n) (Alt (k+1) PV)=>
    (fun a b => M a b v : Matrix (Fin m) (Fin n) ℂ)) hd
  change ttEval (ttRight (ttD T) (B.J l)) y v=ttEval (ttLeft (C.J l) (ttD F)) y v at h
  rw [ttEval_right,ttEval_left] at h
  have heval := congrArg (fun M : Matrix (Fin m) (Fin n) (Alt (k+1) PV)=>
    (fun a b=>M a b v : Matrix (Fin m) (Fin n) ℂ)) hT
  change ttEval (ttD T) y v=ttEval (ttD F) (y+l.val) v at heval
  rw [heval] at h
  exact h

private def ttDifferential (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    ttSections C B k →ₗ[ℂ] ttSections C B (k+1) where
  toFun F := ⟨ttD F.val,ttD_smooth F.property.1 F.property.2.1,
    ttD_pure F.property.1 F.property.2.1,ttD_deck C B F.property.1 F.property.2.2⟩
  map_add' F H := by
    apply Subtype.ext
    funext y a b
    change chartDbar (fun z=>F.val z a b+H.val z a b) y=_
    rw [show (fun z=>F.val z a b+H.val z a b)=(fun z=>F.val z a b)+(fun z=>H.val z a b) from rfl,
      chartDbar_add _ _ ((F.property.1 a b).differentiable (by simp) y)
        ((H.property.1 a b).differentiable (by simp) y)]
    rfl
  map_smul' c F := by
    apply Subtype.ext
    funext y a b
    exact chartDbar_smul_const c ((F.property.1 a b).differentiable (by simp) y)

private theorem ttDifferential_squared (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) (F : ttSections C B k) :
    ttDifferential C B (k+1) (ttDifferential C B k F)=0 := by
  apply Subtype.ext
  funext y a b
  exact chartDbar_squared _ isOpen_univ (Set.mem_univ y) (Nat.zero_le _)
    (F.property.1 a b).contDiffOn (fun z => F.property.2.1 z a b)

private def ttSmoothMap (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n))
    (A : PV→Matrix (Fin m) (Fin n) ℂ) : Prop :=
  (∀ a b, ContDiff ℝ ∞ (fun y=>A y a b)) ∧
  (∀ y l, A (y+l.val)*B.J l y = C.J l y*A y)

private theorem ttLeft_good (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (H : HolomorphicCocycle L₀ (Fin p))
    {A : PV→Matrix (Fin m) (Fin n) ℂ}
    (hA : ttSmoothMap C B A) {F : ttForm g n p k} (hF : ttGood B H F) :
    ttGood C H (ttLeft A F) := by
  refine ⟨fun a b=>ContDiff.sum (fun j _=>(hA.1 a j).smul (hF.1 j b)),
    ttLeft_pure A F hF.2.1,?_⟩
  intro y l v
  rw [ttEval_left,ttEval_left,Matrix.mul_assoc,hF.2.2,
    ←Matrix.mul_assoc,hA.2,Matrix.mul_assoc]

private theorem ttRight_good (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (H : HolomorphicCocycle L₀ (Fin p))
    {A : PV→Matrix (Fin n) (Fin p) ℂ}
    (hA : ttSmoothMap B H A) {F : ttForm g m n k} (hF : ttGood C B F) :
    ttGood C H (ttRight F A) := by
  refine ⟨fun a b=>ContDiff.sum (fun j _=>(hA.1 j b).smul (hF.1 a j)),
    ttRight_pure A F hF.2.1,?_⟩
  intro y l v
  rw [ttEval_right,ttEval_right,Matrix.mul_assoc,hA.2,
    ←Matrix.mul_assoc,hF.2.2,Matrix.mul_assoc]

private def ttLeftLM (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (H : HolomorphicCocycle L₀ (Fin p))
    {A : PV→Matrix (Fin m) (Fin n) ℂ} (hA : ttSmoothMap C B A) (k : ℕ) :
    ttSections B H k →ₗ[ℂ] ttSections C H k where
  toFun F := ⟨ttLeft A F.val,ttLeft_good C B H hA F.property⟩
  map_add' F G := by
    apply Subtype.ext
    apply ttForm_ext
    intro y v
    change ttEval (ttLeft A (F.val+G.val)) y v=
      ttEval (ttLeft A F.val+ttLeft A G.val) y v
    rw [ttEval_left,ttEval_add,ttEval_add,ttEval_left,ttEval_left,Matrix.mul_add]
  map_smul' c F := by
    apply Subtype.ext
    apply ttForm_ext
    intro y v
    change ttEval (ttLeft A (c • F.val)) y v=
      ttEval (c • ttLeft A F.val) y v
    rw [ttEval_left,ttEval_smul,ttEval_smul,ttEval_left,Matrix.mul_smul]

private def ttRightLM (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (H : HolomorphicCocycle L₀ (Fin p))
    {A : PV→Matrix (Fin n) (Fin p) ℂ} (hA : ttSmoothMap B H A) (k : ℕ) :
    ttSections C B k →ₗ[ℂ] ttSections C H k where
  toFun F := ⟨ttRight F.val A,ttRight_good C B H hA F.property⟩
  map_add' F G := by
    apply Subtype.ext
    apply ttForm_ext
    intro y v
    change ttEval (ttRight (F.val+G.val) A) y v=
      ttEval (ttRight F.val A+ttRight G.val A) y v
    rw [ttEval_right,ttEval_add,ttEval_add,ttEval_right,ttEval_right,Matrix.add_mul]
  map_smul' c F := by
    apply Subtype.ext
    apply ttForm_ext
    intro y v
    change ttEval (ttRight (c • F.val) A) y v=
      ttEval (c • ttRight F.val A) y v
    rw [ttEval_right,ttEval_smul,ttEval_smul,ttEval_right,Matrix.smul_mul]

private theorem ttG_holo (a : Fin 6) (b : Fin 10) :
    ContDiff ℂ ∞ (fun y=>ttG hg y a b) :=
  (contDiff_ppavG0_entry a b).comp (ppavZCoord.contDiff.comp (ppavCoverProj g hg).contDiff)

private theorem ttG_map : ttSmoothMap (ppavCocycle6 hg) (ppavCocycle10 hg) (ttG hg) :=
  ⟨fun a b=>(ttG_holo hg a b).restrict_scalars ℝ,fun y l=>by
    change ppavG0 (ppavZCoord (ppavCoverProj g hg (y+l.val))) *
      ppavJTilde10 (ppavProjL0 hg l) (ppavCoverProj g hg y)=_
    rw [map_add]
    exact ppavG0_intertwine (ppavProjL0 hg l) (ppavCoverProj g hg y)⟩

private theorem ttR_map : ttSmoothMap (ppavCocycle10 hg) (ppavCocycle6 hg) (ttR hg) :=
  ⟨fun a b=>(contDiff_ppavRightInv_entry a b).comp
    ((ppavCoverProj g hg).contDiff.restrict_scalars ℝ),fun y l=>by
    change ppavRightInv (ppavCoverProj g hg (y+l.val))*
      ppavJTilde6 (ppavProjL0 hg l) (ppavCoverProj g hg y)=_
    rw [map_add]
    exact ppavRightInv_intertwine (ppavProjL0 hg l) (ppavCoverProj g hg y)⟩

private theorem ttP_map : ttSmoothMap (ppavCocycle10 hg) (ppavCocycle10 hg) (ttP hg) :=
  ⟨fun a b=>(contDiff_ppavKerProj_entry a b).comp
    ((ppavCoverProj g hg).contDiff.restrict_scalars ℝ),fun y l=>by
    change ppavKerProj (ppavCoverProj g hg (y+l.val))*
      ppavJTilde10 (ppavProjL0 hg l) (ppavCoverProj g hg y)=_
    rw [map_add]
    exact ppavKerProj_intertwine (ppavProjL0 hg l) (ppavCoverProj g hg y)⟩

private theorem ttLR_comm (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (H : HolomorphicCocycle L₀ (Fin p))
    {r : ℕ} (W : HolomorphicCocycle L₀ (Fin r))
    {A : PV→Matrix (Fin m) (Fin n) ℂ}
    {J : PV→Matrix (Fin p) (Fin r) ℂ}
    (hA : ttSmoothMap C B A) (hJ : ttSmoothMap H W J)
    (k : ℕ) (F : ttSections B H k) :
    ttLeftLM C B W hA k (ttRightLM B H W hJ k F)=
      ttRightLM C H W hJ k (ttLeftLM C B H hA k F) :=
  Subtype.ext (ttLeft_right A J F.val)

local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg

private abbrev ttGA (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ) :=
  ttLeftLM B A H (ttG_map hg) k
private abbrev ttAG (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ) :=
  ttRightLM H B A (ttG_map hg) k
private abbrev ttRA (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ) :=
  ttLeftLM A B H (ttR_map hg) k
private abbrev ttAR (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ) :=
  ttRightLM H A B (ttR_map hg) k
private abbrev ttPA (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ) :=
  ttLeftLM A A H (ttP_map hg) k
private abbrev ttAP (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ) :=
  ttRightLM H A A (ttP_map hg) k

local notation "δ" => ttDifferential

private theorem ttD_GA (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections A H k) :
    δ B H k (ttGA hg H k F)=ttGA hg H (k+1) (δ A H k F) := by
  apply Subtype.ext
  funext y
  exact ttD_left_holo (ttG hg) F.val y
    (fun a b=>(ttG_holo hg a b).differentiable (by simp) y)
    (fun a b=>(F.property.1 a b).differentiable (by simp) y)

private theorem ttD_AG (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections H B k) :
    δ H A k (ttAG hg H k F)=ttAG hg H (k+1) (δ H B k F) := by
  apply Subtype.ext
  funext y
  exact ttD_right_holo (ttG hg) F.val y
    (fun a b=>(ttG_holo hg a b).differentiable (by simp) y)
    (fun a b=>(F.property.1 a b).differentiable (by simp) y)

private theorem ttGA_RA (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections B H k) : ttGA hg H k (ttRA hg H k F)=F := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttLeft (ttG hg) (ttLeft (ttR hg) F.val)) y v=ttEval F.val y v
  rw [ttEval_left,ttEval_left,←Matrix.mul_assoc]
  change ppavG0 (ppavZCoord (ppavCoverProj g hg y))*ppavRightInv (ppavCoverProj g hg y)*
    ttEval F.val y v=_
  rw [ppavG0_mul_rightInv,Matrix.one_mul]

private theorem ttAR_AG (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections H B k) : ttAR hg H k (ttAG hg H k F)=F := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttRight (ttRight F.val (ttG hg)) (ttR hg)) y v=ttEval F.val y v
  rw [ttEval_right,ttEval_right,Matrix.mul_assoc]
  change ttEval F.val y v*(ppavG0 (ppavZCoord (ppavCoverProj g hg y))*
      ppavRightInv (ppavCoverProj g hg y))=_
  rw [ppavG0_mul_rightInv,Matrix.mul_one]

private theorem ttAP_id_sub_RG (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections H A k) :
    ttAP hg H k F=F-ttAG hg H k (ttAR hg H k F) := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttRight F.val (ttP hg)) y v=ttEval (F.val-ttRight (ttRight F.val (ttR hg)) (ttG hg)) y v
  rw [ttEval_right,ttEval_sub,ttEval_right,ttEval_right]
  unfold ttP ppavKerProj ttR ttG
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]

private theorem ttPA_id_sub_RG (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections A H k) :
    ttPA hg H k F=F-ttRA hg H k (ttGA hg H k F) := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttLeft (ttP hg) F.val) y v=
    ttEval (F.val-ttLeft (ttR hg) (ttLeft (ttG hg) F.val)) y v
  rw [ttEval_left,ttEval_sub,ttEval_left,ttEval_left]
  unfold ttP ppavKerProj ttR ttG
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]

private theorem ttGA_AG (k : ℕ) (F : ttSections A B k) :
    ttGA hg A k (ttAG hg A k F)=ttAG hg B k (ttGA hg B k F) :=
  ttLR_comm B A B A (ttG_map hg) (ttG_map hg) k F

private theorem ttGA_AR (k : ℕ) (F : ttSections A A k) :
    ttGA hg B k (ttAR hg A k F)=ttAR hg B k (ttGA hg A k F) :=
  ttLR_comm B A A B (ttG_map hg) (ttR_map hg) k F

private theorem ttRA_AG (k : ℕ) (F : ttSections B B k) :
    ttRA hg A k (ttAG hg B k F)=ttAG hg A k (ttRA hg B k F) :=
  ttLR_comm A B B A (ttR_map hg) (ttG_map hg) k F

private theorem ttGA_AP (k : ℕ) (F : ttSections A A k) :
    ttGA hg A k (ttAP hg A k F)=ttAP hg B k (ttGA hg A k F) :=
  ttLR_comm B A A A (ttG_map hg) (ttP_map hg) k F

/-- The actual two-column endomorphism total complex (total degree n+1).
The first slot has internal degree -1, the middle two have internal
degree 0, and the last has internal degree +1.  Exterior degree is the
remaining summand; in particular no form degrees are collapsed. -/
private abbrev ttTotal (n : ℕ) :=
  ttSections A B (n+2) ×
    ttSections A A (n+1) × ttSections B B (n+1) × ttSections B A n

private def ttSign (n : ℕ) : ℂ := (-1)^n

@[simp] private theorem ttSign_succ (n : ℕ) : ttSign (n+1)=-ttSign n := by
  simp [ttSign,pow_succ]

@[simp] private theorem ttSign_sq (n : ℕ) : ttSign n*ttSign n=1 := by
  unfold ttSign
  rw [←mul_pow]
  norm_num

private theorem ttSign_ne (n : ℕ) : ttSign n ≠ 0 :=
  fun h => by simpa [h] using ttSign_sq n

/-- The sign is the true graded commutator with the two-term differential.
The holomorphic equation is G, and the other part is the entrywise
Dolbeault derivative, which was shown above to be the native derivative. -/
private def ttTotalD (n : ℕ) : ttTotal hg n →ₗ[ℂ] ttTotal hg (n+1) where
  toFun F :=
    (δ A B (n+2) F.1,
      δ A A (n+1) F.2.1 + ttSign (n+2) • ttAG hg A (n+2) F.1,
      δ B B (n+1) F.2.2.1 + ttSign (n+2) • ttGA hg B (n+2) F.1,
      δ B A n F.2.2.2 + ttSign (n+1) •
        (ttGA hg A (n+1) F.2.1-ttAG hg B (n+1) F.2.2.1))
  map_add' F H := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add,ttSec_smul_sub] <;> abel
  map_smul' c F := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,ttSec_smul_sub,RingHom.id_apply] <;>
      try rw [smul_comm c] <;> try rw [smul_comm _ c] <;>
      try simp only [smul_smul,mul_comm (ttSign (n+1)) c]

private theorem ttTotalD_squared (n : ℕ) (F : ttTotal hg n) :
    ttTotalD hg (n+1) (ttTotalD hg n F)=0 := by
  apply Prod.ext
  · exact ttDifferential_squared A B (n+2) F.1
  · apply Prod.ext
    · change δ A A (n+2)
        (δ A A (n+1) F.2.1+ttSign (n+2) • ttAG hg A (n+2) F.1) +
        ttSign (n+3) • ttAG hg A (n+3) (δ A B (n+2) F.1)=0
      rw [map_add,ttDifferential_squared,map_smul,ttD_AG,zero_add,
        show ttSign (n+3) = -ttSign (n+2) from ttSign_succ _,ttSec_neg_smul,ttSec_add_neg_cancel]
    · apply Prod.ext
      · change δ B B (n+2)
          (δ B B (n+1) F.2.2.1+ttSign (n+2) • ttGA hg B (n+2) F.1) +
          ttSign (n+3) • ttGA hg B (n+3) (δ A B (n+2) F.1)=0
        rw [map_add,ttDifferential_squared,map_smul,ttD_GA,zero_add,
          show ttSign (n+3) = -ttSign (n+2) from ttSign_succ _,ttSec_neg_smul,ttSec_add_neg_cancel]
      · change δ B A (n+1)
          (δ B A n F.2.2.2+ttSign (n+1) •
            (ttGA hg A (n+1) F.2.1-ttAG hg B (n+1) F.2.2.1)) +
          ttSign (n+2) •
            (ttGA hg A (n+2) (δ A A (n+1) F.2.1+ttSign (n+2) • ttAG hg A (n+2) F.1)-
             ttAG hg B (n+2) (δ B B (n+1) F.2.2.1+ttSign (n+2) • ttGA hg B (n+2) F.1))=0
        simp only [map_add,ttSec_map_sub,map_smul,ttDifferential_squared,ttD_GA,ttD_AG,
          zero_add,show ttSign (n+2) = -ttSign (n+1) from ttSign_succ _,
          ttSec_neg_smul,smul_add,ttSec_smul_sub]
        simp only [ttSec_map_neg,map_smul,ttGA_AG,ttSec_smul_neg,smul_smul]
        module

private theorem ttCycle_sub_boundary (n : ℕ) {F : ttTotal hg (n+1)}
    (hF : ttTotalD hg (n+1) F=0) (u : ttTotal hg n) :
    ttTotalD hg (n+1) (F-ttTotalD hg n u)=0 := by
  have h := map_sub (ttTotalD hg (n+1)) F (ttTotalD hg n u)
  rw [h,hF,ttTotalD_squared]
  exact sub_self (0 : ttTotal hg (n+2))

private theorem ttCycle_zero_outer_G (n : ℕ) (F : ttTotal hg n)
    (hF : ttTotalD hg n F=0) (hB : F.2.2.1=0) (hV : F.2.2.2=0) :
    ttGA hg A (n+1) F.2.1=0 := by
  have h := congrArg (fun t : ttTotal hg (n+1)=>t.2.2.2) hF
  change δ B A n F.2.2.2+ttSign (n+1) •
    (ttGA hg A (n+1) F.2.1-ttAG hg B (n+1) F.2.2.1)=0 at h
  rw [hB,hV,map_zero,map_zero,zero_add,ttSec_sub_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (ttSign_ne _)

/-- Every actual total cocycle of positive degree at least two is cohomologous
to a cocycle whose only nonzero slots are an ambient kernel-supported
diagonal and the uniquely determined negative-internal-degree slot.
This is the explicit two-term homological perturbation calculation.  It
uses the actual smooth right inverse, and not acyclicity of the individual
summands. -/
private theorem ttNormalize (n : ℕ) (F : ttTotal hg (n+1))
    (hF : ttTotalD hg (n+1) F=0) :
    ∃ u : ttTotal hg n,
      let C := F-ttTotalD hg n u
      C.2.2.2=0 ∧ C.2.2.1=0 ∧
      ttGA hg A (n+2) C.2.1=0 ∧ ttAP hg A (n+2) C.2.1=C.2.1 := by
  let u₁ : ttTotal hg n := (0,ttSign (n+1) • ttRA hg A (n+1) F.2.2.2,0,0)
  let F₁ := F-ttTotalD hg n u₁
  have h₁ := ttCycle_sub_boundary hg n hF u₁
  have hv₁ : F₁.2.2.2=0 := by
    change F.2.2.2-(δ B A n 0+ttSign (n+1) •
      (ttGA hg A (n+1) (ttSign (n+1) • ttRA hg A (n+1) F.2.2.2)-
        ttAG hg B (n+1) 0))=0
    rw [map_zero,map_zero,zero_add,ttSec_sub_zero,map_smul,ttGA_RA,smul_smul,ttSign_sq,one_smul,ttSec_sub_self]
  let u₂ : ttTotal hg n := (ttSign (n+2) • ttRA hg B (n+2) F₁.2.2.1,0,0,0)
  let F₂ := F₁-ttTotalD hg n u₂
  have h₂ := ttCycle_sub_boundary hg n h₁ u₂
  have hv₂ : F₂.2.2.2=0 := by
    change F₁.2.2.2-(δ B A n 0+ttSign (n+1) •
      (ttGA hg A (n+1) 0-ttAG hg B (n+1) 0))=0
    rw [hv₁,map_zero,map_zero,map_zero,zero_add,ttSec_sub_self,smul_zero,ttSec_sub_self]
  have hb₂ : F₂.2.2.1=0 := by
    change F₁.2.2.1-(δ B B (n+1) 0+ttSign (n+2) •
      ttGA hg B (n+2) (ttSign (n+2) • ttRA hg B (n+2) F₁.2.2.1))=0
    rw [map_zero,zero_add,map_smul,ttGA_RA,smul_smul,ttSign_sq,one_smul,ttSec_sub_self]
  have hg₂ := ttCycle_zero_outer_G hg (n+1) F₂ h₂ hb₂ hv₂
  let u₃ : ttTotal hg n := (ttSign (n+2) • ttAR hg A (n+2) F₂.2.1,0,0,0)
  let F₃ := F₂-ttTotalD hg n u₃
  have h₃ := ttCycle_sub_boundary hg n h₂ u₃
  have hv₃ : F₃.2.2.2=0 := by
    change F₂.2.2.2-(δ B A n 0+ttSign (n+1) •
      (ttGA hg A (n+1) 0-ttAG hg B (n+1) 0))=0
    rw [hv₂,map_zero,map_zero,map_zero,zero_add,ttSec_sub_self,smul_zero,ttSec_sub_self]
  have hb₃ : F₃.2.2.1=0 := by
    change F₂.2.2.1-(δ B B (n+1) 0+ttSign (n+2) •
      ttGA hg B (n+2) (ttSign (n+2) • ttAR hg A (n+2) F₂.2.1))=0
    rw [hb₂,map_zero,zero_add,map_smul,ttGA_AR,hg₂,map_zero,smul_zero,smul_zero,ttSec_sub_zero]
  have hc₃ : F₃.2.1=ttAP hg A (n+2) F₂.2.1 := by
    change F₂.2.1-(δ A A (n+1) 0+ttSign (n+2) •
      ttAG hg A (n+2) (ttSign (n+2) • ttAR hg A (n+2) F₂.2.1))=_
    rw [map_zero,zero_add,map_smul,smul_smul,ttSign_sq,one_smul,ttAP_id_sub_RG]
  have hGP : ttAG hg A (n+2) (ttAR hg A (n+2) F₃.2.1)=0 := by
    have hzero : ttAR hg A (n+2) (ttAP hg A (n+2) F₂.2.1)=0 := by
      rw [ttAP_id_sub_RG,ttSec_map_sub,ttAR_AG,ttSec_sub_self]
    rw [hc₃,hzero,map_zero]
  have hp₃ : ttAP hg A (n+2) F₃.2.1=F₃.2.1 := by
    rw [ttAP_id_sub_RG,hGP,ttSec_sub_zero]
  refine ⟨u₁+u₂+u₃,?_⟩
  have hsum : F-ttTotalD hg n (u₁+u₂+u₃)=F₃ := by
    dsimp [F₃,F₂,F₁]
    simp only [map_add]
    abel
  rw [hsum]
  exact ⟨hv₃,hb₃,ttCycle_zero_outer_G hg (n+1) F₃ h₃ hb₃ hv₃,hp₃⟩

private theorem ttNormalized_unique (n : ℕ) (F H : ttTotal hg n)
    (hF : ttTotalD hg n F=0) (hH : ttTotalD hg n H=0)
    (hC : F.2.1=H.2.1)
    (hB : F.2.2.1=H.2.2.1) (hV : F.2.2.2=H.2.2.2) : F=H := by
  have hf := congrArg (fun t : ttTotal hg (n+1)=>t.2.1) hF
  have hh := congrArg (fun t : ttTotal hg (n+1)=>t.2.1) hH
  change δ A A (n+1) F.2.1+ttSign (n+2) • ttAG hg A (n+2) F.1=0 at hf
  change δ A A (n+1) H.2.1+ttSign (n+2) • ttAG hg A (n+2) H.1=0 at hh
  rw [hC] at hf
  have hEq := add_left_cancel (hf.trans hh.symm)
  have heq := congrArg (fun z : ttSections A A (n+2) => ttSign (n+2) • z) hEq
  have hEq' : ttAG hg A (n+2) F.1=ttAG hg A (n+2) H.1 := by
    change ttSign (n+2) • (ttSign (n+2) • ttAG hg A (n+2) F.1)=
      ttSign (n+2) • (ttSign (n+2) • ttAG hg A (n+2) H.1) at heq
    simpa only [smul_smul,ttSign_sq,one_smul] using heq
  have hU := congrArg (ttAR hg A (n+2)) hEq'
  rw [ttAR_AG,ttAR_AG] at hU
  exact Prod.ext hU (Prod.ext hC (Prod.ext hB hV))

private theorem ttAP_AG_zero (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections H B k) :
    ttAP hg H k (ttAG hg H k F)=0 := by
  rw [ttAP_id_sub_RG,ttAR_AG,ttSec_sub_self]

private theorem ttPA_RA_zero (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections B H k) :
    ttPA hg H k (ttRA hg H k F)=0 := by
  rw [ttPA_id_sub_RG,ttGA_RA,ttSec_sub_self]

private theorem ttGA_PA_zero (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections A H k) :
    ttGA hg H k (ttPA hg H k F)=0 := by
  rw [ttPA_id_sub_RG,ttSec_map_sub,ttGA_RA,ttSec_sub_self]

private theorem ttPA_of_G_zero (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections A H k) (hF : ttGA hg H k F=0) :
    ttPA hg H k F=F := by rw [ttPA_id_sub_RG,hF,map_zero,ttSec_sub_zero]

private theorem ttAP_idem (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections H A k) : ttAP hg H k (ttAP hg H k F)=ttAP hg H k F := by
  rw [ttAP_id_sub_RG hg H k F,ttSec_map_sub,ttAP_AG_zero,ttSec_sub_zero]
  exact ttAP_id_sub_RG hg H k F

private theorem ttD_AP_restrict (H : HolomorphicCocycle L₀ (Fin p)) (k : ℕ)
    (F : ttSections H A k) :
    ttAP hg H (k+1) (δ H A k (ttAP hg H k F)) =
      ttAP hg H (k+1) (δ H A k F) := by
  rw [ttAP_id_sub_RG hg H k F,ttSec_map_sub,ttD_AG,ttSec_map_sub,ttAP_AG_zero,ttSec_sub_zero]

private theorem ttPA_AP_comm (k : ℕ) (F : ttSections A A k) :
    ttPA hg A k (ttAP hg A k F)=ttAP hg A k (ttPA hg A k F) :=
  ttLR_comm A A A A (ttP_map hg) (ttP_map hg) k F

private theorem ttRA_AP_comm (k : ℕ) (F : ttSections B A k) :
    ttRA hg A k (ttAP hg B k F)=ttAP hg A k (ttRA hg A k F) :=
  ttLR_comm A B A A (ttR_map hg) (ttP_map hg) k F

private theorem ttGA_RA_G (k : ℕ) (F : ttSections A A k) :
    ttGA hg A k (ttRA hg A k (ttGA hg A k F))=ttGA hg A k F :=
  ttGA_RA hg A k _

/-- Explicit all-degree retraction on cochains: after applying the smooth
contracting homotopy of the two-term presentation, the remaining diagonal
is a genuine kernel-valued form.  The derivative term is indispensable. -/
private def ttRetract (n : ℕ) : ttTotal hg n →ₗ[ℂ] ttSections A A (n+1) where
  toFun F := ttAP hg A (n+1) (ttPA hg A (n+1) (F.2.1+ttSign (n+1) •
    δ A A n (ttRA hg A n F.2.2.2)))
  map_add' F H := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    abel
  map_smul' c F := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
    rw [smul_comm (ttSign (n+1)) c,←smul_add,map_smul,map_smul]

private theorem ttRetract_G_zero (n : ℕ) (F : ttTotal hg n) :
    ttGA hg A (n+1) (ttRetract hg n F)=0 := by
  change ttGA hg A (n+1) (ttAP hg A (n+1) (ttPA hg A (n+1) _))=0
  rw [ttGA_AP,ttGA_PA_zero,map_zero]

private theorem ttRetract_P_right (n : ℕ) (F : ttTotal hg n) :
    ttAP hg A (n+1) (ttRetract hg n F)=ttRetract hg n F :=
  ttAP_idem hg A (n+1) _

private theorem ttLinear_retraction_identity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : ℂ) (hs : s*s=1) (X Y Z : V) :
    X+(-s) • (Y+s • Z)=X-Z-s • Y := by
  rw [smul_add,smul_smul,neg_mul,hs,neg_smul,neg_one_smul]
  abel

private theorem ttLinear_retraction_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : V→ₗ[ℂ] V) (s : ℂ) (hs : s*s=1) (X Y Z T W : V)
    (hy : L Y=0) (hw : L W=0) :
    L (X+(-s) • Y+(-s) • (Z+s • (T-W)))=L (X-T-s • Z) := by
  simp only [map_add,map_sub,map_smul,hy,hw,smul_zero,add_zero,sub_zero]
  exact ttLinear_retraction_identity s hs _ _ _

/-- The retraction is a chain map to the genuine native kernel forms.
The target differential is the ambient Dolbeault differential restricted
on the right to the actual kernel.  This equality includes every degree,
all parameters and the full differential on both columns. -/
private theorem ttRetract_chain (n : ℕ) (F : ttTotal hg n) :
    ttRetract hg (n+1) (ttTotalD hg n F) =
      ttAP hg A (n+2) (δ A A (n+1) (ttRetract hg n F)) := by
  let s := ttSign (n+1)
  have ht : ttSign (n+2)=-s := ttSign_succ _
  have hs : s*s=1 := ttSign_sq _
  let U := F.1
  let C := F.2.1
  let B₀ := F.2.2.1
  let V := F.2.2.2
  let W := δ A A n (ttRA hg A n V)
  change ttAP hg A (n+2) (ttPA hg A (n+2)
      ((δ A A (n+1) C+ttSign (n+2) • ttAG hg A (n+2) U)+
        ttSign (n+2) • δ A A (n+1) (ttRA hg A (n+1)
          (δ B A n V+s • (ttGA hg A (n+1) C-ttAG hg B (n+1) B₀))))) =
    ttAP hg A (n+2) (δ A A (n+1)
      (ttAP hg A (n+1) (ttPA hg A (n+1) (C+s • W))))
  rw [ttD_AP_restrict,ht]
  have hW : δ A A (n+1) W=0 := ttDifferential_squared A A n _
  have hGW : ttGA hg A (n+1) W=δ B A n V := by
    dsimp [W]
    rw [←ttD_GA,ttGA_RA]
  have hDPC : δ A A (n+1) (ttPA hg A (n+1) (C+s • W)) =
      δ A A (n+1) C-δ A A (n+1) (ttRA hg A (n+1) (ttGA hg A (n+1) C))-
      s • δ A A (n+1) (ttRA hg A (n+1) (δ B A n V)) := by
    simp only [ttPA_id_sub_RG,ttSec_map_sub,map_add,ttSec_map_smul,hW,hGW]
    module
  rw [hDPC]
  -- Terms that factor through G on the right disappear; the remaining
  -- smooth-column projection is redundant on the image of the derivative.
  have hkill (Y : ttSections A B (n+2)) :
      ttAP hg A (n+2) (ttPA hg A (n+2) (ttAG hg A (n+2) Y))=0 := by
    rw [←ttPA_AP_comm,ttAP_AG_zero,map_zero]
  have hDkill : ttAP hg A (n+2) (δ A A (n+1)
      (ttRA hg A (n+1) (ttAG hg B (n+1) B₀)))=0 := by
    rw [ttRA_AG,ttD_AG,ttAP_AG_zero]
  have hDkill' : ttAP hg A (n+2) (ttPA hg A (n+2) (δ A A (n+1)
      (ttRA hg A (n+1) (ttAG hg B (n+1) B₀))))=0 := by
    rw [←ttPA_AP_comm,hDkill,map_zero]
  let Z := δ A A (n+1) C-δ A A (n+1)
      (ttRA hg A (n+1) (ttGA hg A (n+1) C))-
      s • δ A A (n+1) (ttRA hg A (n+1) (δ B A n V))
  have hGZ : ttGA hg A (n+2) Z=0 := by
    dsimp [Z]
    rw [ttSec_map_sub,ttSec_map_sub,map_smul,←ttD_GA,←ttD_GA,ttGA_RA,←ttD_GA,ttGA_RA,
      ttDifferential_squared,ttSec_sub_self,smul_zero,ttSec_sub_zero]
  have hp := ttPA_of_G_zero hg A (n+2) Z hGZ
  let Lp := (ttAP hg A (n+2)).comp (ttPA hg A (n+2))
  have hLkill (Y : ttSections A B (n+2)) : Lp (ttAG hg A (n+2) Y)=0 := hkill Y
  have hLkill' : Lp (δ A A (n+1) (ttRA hg A (n+1) (ttAG hg B (n+1) B₀)))=0 := hDkill'
  change Lp ((δ A A (n+1) C + (-s) • ttAG hg A (n+2) U) +
      (-s) • δ A A (n+1) (ttRA hg A (n+1)
        (δ B A n V+s • (ttGA hg A (n+1) C-ttAG hg B (n+1) B₀)))) =
    ttAP hg A (n+2) Z
  let X₀ := δ A A (n+1) C
  let Y₀ := ttAG hg A (n+2) U
  let Z₀ := δ A A (n+1) (ttRA hg A (n+1) (δ B A n V))
  let T₀ := δ A A (n+1) (ttRA hg A (n+1) (ttGA hg A (n+1) C))
  let W₀ := δ A A (n+1) (ttRA hg A (n+1) (ttAG hg B (n+1) B₀))
  have hR : δ A A (n+1) (ttRA hg A (n+1)
      (δ B A n V+s • (ttGA hg A (n+1) C-ttAG hg B (n+1) B₀))) =
        Z₀+s • (T₀-W₀) := by
    dsimp only [Z₀,T₀,W₀]
    simp only [map_add,ttSec_map_sub,map_smul]
  rw [hR]
  change Lp (X₀+(-s) • Y₀+(-s) • (Z₀+s • (T₀-W₀))) = ttAP hg A (n+2) Z
  calc
    _ = Lp Z := ttLinear_retraction_map Lp s hs X₀ Y₀ Z₀ T₀ W₀ (hLkill U) hLkill'
    _ = _ := congrArg (ttAP hg A (n+2)) hp

end EquivariantComplex
end
end TruthMines.Results.WeakSemiregularityObstruction
