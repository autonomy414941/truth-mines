/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnectionBounds5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TensorPull5

lemma frameTensor_smooth5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Set Vec5} {B : Vec5→Matrix (Fin 5) (Fin 5) ℝ} {T : Vec5→Fin 5→(κ→Fin 5)→ℝ}
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U)
    (hdB : ∀ z∈U,(B z).det≠0)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    (k : Fin 5) (i : κ→Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>frameTensor (B z) (T z) k i) U := by
  have hw (j : κ→Fin 5) : ContDiffOn ℝ ∞ (fun z=>lowerWeight (fun a b=>B z a b) i j) U := by
    unfold lowerWeight
    exact contDiffOn_prod (fun t _=>hB (j t) (i t))
  unfold frameTensor vectorPush lowerPull
  exact ContDiffOn.sum fun a _=>(Coordinate.smooth_inv hB hdB k a).mul
    (ContDiffOn.sum fun j _=>(hw j).mul (hT a j))

lemma frameTensor_intertwines5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 5) (Fin 5) ℝ) (T : Fin 5→(κ→Fin 5)→ℝ) (hB : B.det≠0) :
    vectorPush (fun a b=>B a b) (frameTensor B T)=lowerPull (fun a b=>B a b) T := by
  unfold frameTensor
  rw [←vectorPush_matrix_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),vectorPush_one]

def movingCoordinateConnection5 (g : Sym2Field5) (B : Vec5→Matrix (Fin 5) (Fin 5) ℝ)
    (x : Vec5) (a : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (B x)⁻¹*nativeFrameCovDeriv5 g B x a

def movingCoordinateCovDerivative5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : Sym2Field5) (B : Vec5→Matrix (Fin 5) (Fin 5) ℝ)
    (t : Vec5→Fin 5→(κ→Fin 5)→ℝ) (x : Vec5) (a k : Fin 5) (i : κ→Fin 5) : ℝ :=
  covariantSlot (fun s b=>movingCoordinateConnection5 g B x a s b)
    (fun k i=>pderiv5 a (fun z=>t z k i) x) (t x) k i

/-- The exact tensor covariant derivative in a moving (not assumed
coordinate) frame, derived by differentiating the genuine frame
change. The lower-index cancellations are the same rank-independent
algebra as the earlier Jacobian naturality law. -/
theorem movingCoordinateCovDerivative_eq5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Set Vec5} (hu : IsOpen U) (g : Sym2Field5)
    {B : Vec5→Matrix (Fin 5) (Fin 5) ℝ} {T : Vec5→Fin 5→(κ→Fin 5)→ℝ}
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) (hdB : ∀ z∈U,(B z).det≠0)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    {x : Vec5} (hx : x∈U) (a : Fin 5) :
    movingCoordinateCovDerivative5 g B (fun z=>frameTensor (B z) (T z)) x a=
      frameTensor (B x) (coordinateCovariant basisVec5 g T x a) := by
  let t:=fun z=>frameTensor (B z) (T z)
  let J:=fun s b=>B x s b
  let dJ:=fun s b=>pderiv5 a (fun z=>B z s b) x
  let C:=fun s b=>movingCoordinateConnection5 g B x a s b
  let A:=fun s b=>christoffel5 g x s a b
  let dt:=fun k i=>pderiv5 a (fun z=>t z k i) x
  let dU:=fun k i=>pderiv5 a (fun z=>T z k i) x
  have ht (k : Fin 5) (i : κ→Fin 5) := frameTensor_smooth5 hB hdB hT k i
  have hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b) := by
    intro k b
    have he : B x*movingCoordinateConnection5 g B x a=nativeFrameCovDeriv5 g B x a := by
      unfold movingCoordinateConnection5
      rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdB x hx)),Matrix.one_mul]
    have h := congrFun (congrFun he k) b
    change (∑ s,J k s*C s b)=dJ k b+∑ s,A k s*J s b at h
    linarith
  have hEq (z : Vec5) (hz : z∈U) : vectorPush (fun a b=>B z a b) (t z)=lowerPull (fun a b=>B z a b) (T z) :=
    frameTensor_intertwines5 (B z) (T z) (hdB z hz)
  have hBdiff (k b : Fin 5) : DifferentiableAt ℝ (fun z=>B z k b) x :=
    ((hB k b).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have htdiff (k : Fin 5) (i : κ→Fin 5) : DifferentiableAt ℝ (fun z=>t z k i) x :=
    ((ht k i).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hTdiff (k : Fin 5) (i : κ→Fin 5) : DifferentiableAt ℝ (fun z=>T z k i) x :=
    ((hT k i).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hD (k : Fin 5) (i : κ→Fin 5) :
      (∑ s,(dJ k s*t x s i+J k s*dt s i))=
      (∑ j,lowerWeight J i j*dU k j)+
      ∑ u,∑ j,omitWeight J i j u*dJ (j u) (i u)*T x k j := by
    have hev : (fun z=>vectorPush (fun a b=>B z a b) (t z) k i)=ᶠ[𝓝 x]
        (fun z=>lowerPull (fun a b=>B z a b) (T z) k i) := by
      filter_upwards [hu.mem_nhds hx] with z hz
      exact congrFun (congrFun (hEq z hz) k) i
    have he:=Coordinate.partialAlong_congr_nhds basisVec5 hev a
    rw [partialAlong_vectorPush basisVec5 hBdiff htdiff,partialAlong_lowerPull basisVec5 hBdiff hTdiff] at he
    exact he
  have he : vectorPush J (covariantSlot C dt (t x))=lowerPull J (covariantSlot A dU (T x)) := by
    funext k i
    exact covariant_contract_eq J dJ C A (t x) (T x) dt dU hJ
      (fun k i=>congrFun (congrFun (hEq x hx) k) i) hD k i
  have h := congrArg (vectorPush (fun a b=>(B x)⁻¹ a b)) he
  change vectorPush (fun a b=>(B x)⁻¹ a b) (vectorPush (fun a b=>B x a b) (covariantSlot C dt (t x)))=
    frameTensor (B x) (covariantSlot A dU (T x)) at h
  rw [←vectorPush_matrix_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdB x hx)),vectorPush_one] at h
  exact h

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
