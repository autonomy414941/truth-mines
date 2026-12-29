/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorNaturality5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationCurvatureJets5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TensorPull5 UnadaptedReslicing

lemma sum_fin_cons5 {ι : Type*} [Fintype ι] {n : ℕ} (f : (Fin (n+1)→ι)→ℝ) :
    (∑ j,f j)=∑ a : ι,∑ j : Fin n→ι,f (Fin.cons a j) := by
  rw [←Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1)=>ι)).symm _ _ fun j=>by simp

lemma lowerWeight_cons5 {ι : Type*} [Fintype ι] {n : ℕ} (J : ι→ι→ℝ)
    (i : Fin (n+1)→ι) (a : ι) (j : Fin n→ι) :
    lowerWeight J i (Fin.cons a j)=J a (i 0)*lowerWeight J (Fin.tail i) j := by
  unfold lowerWeight
  rw [Fin.prod_univ_succ]
  rfl

def nativeTensorDerivative5 {n : ℕ} (g : Sym2Field5)
    (T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (k : Fin 5) (i : Fin (n+1)→Fin 5) : ℝ :=
  coordinateCovariant basisVec5 g T x (i 0) k (Fin.tail i)

/-- Reattaching the derivative as an additional genuine covariant slot
preserves Jacobian intertwining. -/
lemma nativeTensorDerivative_pullback5 {n : ℕ}
    {U V : Set Vec5} (hu : IsOpen U) (hv : IsOpen V)
    {F : Vec5→Vec5} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {g : Sym2Field5} (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) V)
    (hs : ∀ y∈V,(g y).IsSymm)
    (hdg : ∀ z∈U,(pullbackSym2_5 F g z).det≠0) (hdG : ∀ y∈V,(g y).det≠0)
    {T T' : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    (hT' : ∀ k i,ContDiffOn ℝ ∞ (fun y=>T' y k i) V)
    (hEq : ∀ z∈U,∀ k i,vectorPush (fun a b=>jacobianMat5 F z a b) (T z) k i=
      lowerPull (fun a b=>jacobianMat5 F z a b) (T' (F z)) k i)
    {x : Vec5} (hx : x∈U) (k : Fin 5) (i : Fin (n+1)→Fin 5) :
    vectorPush (fun a b=>jacobianMat5 F x a b) (nativeTensorDerivative5 (pullbackSym2_5 F g) T x) k i=
      lowerPull (fun a b=>jacobianMat5 F x a b) (nativeTensorDerivative5 g T' (F x)) k i := by
  have he := coordinateCovariant_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis hu hv hf hm hg hs
    (fun _ _=>rfl) hdg hdG hT hT' hEq hx (i 0) k (Fin.tail i)
  change (∑ s,jacobianMat5 F x k s*coordinateCovariant basisVec5 (pullbackSym2_5 F g) T x (i 0) s (Fin.tail i))=
    ∑ j,lowerWeight (fun a b=>jacobianMat5 F x a b) (Fin.tail i) j*
      (∑ p,jacobianMat5 F x p (i 0)*coordinateCovariant basisVec5 g T' (F x) p k j) at he
  unfold vectorPush lowerPull nativeTensorDerivative5
  rw [he,sum_fin_cons5]
  simp only [lowerWeight_cons5,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun p _=>by ring

def nativeRiemannTensor5 (g : Sym2Field5) (x : Vec5) (k : Fin 5) (i : Fin 3→Fin 5) : ℝ :=
  riemann5 g x k (i 0) (i 1) (i 2)

def nativeRiemannDerivTensor5 (g : Sym2Field5) (x : Vec5) (k : Fin 5) (i : Fin 4→Fin 5) : ℝ :=
  IKFive.covDeriv13_5 g (riemann5 g) x (i 0) k (i 1) (i 2) (i 3)

def nativeRiemannDeriv2Tensor5 (g : Sym2Field5) (x : Vec5) (k : Fin 5) (i : Fin 5→Fin 5) : ℝ :=
  IKFive.covDeriv14_5 g (IKFive.covDeriv13_5 g (riemann5 g)) x (i 0) (i 1) k (i 2) (i 3) (i 4)

lemma nativeRiemannDerivTensor_eq5 (g : Sym2Field5) (x : Vec5) (k : Fin 5) (i : Fin 4→Fin 5) :
    nativeTensorDerivative5 g (nativeRiemannTensor5 g) x k i=nativeRiemannDerivTensor5 g x k i := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot nativeRiemannTensor5
    nativeRiemannDerivTensor5 IKFive.covDeriv13_5
  rw [Fin.sum_univ_three]
  simp [Fin.tail,Function.update,pderiv5,christoffel5]
  rw [show pderiv5=Coordinate.partialAlong basisVec5 from rfl]
  ring

lemma nativeRiemannDeriv2Tensor_eq5 (g : Sym2Field5) (x : Vec5) (k : Fin 5) (i : Fin 5→Fin 5) :
    nativeTensorDerivative5 g (nativeRiemannDerivTensor5 g) x k i=nativeRiemannDeriv2Tensor5 g x k i := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot nativeRiemannDerivTensor5
    nativeRiemannDeriv2Tensor5 IKFive.covDeriv14_5
  rw [Fin.sum_univ_four]
  simp [Fin.tail,Function.update,pderiv5,christoffel5]
  rw [show pderiv5=Coordinate.partialAlong basisVec5 from rfl]
  ring

lemma nativeRiemannTensor_smooth5 {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) U) (hd : ∀ y∈U,(g y).det≠0)
    (k : Fin 5) (i : Fin 3→Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeRiemannTensor5 g x k i) U := by
  have hc (a b c : Fin 5) : ContDiffOn ℝ ∞ (fun x=>christoffel5 g x a b c) U :=
    Coordinate.smooth_christoffel basisVec5 hu hg hd a b c
  unfold nativeRiemannTensor5 riemann5 Coordinate.riemann
  exact ((contDiffOn_pderiv5_of_isOpen hu (hc k (i 2) (i 0)) (i 1)).sub
    (contDiffOn_pderiv5_of_isOpen hu (hc k (i 1) (i 0)) (i 2))).add
    (ContDiffOn.sum fun l _=>((hc k (i 1) l).mul (hc l (i 2) (i 0))).sub
      ((hc k (i 2) l).mul (hc l (i 1) (i 0))))

lemma nativeRiemannDerivTensor_smooth5 {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) U) (hd : ∀ y∈U,(g y).det≠0)
    (k : Fin 5) (i : Fin 4→Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeRiemannDerivTensor5 g x k i) U := by
  have hc (a b c : Fin 5) : ContDiffOn ℝ ∞ (fun x=>christoffel5 g x a b c) U :=
    Coordinate.smooth_christoffel basisVec5 hu hg hd a b c
  have hR (a b c d : Fin 5) : ContDiffOn ℝ ∞ (fun x=>riemann5 g x a b c d) U :=
    nativeRiemannTensor_smooth5 hu hg hd a ![b,c,d]
  unfold nativeRiemannDerivTensor5 IKFive.covDeriv13_5
  exact ((((contDiffOn_pderiv5_of_isOpen hu (hR k (i 1) (i 2) (i 3)) (i 0)).add
    (ContDiffOn.sum fun l _=>(hc k (i 0) l).mul (hR l (i 1) (i 2) (i 3)))).sub
    (ContDiffOn.sum fun l _=>(hc l (i 0) (i 1)).mul (hR k l (i 2) (i 3)))).sub
    (ContDiffOn.sum fun l _=>(hc l (i 0) (i 2)).mul (hR k (i 1) l (i 3)))).sub
    (ContDiffOn.sum fun l _=>(hc l (i 0) (i 3)).mul (hR k (i 1) (i 2) l))

lemma nativeRiemannTensor_pullback5
    {U V : Set Vec5} (hu : IsOpen U) (hv : IsOpen V)
    {F : Vec5→Vec5} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {g : Sym2Field5} (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) V)
    (hs : ∀ y∈V,(g y).IsSymm)
    (hdg : ∀ z∈U,(pullbackSym2_5 F g z).det≠0) (hdG : ∀ y∈V,(g y).det≠0)
    {x : Vec5} (hx : x∈U) (k : Fin 5) (i : Fin 3→Fin 5) :
    vectorPush (fun a b=>jacobianMat5 F x a b) (nativeRiemannTensor5 (pullbackSym2_5 F g) x) k i=
      lowerPull (fun a b=>jacobianMat5 F x a b) (nativeRiemannTensor5 g (F x)) k i := by
  have hpb := Coordinate.riemann_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis hu hv hf hm hg hs
    (pullbackSym2_5_smooth hu hf hg hm) (fun _ _=>rfl) hdg hdG hx k (i 0) (i 1) (i 2)
  change (∑ s,jacobianMat5 F x k s*riemann5 (pullbackSym2_5 F g) x s (i 0) (i 1) (i 2))=
    ∑ p,∑ l,∑ q,jacobianMat5 F x p (i 1)*jacobianMat5 F x l (i 2)*jacobianMat5 F x q (i 0)*riemann5 g (F x) k q p l at hpb
  unfold vectorPush lowerPull nativeRiemannTensor5
  rw [hpb]
  simp_rw [sum_fin_cons5]
  have hzero (f : (Fin 0→Fin 5)→ℝ) : (∑ j,f j)=f (fun i=>Fin.elim0 i) := by
    exact Fintype.sum_unique _
  simp_rw [hzero]
  unfold lowerWeight
  simp only [Fin.prod_univ_three]
  let J:=jacobianMat5 F x
  change (∑ p,∑ l,∑ q,J p (i 1)*J l (i 2)*J q (i 0)*riemann5 g (F x) k q p l)=
    ∑ q,∑ p,∑ l,J q (i 0)*J p (i 1)*J l (i 2)*riemann5 g (F x) k q p l
  calc
    _ = ∑ p,∑ q,∑ l,J p (i 1)*J l (i 2)*J q (i 0)*riemann5 g (F x) k q p l :=
      Finset.sum_congr rfl fun p _=>Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _=>Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun l _=>by ring

/-- Exact native curvature and its first two covariant derivatives
transform as mixed tensors under the actual dilation diffeomorphism. -/
theorem nativeDilation_curvature_intertwines5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {h : ℝ} (hh : |h|≤1)
    (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) :
    let F:=nativeBoostDilation5 S h
    let G:=pullbackSym2_5 F g
    let J:=fun a b=>jacobianMat5 F x a b
    (∀ k i,vectorPush J (nativeRiemannTensor5 G x) k i=lowerPull J (nativeRiemannTensor5 g (F x)) k i) ∧
    (∀ k i,vectorPush J (nativeRiemannDerivTensor5 G x) k i=lowerPull J (nativeRiemannDerivTensor5 g (F x)) k i) ∧
    (∀ k i,vectorPush J (nativeRiemannDeriv2Tensor5 G x) k i=lowerPull J (nativeRiemannDeriv2Tensor5 g (F x)) k i) := by
  intro F G J
  have hu:=S.isOpen_collarDomain5
  have hf:=nativeBoostDilation5_smooth S h
  have hm:=nativeBoostDilation5_maps S hh
  have hG:=nativeBoostDilationMetric_smooth5 hg hh
  have hdG : ∀ y∈S.collarDomain5,(G y).det≠0 := fun _ hy=>nativeBoostDilationMetric_det5 hg hh hn hy
  have hdg : ∀ y∈S.collarDomain5,(g y).det≠0 := fun y hy=>(hg.lorentzian y hy).det_neg.ne
  have hs : ∀ y∈S.collarDomain5,(g y).IsSymm := fun y hy=>(hg.lorentzian y hy).isSymm
  have h₀ (y : Vec5) (hy : y∈S.collarDomain5) (k : Fin 5) (i : Fin 3→Fin 5) :=
    nativeRiemannTensor_pullback5 hu hu hf hm hg.smooth hs hdG hdg hy k i
  have h₁ (y : Vec5) (hy : y∈S.collarDomain5) (k : Fin 5) (i : Fin 4→Fin 5) :
      vectorPush (fun a b=>jacobianMat5 F y a b) (nativeRiemannDerivTensor5 G y) k i=
        lowerPull (fun a b=>jacobianMat5 F y a b) (nativeRiemannDerivTensor5 g (F y)) k i := by
    have he := nativeTensorDerivative_pullback5 hu hu hf hm hg.smooth hs hdG hdg
      (nativeRiemannTensor_smooth5 hu hG hdG) (nativeRiemannTensor_smooth5 hu hg.smooth hdg) h₀ hy k i
    have heq (M : Sym2Field5) : nativeTensorDerivative5 M (nativeRiemannTensor5 M)=nativeRiemannDerivTensor5 M := by
      funext z a j; exact nativeRiemannDerivTensor_eq5 M z a j
    rw [heq,heq] at he
    exact he
  have h₂ (k : Fin 5) (i : Fin 5→Fin 5) :
      vectorPush J (nativeRiemannDeriv2Tensor5 G x) k i=
        lowerPull J (nativeRiemannDeriv2Tensor5 g (F x)) k i := by
    have he := nativeTensorDerivative_pullback5 hu hu hf hm hg.smooth hs hdG hdg
      (nativeRiemannDerivTensor_smooth5 hu hG hdG) (nativeRiemannDerivTensor_smooth5 hu hg.smooth hdg) h₁ hx k i
    have heq (M : Sym2Field5) : nativeTensorDerivative5 M (nativeRiemannDerivTensor5 M)=nativeRiemannDeriv2Tensor5 M := by
      funext z a j; exact nativeRiemannDeriv2Tensor_eq5 M z a j
    rw [heq,heq] at he
    exact he
  exact ⟨h₀ x hx,h₁ x hx,h₂⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
