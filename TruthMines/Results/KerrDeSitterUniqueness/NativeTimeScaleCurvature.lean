/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
import Mathlib.Tactic

/-! Literal diagonal coordinate pullback under a positive constant
time rescaling. The frozen coordinate Ricci tensor transforms with
the genuine time Jacobian; no reduced field equation is substituted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

def weight (c:ℝ)(i:Fin 4):ℝ:=if i=0 then c else 1

theorem weight_ne_zero {c:ℝ}(hc:c≠0)(i:Fin 4):weight c i≠0:=by
  unfold weight
  split <;> simp_all

theorem weight_inv (c:ℝ)(i:Fin 4):weight c⁻¹ i=(weight c i)⁻¹:=by
  unfold weight
  split <;> simp_all

def linear (c:ℝ)(hc:c≠0):Vec4≃ₗ[ℝ]Vec4 where
  toFun q i:=weight c i*q i
  invFun q i:=(weight c i)⁻¹*q i
  left_inv q:=by
    ext i
    change (weight c i)⁻¹*(weight c i*q i)=q i
    rw [←mul_assoc,inv_mul_cancel₀ (weight_ne_zero hc i),one_mul]
  right_inv q:=by
    ext i
    change weight c i*((weight c i)⁻¹*q i)=q i
    rw [←mul_assoc,mul_inv_cancel₀ (weight_ne_zero hc i),one_mul]
  map_add' q r:=by ext i;change weight c i*(q i+r i)=_;simp [mul_add]
  map_smul' a q:=by ext i;change weight c i*(a*q i)=a*(weight c i*q i);ring

def map (c:ℝ)(hc:c≠0):Vec4≃L[ℝ]Vec4:=(linear c hc).toContinuousLinearEquiv

theorem map_apply {c:ℝ}(hc:c≠0)(q:Vec4)(i:Fin 4):
    map c hc q i=weight c i*q i:=rfl

theorem map_inv_apply {c:ℝ}(hc:c≠0)(q:Vec4):
    map c⁻¹ (inv_ne_zero hc) q=(map c hc).symm q:=by
  ext i
  change weight c⁻¹ i*q i=(weight c i)⁻¹*q i
  rw [weight_inv]

theorem map_basis {c:ℝ}(hc:c≠0)(i:Fin 4):
    map c hc (basisVec4 i)=weight c i • basisVec4 i:=by
  ext j
  change weight c j*basisVec4 i j=weight c i*basisVec4 i j
  by_cases h:j=i
  · subst j;rfl
  · simp [basisVec4,h]

theorem map_exterior {c:ℝ}(hc:c≠0):
    MapsTo (map c hc) exteriorRectDomain4 exteriorRectDomain4:=by
  intro q h
  change q 2∈Ioo 0 Real.pi ∧ q 3∈Ioo 0 Real.pi at h
  change (map c hc q) 2∈Ioo 0 Real.pi ∧ (map c hc q) 3∈Ioo 0 Real.pi
  simpa only [map_apply,weight,show (2:Fin 4)≠0 by decide,show (3:Fin 4)≠0 by decide,
    ite_false,one_mul] using h

theorem derivative_comp {c:ℝ}(hc:c≠0)(i:Fin 4)(f:Vec4→ℝ)(q:Vec4):
    pderiv4 i (f∘map c hc) q=weight c i*pderiv4 i f (map c hc q):=by
  unfold pderiv4
  rw [(map c hc).comp_right_fderiv,ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (map c hc q)) (map c hc (basisVec4 i))=_
  rw [map_basis,map_smul]
  rfl

theorem derivative_mul_comp {c:ℝ}(hc:c≠0)(i:Fin 4)(a:ℝ)(f:Vec4→ℝ)(q:Vec4):
    pderiv4 i (fun z=>a*f (map c hc z)) q=
      a*weight c i*pderiv4 i f (map c hc q):=by
  change (fderiv ℝ (a • (f∘map c hc)) q) (basisVec4 i)=_
  rw [fderiv_const_smul_field]
  change a*pderiv4 i (f∘map c hc) q=_
  rw [derivative_comp]
  ring

def D (c:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (weight c)

theorem D_inv {c:ℝ}(hc:c≠0): (D c)⁻¹=D c⁻¹:=by
  apply Matrix.inv_eq_left_inv
  unfold D
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    simp [weight_inv,weight_ne_zero hc i]
  · simp [h]

theorem D_transpose (c:ℝ):(D c).transpose=D c:=by
  ext i j
  unfold D
  rw [transpose_apply]
  by_cases h:i=j
  · subst j;rfl
  · simp [h,Ne.symm h]

theorem D_mul_entry (c:ℝ)(A:Matrix (Fin 4) (Fin 4) ℝ)(i j:Fin 4):
    (D c*A*D c) i j=weight c i*weight c j*A i j:=by
  unfold D
  rw [mul_diagonal,diagonal_mul]
  ring

theorem jac_comp_map {c:ℝ}(hc:c≠0)(f:Vec4→Vec4)(q:Vec4):
    jacobianMat4 (f∘map c hc) q=jacobianMat4 f (map c hc q)*D c:=by
  ext i j
  change pderiv4 j ((fun z=>f z i)∘map c hc) q=_
  rw [derivative_comp]
  unfold D
  rw [mul_diagonal]
  change _=pderiv4 j (fun z=>f z i) (map c hc q)*weight c j
  ring

theorem jac_map {c:ℝ}(hc:c≠0)(q:Vec4):
    jacobianMat4 (map c hc) q=D c:=by
  ext i j
  change pderiv4 j (fun z=>map c hc z i) q=_
  have H:HasFDerivAt (fun z:Vec4=>map c hc z i)
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).comp
        (map c hc:Vec4→L[ℝ]Vec4)) q:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).hasFDerivAt.comp q
      (map c hc:Vec4→L[ℝ]Vec4).hasFDerivAt
  unfold pderiv4
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change (map c hc (basisVec4 j)) i=D c i j
  rw [map_basis]
  change weight c j*basisVec4 j i=D c i j
  by_cases h:i=j
  · subst j;simp [basisVec4,D]
  · simp [basisVec4,D,h]

def metricPull (c:ℝ)(hc:c≠0)(g:Sym2Field4):Sym2Field4:=
  fun q=>D c*g (map c hc q)*D c

theorem metricPull_entry {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(i j:Fin 4):
    metricPull c hc g q i j=weight c i*weight c j*g (map c hc q) i j:=
  D_mul_entry _ _ _ _

theorem metricPull_inv {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(i j:Fin 4):
    (metricPull c hc g q)⁻¹ i j=
      (weight c i)⁻¹*(weight c j)⁻¹*(g (map c hc q))⁻¹ i j:=by
  unfold metricPull
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,D_inv hc,←Matrix.mul_assoc,D_mul_entry]
  simp only [weight_inv]

theorem metricPull_derivative {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(k i j:Fin 4):
    pderiv4 k (fun z=>metricPull c hc g z i j) q=
      weight c i*weight c j*weight c k*pderiv4 k (fun z=>g z i j) (map c hc q):=by
  rw [show (fun z=>metricPull c hc g z i j)=
      fun z=>(weight c i*weight c j)*g (map c hc z) i j from
      funext (fun z=>metricPull_entry hc g z i j)]
  exact derivative_mul_comp hc k (weight c i*weight c j) (fun z=>g z i j) q

theorem metricPull_christoffel {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(a i j:Fin 4):
    christoffel4 (metricPull c hc g) q a i j=
      (weight c a)⁻¹*weight c i*weight c j*christoffel4 g (map c hc q) a i j:=by
  unfold christoffel4 Coordinate.christoffel
  simp only [metricPull_inv,metricPull_derivative]
  rw [show (weight c a)⁻¹*weight c i*weight c j*((1/2:ℝ)*∑ k:Fin 4,(g (map c hc q))⁻¹ a k*
      (pderiv4 i (fun y=>g y j k) (map c hc q)+pderiv4 j (fun y=>g y i k) (map c hc q)-
        pderiv4 k (fun y=>g y i j) (map c hc q))) =
      (1/2:ℝ)*(∑ k:Fin 4,(weight c a)⁻¹*weight c i*weight c j*((g (map c hc q))⁻¹ a k*
      (pderiv4 i (fun y=>g y j k) (map c hc q)+pderiv4 j (fun y=>g y i k) (map c hc q)-
        pderiv4 k (fun y=>g y i j) (map c hc q)))) by rw [←Finset.mul_sum];ring]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  field_simp [weight_ne_zero hc a,weight_ne_zero hc k]

theorem metricPull_christoffel_derivative {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(k a i j:Fin 4):
    pderiv4 k (fun z=>christoffel4 (metricPull c hc g) z a i j) q=
      (weight c a)⁻¹*weight c i*weight c j*weight c k*
        pderiv4 k (fun z=>christoffel4 g z a i j) (map c hc q):=by
  rw [show (fun z=>christoffel4 (metricPull c hc g) z a i j)=
      fun z=>((weight c a)⁻¹*weight c i*weight c j)*christoffel4 g (map c hc z) a i j from
      funext (fun z=>metricPull_christoffel hc g z a i j)]
  exact derivative_mul_comp hc k ((weight c a)⁻¹*weight c i*weight c j)
    (fun z=>christoffel4 g z a i j) q

theorem metricPull_riemann {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(a b i j:Fin 4):
    riemann4 (metricPull c hc g) q a b i j=
      (weight c a)⁻¹*weight c b*weight c i*weight c j*riemann4 g (map c hc q) a b i j:=by
  unfold riemann4 Coordinate.riemann
  rw [metricPull_christoffel_derivative,metricPull_christoffel_derivative]
  simp only [metricPull_christoffel]
  have h:(∑ k:Fin 4,((weight c a)⁻¹*weight c i*weight c k*christoffel4 g (map c hc q) a i k*
      ((weight c k)⁻¹*weight c j*weight c b*christoffel4 g (map c hc q) k j b)-
      (weight c a)⁻¹*weight c j*weight c k*christoffel4 g (map c hc q) a j k*
      ((weight c k)⁻¹*weight c i*weight c b*christoffel4 g (map c hc q) k i b)))=
      ((weight c a)⁻¹*weight c b*weight c i*weight c j)*
       (∑ k:Fin 4,(christoffel4 g (map c hc q) a i k*christoffel4 g (map c hc q) k j b-
        christoffel4 g (map c hc q) a j k*christoffel4 g (map c hc q) k i b)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [weight_ne_zero hc a,weight_ne_zero hc k]
  rw [h]
  ring

theorem metricPull_ricci {c:ℝ}(hc:c≠0)(g:Sym2Field4)(q:Vec4)(i j:Fin 4):
    ricci4 (metricPull c hc g) q i j=weight c i*weight c j*ricci4 g (map c hc q) i j:=by
  unfold ricci4 Coordinate.ricci
  simp only [metricPull_riemann,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [weight_ne_zero hc k]

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
