module

public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalConfluentFlux
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-! # Reversal of the two horizon labels

The affine coordinate reversal preserves the literal four-dimensional
Ricci equation. It swaps the actual horizon areas and surface gravity
fluxes and negates the oriented Komar angular momentum, without
reversing the axial Killing generator. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal

def sign (i:Fin 4):ℝ:=if i=2 then -1 else 1
theorem sign_mul_self (i:Fin 4):sign i*sign i=1:=by unfold sign;split <;> norm_num

def linear : Vec4 ≃ₗ[ℝ] Vec4 where
  toFun q i:=sign i*q i
  invFun q i:=sign i*q i
  left_inv q:=by ext i;change sign i*(sign i*q i)=q i;rw [←mul_assoc,sign_mul_self,one_mul]
  right_inv q:=by ext i;change sign i*(sign i*q i)=q i;rw [←mul_assoc,sign_mul_self,one_mul]
  map_add' v w:=by ext i;change sign i*(v i+w i)=_;simp [mul_add]
  map_smul' c v:=by ext i;change sign i*(c*v i)=c*(sign i*v i);ring

def L : Vec4 ≃L[ℝ] Vec4 :=linear.toContinuousLinearEquiv
def shift:Vec4:=![0,0,Real.pi,0]
def rev (q:Vec4):Vec4:=L q+shift

theorem rev_apply (q:Vec4):rev q=![q 0,q 1,Real.pi-q 2,q 3]:=by
  ext i
  change sign i*q i+shift i=_
  fin_cases i <;> simp [sign,shift] <;> ring

theorem rev_rev (q:Vec4):rev (rev q)=q:=by rw [rev_apply,rev_apply];ext i;fin_cases i <;> simp <;> ring

theorem rev_smooth: ContDiff ℝ ∞ rev:=L.contDiff.add contDiff_const

theorem rev_maps:MapsTo rev exteriorRectDomain4 exteriorRectDomain4:=by
  intro q h
  change q 2∈Ioo 0 Real.pi ∧ q 3∈Ioo 0 Real.pi at h
  change rev q 2∈Ioo 0 Real.pi ∧ rev q 3∈Ioo 0 Real.pi
  rw [rev_apply]
  change Real.pi-q 2∈Ioo 0 Real.pi ∧ q 3∈Ioo 0 Real.pi
  exact ⟨⟨by linarith [h.1.2],by linarith [h.1.1]⟩,h.2⟩

theorem L_basis(i:Fin 4):L (basisVec4 i)=sign i • basisVec4 i:=by
  ext j
  change sign j*basisVec4 i j=sign i*basisVec4 i j
  by_cases h:j=i
  · subst j;rfl
  · simp [basisVec4,h]

theorem derivative_comp(i:Fin 4)(f:Vec4→ℝ)(q:Vec4):
    pderiv4 i (f∘rev) q=sign i*pderiv4 i f (rev q):=by
  change (fderiv ℝ ((fun v : Vec4 => f (v+shift)) ∘ (L : Vec4 → Vec4)) q) (basisVec4 i)=_
  rw [L.comp_right_fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun v:Vec4=>f (v+shift)) (L q) (L (basisVec4 i))=_
  rw [L_basis,fderiv_comp_add_right,map_smul]
  rfl

theorem derivative_mul_comp (i:Fin 4)(c:ℝ)(f:Vec4→ℝ)(q:Vec4):
    pderiv4 i (fun z=>c*f (rev z)) q=c*sign i*pderiv4 i f (rev q):=by
  change (fderiv ℝ (c • (f∘rev)) q) (basisVec4 i)=_
  rw [fderiv_const_smul_field]
  change c*pderiv4 i (f∘rev) q=_
  rw [derivative_comp]
  ring

def D:Matrix (Fin 4) (Fin 4) ℝ:=diagonal sign

theorem D_mul_D:D*D=1:=by
  ext i j
  rw [D,diagonal_mul_diagonal]
  by_cases h:i=j
  · subst j;simp [sign_mul_self]
  · simp [h]

theorem D_inv:D⁻¹=D:=Matrix.inv_eq_left_inv D_mul_D

theorem D_mul_entry (A:Matrix (Fin 4) (Fin 4) ℝ)(i j:Fin 4):
    (D*A*D) i j=sign i*sign j*A i j:=by
  unfold D
  rw [mul_diagonal,diagonal_mul]
  ring

theorem jac_rev(q:Vec4):jacobianMat4 rev q=D:=by
  ext i j
  change pderiv4 j (fun z=>rev z i) q=_
  have h:HasFDerivAt (fun z:Vec4=>rev z i)
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).comp (L:Vec4→L[ℝ]Vec4)) q:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).hasFDerivAt.comp q
      ((L:Vec4→L[ℝ]Vec4).hasFDerivAt.add_const shift)
  unfold pderiv4
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  change (L (basisVec4 j)) i=D i j
  rw [L_basis]
  change sign j*basisVec4 j i=D i j
  by_cases e:i=j
  · subst j;simp [basisVec4,D]
  · simp [basisVec4,D,e]

def reflectedMetric(g:Sym2Field4):Sym2Field4:=fun q=>D*g (rev q)*D

theorem reflected_entry(g:Sym2Field4)(q:Vec4)(i j:Fin 4):
    reflectedMetric g q i j=sign i*sign j*g (rev q) i j:=D_mul_entry _ _ _

theorem reflected_inv(g:Sym2Field4)(q:Vec4)(i j:Fin 4):
    (reflectedMetric g q)⁻¹ i j=sign i*sign j*(g (rev q))⁻¹ i j:=by
  unfold reflectedMetric
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,D_inv,←Matrix.mul_assoc]
  exact D_mul_entry _ _ _

theorem derivative_reflected(g:Sym2Field4)(q:Vec4)(c i j:Fin 4):
    pderiv4 c (fun z=>reflectedMetric g z i j) q=
      sign i*sign j*sign c*pderiv4 c (fun z=>g z i j) (rev q):=by
  rw [show (fun z=>reflectedMetric g z i j)=fun z=>(sign i*sign j)*g (rev z) i j from
    funext (fun z=>reflected_entry g z i j)]
  exact derivative_mul_comp c (sign i*sign j) (fun z=>g z i j) q

theorem christoffel_reflected (g:Sym2Field4)(q:Vec4)(a i j:Fin 4):
    christoffel4 (reflectedMetric g) q a i j=
      sign a*sign i*sign j*christoffel4 g (rev q) a i j:=by
  unfold christoffel4 Coordinate.christoffel
  simp only [reflected_inv,derivative_reflected]
  rw [show sign a*sign i*sign j*((1/2:ℝ)*∑ k:Fin 4,(g (rev q))⁻¹ a k*
      (pderiv4 i (fun y=>g y j k) (rev q)+pderiv4 j (fun y=>g y i k) (rev q)-
        pderiv4 k (fun y=>g y i j) (rev q))) =
      (1/2:ℝ)*(∑ k:Fin 4,sign a*sign i*sign j*((g (rev q))⁻¹ a k*
      (pderiv4 i (fun y=>g y j k) (rev q)+pderiv4 j (fun y=>g y i k) (rev q)-
        pderiv4 k (fun y=>g y i j) (rev q)))) by rw [←Finset.mul_sum];ring]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (norm := ring) (sign_mul_self k) *
    (sign a*sign i*sign j*(g (rev q))⁻¹ a k*
      (pderiv4 i (fun y=>g y j k) (rev q)+pderiv4 j (fun y=>g y i k) (rev q)-
        pderiv4 k (fun y=>g y i j) (rev q)))

theorem derivative_christoffel(g:Sym2Field4)(q:Vec4)(c a i j:Fin 4):
    pderiv4 c (fun z=>christoffel4 (reflectedMetric g) z a i j) q=
      sign a*sign i*sign j*sign c*pderiv4 c (fun z=>christoffel4 g z a i j) (rev q):=by
  rw [show (fun z=>christoffel4 (reflectedMetric g) z a i j)=
      fun z=>(sign a*sign i*sign j)*christoffel4 g (rev z) a i j from
    funext (fun z=>christoffel_reflected g z a i j)]
  exact derivative_mul_comp c (sign a*sign i*sign j) (fun z=>christoffel4 g z a i j) q

theorem riemann_reflected(g:Sym2Field4)(q:Vec4)(a b i j:Fin 4):
    riemann4 (reflectedMetric g) q a b i j=
      sign a*sign b*sign i*sign j*riemann4 g (rev q) a b i j:=by
  unfold riemann4 Coordinate.riemann
  rw [derivative_christoffel,derivative_christoffel]
  simp only [christoffel_reflected]
  have h:(∑ k:Fin 4,(sign a*sign i*sign k*christoffel4 g (rev q) a i k*
      (sign k*sign j*sign b*christoffel4 g (rev q) k j b)-
      sign a*sign j*sign k*christoffel4 g (rev q) a j k*
      (sign k*sign i*sign b*christoffel4 g (rev q) k i b)))=
      (sign a*sign b*sign i*sign j)*
       (∑ k:Fin 4,(christoffel4 g (rev q) a i k*christoffel4 g (rev q) k j b-
        christoffel4 g (rev q) a j k*christoffel4 g (rev q) k i b)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination (norm := ring) (sign_mul_self k) *
      ((sign a*sign b*sign i*sign j)*
        (christoffel4 g (rev q) a i k*christoffel4 g (rev q) k j b-
          christoffel4 g (rev q) a j k*christoffel4 g (rev q) k i b))
  rw [h]
  ring

theorem ricci_reflected(g:Sym2Field4)(q:Vec4)(i j:Fin 4):
    ricci4 (reflectedMetric g) q i j=sign i*sign j*ricci4 g (rev q) i j:=by
  unfold ricci4 Coordinate.ricci
  simp only [riemann_reflected,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (norm := ring) (sign_mul_self k)*(sign i*sign j*riemann4 g (rev q) k i k j)

end TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
