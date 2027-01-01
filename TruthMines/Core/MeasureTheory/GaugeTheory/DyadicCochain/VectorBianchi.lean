/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.SymmetricBianchi
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.MismatchBianchi
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Vector-valued rational dyadic and compact Bianchi identities

The scalar stencil and the actual signed rational path coefficients
extend to any rational vector space, in particular the underlying
rational vector space of Lie algebra coordinates. These are exact
linear identities; they do not assert a nonlinear Cayley/BCH bound.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

open BalancedCell

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def interpVector (J : Finset (Fin 4)) (f : SiteZ4→V) (y : SiteZ4) : V :=
  ∑ δ,weight J (parity y) δ • f (addBits (coarseSite y) δ)

def I₀Vector (f : SiteZ4→V) : SiteZ4→V := interpVector ∅ f
def I₁Vector (a : LinkField V) : LinkField V :=
  fun p=>interpVector {p.2} (fun x=>a (x,p.2)) p.1
def I₂Vector (F : FaceZ4→V) : FaceZ4→V :=
  fun p=>interpVector {p.2.val.1,p.2.val.2} (fun x=>F (x,p.2)) p.1

def d₀Vector (f : SiteZ4→V) : LinkField V :=
  fun p=>f (shiftSiteZ4 p.1 p.2)-f p.1
def d₁Vector (a : LinkField V) : FaceZ4→V :=
  fun p=> (a (shiftSiteZ4 p.1 p.2.val.1,p.2.val.2)-a (p.1,p.2.val.2))-
    (a (shiftSiteZ4 p.1 p.2.val.2,p.2.val.1)-a (p.1,p.2.val.1))

def pairVector {E : Type*} (t : Terms E) (f : E→V) : V :=
  (t.map fun p=>(p.2:ℚ) • f p.1).sum

def pathValueVector (a : LinkField V) (x : SiteZ4) (μ : Fin 4)
    (m : ShiftVector) (o : AxisOrder) : V :=
  (∑ j : Fin 4,(stepSign (m j):ℚ) •
    (a (physicalPrefix x (pathPrefix m o j),j)-
      a (shiftTwice (physicalPrefix x (pathPrefix m o j)) μ,j)))+
    (a (physicalPrefix x m,μ)+a (shiftSiteZ4 (physicalPrefix x m) μ,μ))

def QsymVector (a : LinkField V) (p : LinkZ4) : V :=
  (1/6144:ℚ) • ∑ m : ShiftVector,∑ o : AxisOrder,
    (pathNumerator m:ℚ) • pathValueVector a p.1 p.2 m o

private theorem map_interpVector (l : V→ₗ[ℚ] ℚ) (J : Finset (Fin 4)) (f : SiteZ4→V) (y : SiteZ4) :
    l (interpVector J f y)=interp J (l ∘ f) y := by
  simp [interpVector,interp,cellInterp,map_sum,map_smul,smul_eq_mul]

private theorem map_I₀Vector (l : V→ₗ[ℚ] ℚ) (f : SiteZ4→V) :
    l ∘ I₀Vector f=I₀ (l ∘ f) := funext fun y=>map_interpVector l ∅ f y

private theorem map_I₁Vector (l : V→ₗ[ℚ] ℚ) (a : LinkField V) :
    l ∘ I₁Vector a=I₁ (l ∘ a) := funext fun p=>map_interpVector l {p.2} _ p.1

private theorem map_I₂Vector (l : V→ₗ[ℚ] ℚ) (F : FaceZ4→V) :
    l ∘ I₂Vector F=I₂ (l ∘ F) := funext fun p=>map_interpVector l {p.2.val.1,p.2.val.2} _ p.1

private theorem map_d₀Vector (l : V→ₗ[ℚ] ℚ) (f : SiteZ4→V) :
    l ∘ d₀Vector f=d₀ (l ∘ f) := by funext p; simp [d₀Vector,d₀,axisDiff]

private theorem map_d₁Vector (l : V→ₗ[ℚ] ℚ) (a : LinkField V) :
    l ∘ d₁Vector a=d₁ (l ∘ a) := by funext p; simp [d₁Vector,d₁,axisDiff]

private theorem map_pairVector {E : Type*} (l : V→ₗ[ℚ] ℚ) (t : Terms E) (f : E→V) :
    l (pairVector t f)=pair t (l ∘ f) := by
  induction t with
  | nil=>simp [pairVector]
  | cons p t ih=>
    change l ((p.2:ℚ) • f p.1+pairVector t f)=_
    rw [map_add,map_smul,ih,pair_cons]
    rfl

private theorem map_pathValueVector (l : V→ₗ[ℚ] ℚ) (a : LinkField V) (x : SiteZ4)
    (μ : Fin 4) (m : ShiftVector) (o : AxisOrder) :
    l (pathValueVector a x μ m o)=pathValue (l ∘ a) x μ m o := by
  simp [pathValueVector,pathValue,map_sum,map_smul,smul_eq_mul]

private theorem map_QsymVector (l : V→ₗ[ℚ] ℚ) (a : LinkField V) :
    l ∘ QsymVector a=Qsym (l ∘ a) := by
  funext p
  simp [QsymVector,Qsym,Function.comp_apply,map_sum,map_smul,smul_eq_mul,
    map_pathValueVector,div_eq_mul_inv,mul_comm]

/-- Equality of all rational coordinates implies equality in the actual
vector space; no dimension restriction or selected representation. -/
private theorem vector_ext_rat {x y : V} (h : ∀ l : V→ₗ[ℚ] ℚ,l x=l y) : x=y := by
  let b := Module.Basis.ofVectorSpace ℚ V
  apply b.repr.injective
  ext i
  exact h (b.coord i)

theorem d₀_I₀Vector (f : SiteZ4→V) : d₀Vector (I₀Vector f)=I₁Vector (d₀Vector f) := by
  funext p
  apply vector_ext_rat
  intro l
  have h₁ := congrFun (map_d₀Vector l (I₀Vector f)) p
  have h₂ := congrFun (map_I₁Vector l (d₀Vector f)) p
  change l (d₀Vector (I₀Vector f) p)=_ at h₁
  change l (I₁Vector (d₀Vector f) p)=_ at h₂
  rw [map_I₀Vector] at h₁
  rw [map_d₀Vector] at h₂
  rw [h₁,h₂,d₀_I₀]

theorem d₁_I₁Vector (a : LinkField V) : d₁Vector (I₁Vector a)=I₂Vector (d₁Vector a) := by
  funext p
  apply vector_ext_rat
  intro l
  have h₁ := congrFun (map_d₁Vector l (I₁Vector a)) p
  have h₂ := congrFun (map_I₂Vector l (d₁Vector a)) p
  change l (d₁Vector (I₁Vector a) p)=_ at h₁
  change l (I₂Vector (d₁Vector a) p)=_ at h₂
  rw [map_I₁Vector] at h₁
  rw [map_d₁Vector] at h₂
  rw [h₁,h₂,d₁_I₁]

theorem tightBianchiVector (a : LinkField V) :
    (1/98304:ℚ) • pairVector (faceTerms tightData) (d₁Vector a)=
      d₁Vector (QsymVector a) basePlaquette := by
  apply vector_ext_rat
  intro l
  rw [map_smul,map_pairVector,map_d₁Vector]
  have h := congrFun (map_d₁Vector l (QsymVector a)) basePlaquette
  change l (d₁Vector (QsymVector a) basePlaquette)=_ at h
  rw [map_QsymVector] at h
  rw [h,smul_eq_mul,one_div,mul_comm]
  exact tightCochain_pair (l ∘ a)

theorem symmetricBianchiVector (a : LinkField V) :
    (1/98304:ℚ) • pairVector (faceTerms symmetricData) (d₁Vector a)=
      d₁Vector (QsymVector a) basePlaquette := by
  apply vector_ext_rat
  intro l
  rw [map_smul,map_pairVector,map_d₁Vector]
  have h := congrFun (map_d₁Vector l (QsymVector a)) basePlaquette
  change l (d₁Vector (QsymVector a) basePlaquette)=_ at h
  rw [map_QsymVector] at h
  rw [h,smul_eq_mul,one_div,mul_comm]
  exact symmetricCochain_pair (l ∘ a)

theorem mismatchBianchiVector (i : Fin 4) (a : LinkField V) :
    (1/98304:ℚ) • pairVector (MTerms i) (d₁Vector a)=
      QsymVector (I₁Vector a) (0,i)-a (0,i) := by
  apply vector_ext_rat
  intro l
  rw [map_smul,map_pairVector,map_d₁Vector,map_sub]
  have h := congrFun (map_QsymVector l (I₁Vector a)) (0,i)
  change l (QsymVector (I₁Vector a) (0,i))=_ at h
  rw [map_I₁Vector] at h
  rw [h,smul_eq_mul,one_div,mul_comm]
  exact MCochain_pair i (l ∘ a)

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
