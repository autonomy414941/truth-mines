module

public import TruthMines.Results.SymplecticTorus.ThreeTests
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {f a b : V →ₗ[ℝ] V}

def leftI (A : Action G V Λ) := A.I.toLinearEquiv.toLinearMap
def leftJ (A : Action G V Λ) := A.J.toLinearEquiv.toLinearMap
def leftK (A : Action G V Λ) := A.leftI.comp A.leftJ

lemma reverse (A : Action G V Λ) (x : V) : A.J (A.I x) = -A.I (A.J x) := by
  rw [A.anti,neg_neg]

/-- Sum of the four conjugates under the quaternion units modulo sign. -/
def symmetrize (A : Action G V Λ) (f : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  f - A.leftI.comp (f.comp A.leftI) - A.leftJ.comp (f.comp A.leftJ) -
    A.leftK.comp (f.comp A.leftK)

lemma symmetrize_apply (A : Action G V Λ) (f : V →ₗ[ℝ] V) (x : V) :
    A.symmetrize f x = f x - A.I (f (A.I x)) - A.J (f (A.J x)) -
      A.I (A.J (f (A.I (A.J x)))) := rfl

lemma symmetrize_inv (hf : A.Equivariant f) : A.Intertwiner (A.symmetrize f) := by
  constructor
  · intro k x
    simp only [symmetrize_apply, A.commI, A.commJ, hf k, map_sub]
  · intro v
    simp only [symmetrize_apply, A.sqI, A.reverse, map_neg, map_sub]
    abel
  · intro v
    simp only [symmetrize_apply, A.sqJ, A.reverse, map_neg, map_sub]
    abel

lemma symmetrize_symmetric (A : Action G V Λ) (hf : f.IsSymmetric) :
    (A.symmetrize f).IsSymmetric := by
  intro u v
  rw [symmetrize_apply,symmetrize_apply]
  simp only [inner_sub_left,inner_sub_right]
  have h (z w : V) : ⟪f z,w⟫ = ⟪z,f w⟫ := hf z w
  rw [h, k_skew, i_skew, j_skew, h,h,h, k_skew, i_skew, j_skew]
  ring

def symProduct (a f : V →ₗ[ℝ] V) := a.comp f + f.comp a

lemma symProduct_symmetric (ha : Skew a) (hf : Skew f) : (symProduct a f).IsSymmetric := by
  intro u v
  simp only [symProduct, LinearMap.add_apply,LinearMap.comp_apply,inner_add_left,inner_add_right]
  rw [ha (f u),hf u,hf (a u),ha u,neg_neg,neg_neg,add_comm]

lemma symProduct_inv (ha : A.Equivariant a) (hf : A.Equivariant f) :
    A.Equivariant (symProduct a f) := by
  intro k x
  simp only [symProduct,LinearMap.add_apply,LinearMap.comp_apply,ha k,hf k,map_add]

def pairing (A : Action G V Λ) (x : V) (a : V →ₗ[ℝ] V) :
    (V →ₗ[ℝ] V) →ₗ[ℝ] ℝ where
  toFun f := ⟪A.symmetrize (symProduct a f) x,x⟫
  map_add' f p := by
    simp only [symmetrize_apply,symProduct,LinearMap.comp_apply,LinearMap.add_apply,
      map_add,inner_add_left,inner_sub_left]
    ring
  map_smul' c f := by
    simp only [symmetrize_apply,symProduct,LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_smul,map_add,inner_add_left,inner_sub_left,
      real_inner_smul_left,RingHom.id_apply,smul_eq_mul]
    ring

variable [FiniteDimensional ℝ V]

lemma pairing_zero (ha : A.Equivariant a) (hf : A.Equivariant f)
    (sa : Skew a) (sf : Skew f) (hx : x ≠ 0) (h : A.pairing x a f = 0) :
    A.symmetrize (symProduct a f) = 0 :=
  (symmetrize_inv (symProduct_inv ha hf)).detect
    (A.symmetrize_symmetric (symProduct_symmetric sa sf)) hx h

lemma paired (hf : A.Equivariant f) (sf : Skew f) (hx : x ≠ 0)
    (hi : A.pairing x A.leftI f = 0) (hj : A.pairing x A.leftJ f = 0)
    (hk : A.pairing x A.leftK f = 0) : A.Intertwiner f := by
  have eI := pairing_zero (a := A.leftI) A.commI hf A.i_skew sf hx hi
  have eJ := pairing_zero (a := A.leftJ) A.commJ hf A.j_skew sf hx hj
  have hK : A.Equivariant A.leftK := fun k v => by
    change A.I (A.J (A.ρ k v)) = A.ρ k (A.I (A.J v))
    rw [A.commJ,A.commI]
  have eK := pairing_zero hK hf A.k_skew sf hx hk
  refine ⟨hf,?_,?_⟩
  · intro y
    have h : (-4:ℝ) • (f y + A.I (f (A.I y))) =
        A.symmetrize (symProduct A.leftJ f) (A.J y) +
        A.symmetrize (symProduct A.leftK f) (A.I (A.J y)) := by
      simp only [symmetrize_apply,symProduct,LinearMap.add_apply,LinearMap.comp_apply,
        leftJ,leftK,leftI,LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv,
        map_add,A.sqI,A.sqJ,A.reverse,map_neg]
      module
    rw [eJ,eK,LinearMap.zero_apply,LinearMap.zero_apply,add_zero] at h
    have e := (smul_eq_zero.mp h).resolve_left (by norm_num)
    have d := congrArg A.I e
    rw [map_add,A.sqI,map_zero,← sub_eq_add_neg,sub_eq_zero] at d
    exact d.symm
  · intro y
    have h : (-4:ℝ) • (f y + A.J (f (A.J y))) =
        A.symmetrize (symProduct A.leftI f) (A.I y) +
        A.symmetrize (symProduct A.leftK f) (A.I (A.J y)) := by
      simp only [symmetrize_apply,symProduct,LinearMap.add_apply,LinearMap.comp_apply,
        leftJ,leftK,leftI,LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv,
        map_add,A.sqI,A.sqJ,A.reverse,map_neg]
      module
    rw [eI,eK,LinearMap.zero_apply,LinearMap.zero_apply,add_zero] at h
    have e := (smul_eq_zero.mp h).resolve_left (by norm_num)
    have d := congrArg A.J e
    rw [map_add,A.sqJ,map_zero,← sub_eq_add_neg,sub_eq_zero] at d
    exact d.symm

def matrixEntry (x y : V) : (V →ₗ[ℝ] V) →ₗ[ℝ] ℝ where
  toFun a := ⟪a x,y⟫
  map_add' a b := inner_add_left (a x) (b x) y
  map_smul' _ _ := real_inner_smul_left _ _ _

/-- Six linear functionals separate invariant alternating two-forms. -/
lemma six_tests (A : Action G V Λ) :
    ∃ l : (V →ₗ[ℝ] V) →ₗ[ℝ] (Fin 6 → ℝ),
      ∀ f : V →ₗ[ℝ] V, A.Equivariant f → Skew f → l f = 0 → f = 0 := by
  cases subsingleton_or_nontrivial V
  · exact ⟨0,fun _ _ _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨u,v,w,h⟩ := A.three_tests hx
  let l := LinearMap.pi ![A.pairing x A.leftI,A.pairing x A.leftJ,A.pairing x A.leftK,
    matrixEntry x u,matrixEntry x v,matrixEntry x w]
  refine ⟨l,?_⟩
  intro f hf sf e
  have p := paired (x := x) hf sf hx (congrFun e 0) (congrFun e 1) (congrFun e 2)
  exact h _ p sf (congrFun e 3) (congrFun e 4) (congrFun e 5)

end TruthMines.Results.SymplecticTorus.Action
