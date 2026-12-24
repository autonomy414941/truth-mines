/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteClasses
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Flat.Basic

/-!
# Cyclic étale tensor norms and compositum factors

The actual determinant norm on a scalar extension is the product of the
native coefficient automorphisms. The same normal-basis evaluation matrix
identifies the split algebra and the factorization over a field compositum.
The norm subgroup of that nonempty finite product is the compositum norm
subgroup. These facts give the étale-algebra part of Arthur–Clozel I §1
Lemmas 1.3–1.4.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open Matrix Module Algebra
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

namespace TensorNorm

variable (F E T : Type*) [Field F] [Field E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

section BaseRing
variable [CommRing T] [Algebra F T]
abbrev A := T ⊗[F] E

def evalMatrix : Matrix Gal(E/F) Gal(E/F) E :=
  fun τ i => τ (IsGalois.normalBasis F E i)

theorem evalMatrix_det_ne_zero [DecidableEq Gal(E/F)] :
    (evalMatrix F E).det ≠ 0 := by
  let b := IsGalois.normalBasis F E
  let S := evalMatrix F E
  have hT : (algebraMap F E).mapMatrix (Algebra.traceMatrix F b) = Sᵀ * S := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,
      trace_eq_sum_automorphisms,Matrix.mul_apply]
    simp [S,evalMatrix,b,map_mul]
  intro hz
  have hn : Matrix.det S = 0 := hz
  have hd := congrArg Matrix.det hT
  rw [Matrix.det_mul,Matrix.det_transpose,hn,mul_zero] at hd
  have he : algebraMap F E (Algebra.discr F b) = 0 := by
    rw [Algebra.discr_def,RingHom.map_det,hd]
  exact (Algebra.discr_not_zero_of_basis F b) ((map_eq_zero_iff _ (algebraMap F E).injective).mp he)

theorem norm_tensor_eq_prod_galois [DecidableEq Gal(E/F)]
    (x : A F E T) :
    algebraMap T (A F E T) (Algebra.norm T x) = ∏ τ : Gal(E/F), tensorRightAut (A:=T) τ x := by
  let b := IsGalois.normalBasis F E
  let B := Algebra.TensorProduct.basis T b
  let S := evalMatrix F E
  let inc : E →ₐ[F] A F E T := Algebra.TensorProduct.includeRight
  let SA := inc.toRingHom.mapMatrix S
  let M := Algebra.leftMulMatrix B x
  let D := Matrix.diagonal (fun τ : Gal(E/F) => tensorRightAut (A:=T) τ x)
  have hB (τ i : Gal(E/F)) : tensorRightAut (A:=T) τ (B i) = inc (τ (b i)) := by
    simp [B,inc,tensorRightAut_tmul]
  have hu : IsUnit SA.det := by
    change IsUnit (inc.toRingHom.mapMatrix S).det
    rw [← RingHom.map_det]
    exact (IsUnit.mk0 _ (evalMatrix_det_ne_zero F E)).map inc.toRingHom
  have hscalar (τ : Gal(E/F)) (c : T) :
      tensorRightAut (A:=T) τ (algebraMap T (A F E T) c) =
        algebraMap T (A F E T) c := by
    change tensorRightAut τ (c ⊗ₜ[F] (1:E)) = c ⊗ₜ[F] (1:E)
    simp only [tensorRightAut_tmul,map_one]
  have heq : SA * (algebraMap T (A F E T)).mapMatrix M = D * SA := by
    ext τ i
    rw [Matrix.mul_apply,Matrix.diagonal_mul]
    simp only [SA,M,S,evalMatrix,RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
    have he := congrArg (tensorRightAut (A:=T) τ) (B.sum_repr (x*B i))
    simp only [map_sum,map_mul,hB,Algebra.smul_def,hscalar] at he
    change (∑ j : Gal(E/F), inc (τ (b j)) * algebraMap T (A F E T) (B.repr (x*B i) j)) =
      tensorRightAut (A:=T) τ x * inc (τ (b i))
    simpa only [mul_comm] using he
  have hd := congrArg Matrix.det heq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,← RingHom.map_det (algebraMap T (A F E T)) M] at hd
  change SA.det * algebraMap T (A F E T) M.det = _ at hd
  rw [show M.det = Algebra.norm T x from (Algebra.norm_eq_matrix_det B x).symm] at hd
  apply hu.mul_right_injective
  simpa only [mul_comm] using hd

end BaseRing

variable [Field T] [Algebra F T]

section GeneralEvaluation
variable {F E T} {M : Type*} [Field M]
  [Algebra F M] [Algebra E M] [Algebra T M]
  [IsScalarTower F E M] [IsScalarTower F T M]

def tensorEvaluation (σ : Gal(E/F)) : (T ⊗[F] E) →ₐ[T] M :=
  Algebra.TensorProduct.lift (Algebra.ofId T M)
    ((IsScalarTower.toAlgHom F E M).comp σ.toAlgHom) (fun _ _ => Commute.all _ _)

omit [FiniteDimensional F E] [IsGalois F E] in
@[simp] theorem eval_tmul (σ : Gal(E/F)) (a : T) (b : E) :
    tensorEvaluation (T:=T) (M:=M) σ (a ⊗ₜ[F] b) = algebraMap T M a * algebraMap E M (σ b) := rfl

theorem eval_all_injective :
    Function.Injective (fun x : (T ⊗[F] E) => fun σ : Gal(E/F) => tensorEvaluation (M:=M) σ x) := by
  classical
  let b := IsGalois.normalBasis F E
  let B := Algebra.TensorProduct.basis T b
  let S := (algebraMap E M).mapMatrix (evalMatrix F E)
  have hs : S.det ≠ 0 := by
    change ((algebraMap E M).mapMatrix (evalMatrix F E)).det ≠ 0
    rw [← RingHom.map_det]
    exact (_root_.map_ne_zero (algebraMap E M)).mpr (evalMatrix_det_ne_zero F E)
  let u := Matrix.GeneralLinearGroup.mkOfDetNeZero S hs
  have hS : IsUnit S := ⟨u,rfl⟩
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hS
  have he (x : (T ⊗[F] E)) :
      S *ᵥ (fun i => algebraMap T M (B.repr x i)) = fun σ => tensorEvaluation (M:=M) σ x := by
    funext σ
    have h := congrArg (tensorEvaluation (M:=M) σ) (B.sum_repr x)
    simp only [map_sum,Algebra.smul_def,map_mul,AlgHom.commutes] at h
    change (∑ i : Gal(E/F), algebraMap T M (B.repr x i) *
      tensorEvaluation (M:=M) σ ((Algebra.TensorProduct.basis T b) i)) = _ at h
    simp only [Algebra.TensorProduct.basis_apply,eval_tmul,map_one,one_mul] at h
    simpa [S,evalMatrix,b,Matrix.mulVec, dotProduct,mul_comm] using h
  intro a b hab
  have h := hi ((he a).trans (hab.trans (he b).symm))
  apply B.repr.injective
  ext j
  exact (algebraMap T M).injective (congrFun h j)

end GeneralEvaluation

section ProductNorm
variable {R S U : Type*} [Field R] [CommRing S] [Field U] [Algebra R S] [Algebra R U]
  [FiniteDimensional R U]

theorem norm_pi {ι : Type*} [Fintype ι] (x : ι → U) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  simp_rw [Algebra.norm_apply]
  exact LinearMap.det_pi (fun i => Algebra.lmul R U (x i))

/-- The norm subgroup of a nonempty finite product of copies of the same
field is exactly the norm subgroup of that field. -/
theorem norm_range_of_product_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : S ≃ₐ[R] (ι → U)) :
    (Units.map (Algebra.norm R (S:=S))).range =
      (Units.map (Algebra.norm R (S:=U))).range := by
  classical
  have hn (x : S) : Algebra.norm R x = ∏ i, Algebra.norm R (e x i) := by
    rw [← Algebra.norm_eq_of_algEquiv e x,norm_pi]
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    let z := MulEquiv.piUnits (Units.map e.toMonoidHom x)
    refine ⟨∏ i, z i,Units.ext ?_⟩
    change Algebra.norm R (∏ i, z i).val = Algebra.norm R x.val
    rw [Units.coe_prod,map_prod,hn]
    rfl
  · rintro ⟨x,rfl⟩
    let i₀ : ι := Classical.arbitrary ι
    let z (i : ι) : Uˣ := if i = i₀ then x else 1
    let u : (ι → U)ˣ := MulEquiv.piUnits.symm z
    let y := Units.map e.symm.toMonoidHom u
    refine ⟨y,Units.ext ?_⟩
    change Algebra.norm R y.val = Algebra.norm R x.val
    rw [hn]
    have he : e y.val = u.val := e.apply_symm_apply _
    rw [he]
    change (∏ i, Algebra.norm R (z i).val) = _
    rw [Finset.prod_eq_single i₀]
    · simp [z]
    · intro i _ hi; simp [z,hi]
    · simp

end ProductNorm

section SplitExtension
variable [Algebra E T] [IsScalarTower F E T]

/-- Evaluation of a Galois algebra after scalar extension to a field
which contains the Galois field. -/
def splitEvaluation : (T ⊗[F] E) →ₐ[T] (Gal(E/F) → T) :=
  AlgHom.pi fun τ => tensorEvaluation (F:=F) (E:=E) (T:=T) (M:=T) τ

theorem splitEvaluation_bijective [DecidableEq Gal(E/F)] :
    Function.Bijective (splitEvaluation F E T) := by
  have hi : Function.Injective (splitEvaluation F E T) :=
    eval_all_injective (F:=F) (E:=E) (T:=T) (M:=T)
  have hd : Module.finrank T (T ⊗[F] E) = Module.finrank T (Gal(E/F) → T) := by
    rw [Module.finrank_baseChange,Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank F E]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(splitEvaluation F E T).toLinearMap) hd).mp hi⟩

/-- The actual étale algebra splits over any field containing its Galois field. -/
def splitEquiv [DecidableEq Gal(E/F)] :
    T ⊗[F] E ≃ₐ[T] (Gal(E/F) → T) :=
  AlgEquiv.ofBijective (splitEvaluation F E T) (splitEvaluation_bijective F E T)

theorem norm_tensor_split_surjective [DecidableEq Gal(E/F)] (u : Tˣ) :
    ∃ x : (T ⊗[F] E)ˣ, Algebra.norm T x.val = u.val := by
  have hu : u ∈ (Units.map (Algebra.norm T (S:=T ⊗[F] E))).range := by
    rw [norm_range_of_product_equiv (splitEquiv F E T)]
    exact ⟨u,Units.ext (by rw [Algebra.norm_self]; rfl)⟩
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,congrArg Units.val hx⟩

end SplitExtension

end TensorNorm

namespace TensorCompositum
open scoped TensorProduct
open Matrix Module Algebra
open TensorNorm

variable {F E T M : Type*} [Field F] [Field E] [Field T] [Field M]
  [Algebra F E] [Algebra F T] [Algebra F M] [Algebra E M] [Algebra T M]
  [IsScalarTower F E M] [IsScalarTower F T M]
  [FiniteDimensional F E] [IsGalois F E] [FiniteDimensional T M] [IsGalois T M]

abbrev A := T ⊗[F] E

def restrictAut : Gal(M/T) →* Gal(E/F) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom F)

omit [FiniteDimensional F E] [FiniteDimensional T M] [IsGalois T M] in
theorem restrictAut_injective
    (hgen : Algebra.adjoin T (Set.range (algebraMap E M)) = ⊤) :
    Function.Injective (restrictAut (F:=F) (E:=E) (T:=T) (M:=M)) := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ Algebra.adjoin T (Set.range (algebraMap E M)) := by rw [hgen]; simp
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    have h' := congrArg (fun e : Gal(E/F) => algebraMap E M (e y)) h
    change algebraMap E M ((σ.restrictScalars F).restrictNormal E y) =
      algebraMap E M ((τ.restrictScalars F).restrictNormal E y) at h'
    rw [AlgEquiv.restrictNormal_commutes,AlgEquiv.restrictNormal_commutes] at h'
    exact h'
  | algebraMap x => exact (σ.commutes x).trans (τ.commutes x).symm
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

omit [FiniteDimensional F E] [FiniteDimensional T M] [IsGalois T M] in
theorem eval_covariant (g : Gal(M/T)) (σ : Gal(E/F)) (x : A (F:=F) (T:=T) (E:=E)) :
    tensorEvaluation (T:=T) (M:=M) (restrictAut (F:=F) (E:=E) g * σ) x =
      g (tensorEvaluation σ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [eval_tmul,eval_tmul,map_mul,g.commutes]
    congr 1
    change algebraMap E M ((g.restrictScalars F).restrictNormal E (σ b)) = g (algebraMap E M (σ b))
    exact AlgEquiv.restrictNormal_commutes _ E _
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

def cosetEval :
    A (F:=F) (T:=T) (E:=E) →ₐ[T] ((Gal(E/F) ⧸ (restrictAut (F:=F) (E:=E) (T:=T) (M:=M)).range) → M) :=
  AlgHom.pi fun q => tensorEvaluation (M:=M) q.out

theorem cosetEval_bijective
    [IsCyclic Gal(E/F)]
    (hgen : Algebra.adjoin T (Set.range (algebraMap E M)) = ⊤) :
    Function.Bijective (cosetEval (F:=F) (E:=E) (T:=T) (M:=M)) := by
  classical
  let r := restrictAut (F:=F) (E:=E) (T:=T) (M:=M)
  let H := r.range
  let : IsMulCommutative Gal(E/F) := IsCyclic.isMulCommutative
  let e := cosetEval (F:=F) (E:=E) (T:=T) (M:=M)
  have hi : Function.Injective e := by
    intro a b hab
    apply eval_all_injective (M:=M)
    funext σ
    let q : Gal(E/F) ⧸ H := QuotientGroup.mk σ
    have hQ : QuotientGroup.mk q.out = QuotientGroup.mk σ := Quotient.out_eq' _
    have hm : q.out⁻¹ * σ ∈ H := QuotientGroup.eq.mp hQ
    obtain ⟨g,hg⟩ := hm
    have hh : r g * q.out = σ := by
      rw [hg,mul_comm' (q.out⁻¹*σ),← mul_assoc,mul_inv_cancel,one_mul]
    change tensorEvaluation (T:=T) (M:=M) σ a = tensorEvaluation σ b
    rw [← hh]
    change tensorEvaluation (restrictAut g * q.out) a = tensorEvaluation (restrictAut g * q.out) b
    rw [eval_covariant,eval_covariant]
    exact congrArg g (congrFun hab q)
  have hd : Module.finrank T (A (F:=F) (E:=E) (T:=T)) =
      Module.finrank T ((Gal(E/F) ⧸ H) → M) := by
    rw [Module.finrank_baseChange,Module.finrank_pi_fintype,Finset.sum_const,nsmul_eq_mul,
      ← IsGalois.card_aut_eq_finrank F E,← IsGalois.card_aut_eq_finrank T M]
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    have hcard : Nat.card H = Nat.card Gal(M/T) :=
      (Nat.card_congr (Equiv.ofInjective r (restrictAut_injective (F:=F) (E:=E) hgen))).symm
    rw [← hcard]
    exact H.index_mul_card.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=e.toLinearMap) hd).mp hi⟩

/-- The cyclic scalar extension is the product of copies of the genuine
compositum, indexed by the restriction-subgroup cosets. -/
def compositumEquiv [IsCyclic Gal(E/F)]
    (hgen : Algebra.adjoin T (Set.range (algebraMap E M)) = ⊤) :
    (T ⊗[F] E) ≃ₐ[T]
      ((Gal(E/F) ⧸ (restrictAut (F:=F) (E:=E) (T:=T) (M:=M)).range) → M) :=
  AlgEquiv.ofBijective _ (cosetEval_bijective (F:=F) (E:=E) hgen)

/-- The actual tensor algebra of the cyclic field and arbitrary extension
is a product of the compositum field, and hence has precisely its scalar
norm group. -/
theorem tensorNorm_range_eq_compositum [IsCyclic Gal(E/F)]
    (hgen : Algebra.adjoin T (Set.range (algebraMap E M)) = ⊤) :
    (Units.map (Algebra.norm T (S:=A (F:=F) (E:=E) (T:=T)))).range =
      (Units.map (Algebra.norm T (S:=M))).range := by
  classical
  exact norm_range_of_product_equiv (compositumEquiv (F:=F) (E:=E) hgen)

end TensorCompositum

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
