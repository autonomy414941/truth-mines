/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Norm.Defs

/-!
# Actual regular elliptic cyclic matrix norms

Arthur–Clozel, Simple Algebras, Base Change, I §1 Lemma 1.3. For an
invertible matrix with irreducible characteristic polynomial, the genuine
centralizer algebra over the extension is its characteristic field tensor
product. We identify its actual matrix units, compare the cyclic product
with the determinant norm, and prove the exact norm criterion and its
split-field consequence. No arithmetic norm-solvability assumption
enters this field-level result.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open Matrix Module Algebra Polynomial

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

namespace EllipticCentralizer
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

def rationalRep (u : Matrix (Fin n) (Fin n) F) :
    AdjoinRoot u.charpoly →ₐ[F] Matrix (Fin n) (Fin n) F :=
  Ideal.Quotient.liftₐ (Ideal.span {u.charpoly}) (Polynomial.aeval u) (by
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul,Matrix.aeval_self_charpoly,zero_mul])

@[simp] theorem rationalRep_root (u : Matrix (Fin n) (Fin n) F) :
    rationalRep u (AdjoinRoot.root u.charpoly) = u := by
  change (Polynomial.aeval u) Polynomial.X = _
  exact Polynomial.aeval_X u

def evaluateAt {K D : Type*} [Field K] [Ring D] [Algebra K D]
    (r : D →ₐ[K] Matrix (Fin n) (Fin n) K) (v : Fin n → K) : D →ₗ[K] (Fin n → K) where
  toFun x := r x *ᵥ v
  map_add' x y := by rw [map_add,Matrix.add_mulVec]
  map_smul' c x := by
    rw [map_smul,Matrix.smul_mulVec]; rfl

theorem evaluateAt_rational_bijective (u : Matrix (Fin n) (Fin n) F)
    (hu : Irreducible u.charpoly) (v : Fin n → F) (hv : v ≠ 0) :
    Function.Bijective (evaluateAt (rationalRep u) v) := by
  let : Fact (Irreducible u.charpoly) := ⟨hu⟩
  let f := evaluateAt (rationalRep u) v
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    change rationalRep u x *ᵥ v = 0 at hx
    apply hv
    calc
      v = rationalRep u (x⁻¹*x) *ᵥ v := by rw [inv_mul_cancel₀ hn,map_one,Matrix.one_mulVec]
      _ = _ := by rw [map_mul,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  have : FiniteDimensional F (AdjoinRoot u.charpoly) := (AdjoinRoot.powerBasis' u.charpoly_monic).finite
  have hd : Module.finrank F (AdjoinRoot u.charpoly) = Module.finrank F (Fin n → F) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    change Module.finrank F (F[X] ⧸ Ideal.span {u.charpoly}) = n
    rw [finrank_quotient_span_eq_natDegree,Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def extensionRep (E : Type*) [Field E] [Algebra F E]
    (u : Matrix (Fin n) (Fin n) F) :
    E ⊗[F] AdjoinRoot u.charpoly →ₐ[E] Matrix (Fin n) (Fin n) E :=
  Algebra.TensorProduct.lift (Algebra.ofId E _)
    (((Algebra.ofId F E).mapMatrix).comp (rationalRep u))
    (fun x _ => Algebra.commutes x _)

@[simp] theorem extensionRep_tmul (u : Matrix (Fin n) (Fin n) F)
    (e : E) (x : AdjoinRoot u.charpoly) :
    extensionRep E u (e ⊗ₜ[F] x) = e • (rationalRep u x).map (algebraMap F E) := by
  change algebraMap E (Matrix (Fin n) (Fin n) E) e * (rationalRep u x).map (algebraMap F E) = _
  rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,one_mul]

@[simp] theorem extensionRep_root (u : Matrix (Fin n) (Fin n) F) :
    extensionRep E u (1 ⊗ₜ[F] AdjoinRoot.root u.charpoly) = u.map (algebraMap F E) := by
  rw [extensionRep_tmul,one_smul,rationalRep_root]

theorem extensionEval_bijective (u : Matrix (Fin n) (Fin n) F)
    (hu : Irreducible u.charpoly) (v : Fin n → F) (hv : v ≠ 0) :
    Function.Bijective (evaluateAt (extensionRep E u) (algebraMap F E ∘ v)) := by
  let b := (AdjoinRoot.powerBasis' u.charpoly_monic).basis
  let c := Pi.basisFun F (Fin n)
  let B := Algebra.TensorProduct.basis E b
  let C := Pi.basisFun E (Fin n)
  let e : AdjoinRoot u.charpoly ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofBijective _ (evaluateAt_rational_bijective u hu v hv)
  let f := evaluateAt (extensionRep E u) (algebraMap F E ∘ v)
  have hm (i : Fin (AdjoinRoot.powerBasis' u.charpoly_monic).dim) : f (B i) = algebraMap F E ∘ e (b i) := by
    funext j
    change (extensionRep E u (B i) *ᵥ (algebraMap F E ∘ v)) j =
      algebraMap F E ((rationalRep u (b i) *ᵥ v) j)
    change (extensionRep E u ((Algebra.TensorProduct.basis E b) i) *ᵥ _) j = _
    rw [Algebra.TensorProduct.basis_apply,extensionRep_tmul,one_smul]
    exact (RingHom.map_mulVec (algebraMap F E) (rationalRep u (b i)) v j).symm
  -- Compare via the canonical base change of the standard basis.
  let q := (Algebra.TensorProduct.basis E c).equivFun.trans C.equivFun.symm
  let q' := (e.baseChange F E _ _).trans q
  have hh : q'.toLinearMap = f := by
    apply B.ext
    intro i
    rw [hm i]
    change q ((e.baseChange F E _ _) (B i)) = _
    change q ((e.baseChange F E _ _) ((Algebra.TensorProduct.basis E b) i)) = _
    rw [Algebra.TensorProduct.basis_apply,LinearEquiv.baseChange_tmul]
    have he (z : Fin n → F) : q (1 ⊗ₜ[F] z) = algebraMap F E ∘ z := by
      apply C.equivFun.injective
      funext j
      simp [q, Basis.equivFun_apply, c, C, Algebra.TensorProduct.basis_repr_tmul]
    exact he _
  change Function.Bijective (f : _ → _)
  rw [← hh]
  exact q'.bijective


theorem commute_extensionRep (u : Matrix (Fin n) (Fin n) F)
    (a : Matrix (Fin n) (Fin n) E) (ha : Commute a (u.map (algebraMap F E)))
    (x : E ⊗[F] AdjoinRoot u.charpoly) : Commute a (extensionRep E u x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    rw [extensionRep_tmul,Algebra.smul_def]
    apply Commute.mul_right (show Commute a (algebraMap E _ c) from (Algebra.commutes c a).symm)
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      let f := (Algebra.ofId F E).mapMatrix (m:=Fin n)
      change Commute a (f (Polynomial.aeval u p))
      rw [← Polynomial.aeval_algHom_apply f]
      change Commute a (Polynomial.aeval (u.map (algebraMap F E)) p)
      apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R:=F) _ ha
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p,rfl⟩
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

theorem extensionRep_injective_range (u : Matrix (Fin n) (Fin n) F)
    (hu : Irreducible u.charpoly) :
    Function.Injective (extensionRep E u) ∧
      Set.range (extensionRep E u) = {a | Commute a (u.map (algebraMap F E))} := by
  have hn : 0 < n := by
    simpa using u.charpoly_monic.natDegree_pos_of_not_isUnit hu.not_isUnit
  let v : Fin n → F := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0,hn⟩)
  let f := evaluateAt (extensionRep E u) (algebraMap F E ∘ v)
  let w : Fin n → E := algebraMap F E ∘ v
  have hf := extensionEval_bijective (E:=E) u hu v hv
  have hi : Function.Injective (extensionRep E u) := by
    intro a b hab
    apply hf.injective
    change extensionRep E u a *ᵥ w = extensionRep E u b *ᵥ w
    rw [hab]
  refine ⟨hi,?_⟩
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    rw [← extensionRep_root (E:=E) u]
    exact (Commute.all x _).map (extensionRep E u)
  · intro ha
    change Commute a (u.map (algebraMap F E)) at ha
    obtain ⟨z,hz⟩ := hf.surjective (a *ᵥ w)
    change extensionRep E u z *ᵥ w = a *ᵥ w at hz
    refine ⟨z,?_⟩
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro t
    obtain ⟨s,hs⟩ := hf.surjective t
    change extensionRep E u s *ᵥ w = t at hs
    change extensionRep E u z *ᵥ t = a *ᵥ t
    rw [← hs]
    calc
      _ = extensionRep E u s *ᵥ (extensionRep E u z *ᵥ w) := by
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← map_mul,← map_mul,mul_comm]
      _ = _ := by rw [hz,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(commute_extensionRep u a ha s).eq]


/-- The field generated by an elliptic matrix is represented by its genuine
irreducible characteristic polynomial quotient. -/
def rationalGeneratedFieldEquiv (u : Matrix (Fin n) (Fin n) F)
    (hu : Irreducible u.charpoly) :
    AdjoinRoot u.charpoly ≃ₐ[F] Algebra.adjoin F ({u} : Set _) := by
  have hn : 0 < n := by simpa using u.charpoly_monic.natDegree_pos_of_not_isUnit hu.not_isUnit
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Fact (Irreducible u.charpoly) := ⟨hu⟩
  have hi : Function.Injective (rationalRep u) := (rationalRep u).injective
  have hr : (rationalRep u).range = Algebra.adjoin F ({u} : Set _) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      induction x using AdjoinRoot.induction_on with
      | ih q => exact ⟨q,rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨AdjoinRoot.mk _ q,rfl⟩
  exact (AlgEquiv.ofInjective _ hi).trans (Subalgebra.equivOfEq _ _ hr)

/-- Scalar extension of the polynomial field is the actual matrix
centralizer algebra, including when the scalar extension splits. -/
def extensionCentralizerEquiv (u : Matrix (Fin n) (Fin n) F)
    (hu : Irreducible u.charpoly) :
    E ⊗[F] AdjoinRoot u.charpoly ≃ₐ[E]
      Subalgebra.centralizer E ({u.map (algebraMap F E)} : Set _) := by
  obtain ⟨hi,hr⟩ := extensionRep_injective_range (E:=E) u hu
  let C := Subalgebra.centralizer E ({u.map (algebraMap F E)} : Set _)
  have he : (extensionRep E u).range = C := by
    ext a
    change a ∈ Set.range (extensionRep E u) ↔ _
    rw [hr]
    simp [C,Subalgebra.mem_centralizer_iff,Set.mem_singleton_iff,Commute,SemiconjBy,eq_comm]
  exact (AlgEquiv.ofInjective _ hi).trans (Subalgebra.equivOfEq _ _ he)

end EllipticCentralizer

namespace EllipticNorm
open scoped TensorProduct
open Matrix Module Algebra Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open EllipticCentralizer TensorNorm
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {n : ℕ}

abbrev T (u : Matrix (Fin n) (Fin n) F) := AdjoinRoot u.charpoly

/-- The actual polynomial centralizer representation in the order T tensor E. -/
def rep (u : Matrix (Fin n) (Fin n) F) :
    T u ⊗[F] E →ₐ[F] Matrix (Fin n) (Fin n) E :=
  ((extensionRep E u).restrictScalars F).comp (Algebra.TensorProduct.comm F (T u) E).toAlgHom

@[simp] theorem rep_tmul (u : Matrix (Fin n) (Fin n) F)
    (t : T u) (e : E) : rep (E:=E) u (t ⊗ₜ[F] e) =
      e • (rationalRep u t).map (algebraMap F E) := by
  exact extensionRep_tmul u e t

@[simp] theorem rep_includeLeft (u : Matrix (Fin n) (Fin n) F) (t : T u) :
    rep (E:=E) u (algebraMap (T u) (T u ⊗[F] E) t) =
      (rationalRep u t).map (algebraMap F E) := by
  change rep u (t ⊗ₜ[F] (1:E)) = _
  rw [rep_tmul,one_smul]

theorem rep_injective_range (u : Matrix (Fin n) (Fin n) F) (hu : Irreducible u.charpoly) :
    Function.Injective (rep (E:=E) u) ∧
      Set.range (rep (E:=E) u) = {a | Commute a (u.map (algebraMap F E))} := by
  let f := extensionCentralizerEquiv (E:=E) u hu
  have h : Function.Injective (extensionRep E u) ∧
      Set.range (extensionRep E u) = {a | Commute a (u.map (algebraMap F E))} := by
    refine ⟨?_,?_⟩
    · intro x y hxy
      exact f.injective (Subtype.ext hxy)
    · ext a
      constructor
      · rintro ⟨x,rfl⟩
        have hc : extensionRep E u x ∈ Subalgebra.centralizer E
            ({u.map (algebraMap F E)} : Set _) := (f x).property
        have he : u.map (algebraMap F E) * extensionRep E u x =
            extensionRep E u x * u.map (algebraMap F E) := by
          simpa only [Subalgebra.mem_centralizer_iff,Set.mem_singleton_iff,forall_eq] using hc
        exact he.symm
      · intro ha
        have hc : a ∈ Subalgebra.centralizer E ({u.map (algebraMap F E)} : Set _) := by
          simpa [Subalgebra.mem_centralizer_iff,Set.mem_singleton_iff,Commute,SemiconjBy,eq_comm] using ha
        obtain ⟨x,hx⟩ := f.surjective ⟨a,hc⟩
        exact ⟨x,congrArg Subtype.val hx⟩
  let e := Algebra.TensorProduct.comm F (T u) E
  refine ⟨h.1.comp e.injective,?_⟩
  change Set.range (extensionRep E u ∘ e) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective,Set.image_univ]
  exact h.2

def repUnits (u : Matrix (Fin n) (Fin n) F) :
    (T u ⊗[F] E)ˣ →* GeneralLinearGroup (Fin n) E :=
  Units.map (rep (E:=E) u).toMonoidHom

theorem repUnits_surj_centralizer (u : GeneralLinearGroup (Fin n) F)
    (hu : Irreducible u.val.charpoly) (a : GeneralLinearGroup (Fin n) E)
    (ha : a ∈ Subgroup.centralizer ({GeneralLinearGroup.map (algebraMap F E) u} : Set _)) :
    ∃ x : (T u.val ⊗[F] E)ˣ, repUnits u.val x = a := by
  obtain ⟨hi,hr⟩ := rep_injective_range (E:=E) u.val hu
  let C := Subgroup.centralizer ({GeneralLinearGroup.map (algebraMap F E) u} : Set _)
  have h (g : GeneralLinearGroup (Fin n) E) (hg : g ∈ C) :
      g.val ∈ Set.range (rep (E:=E) u.val) := by
    rw [hr]
    exact congrArg Units.val ((Subgroup.mem_centralizer_singleton_iff.mp hg))
  let e := AlgEquiv.ofInjective (rep (E:=E) u.val) hi
  let f : C →* (rep (E:=E) u.val).range :=
    ((Units.coeHom (Matrix (Fin n) (Fin n) E)).comp C.subtype).codRestrict _
      (fun g => h g.val g.property)
  let z := (e.symm.toMonoidHom.comp f).toHomUnits ⟨a,ha⟩
  refine ⟨z,Units.ext ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f ⟨a,ha⟩))


/-- The units of the cyclic étale algebra identify with the actual
centralizer subgroup of the rational elliptic element. -/
def ellipticCentralizerUnitsEquiv (u : GeneralLinearGroup (Fin n) F)
    (hu : Irreducible u.val.charpoly) :
    (T u.val ⊗[F] E)ˣ ≃* Subgroup.centralizer
      ({GeneralLinearGroup.map (algebraMap F E) u} : Set _) := by
  obtain ⟨hi,hr⟩ := rep_injective_range (E:=E) u.val hu
  let C := Subgroup.centralizer ({GeneralLinearGroup.map (algebraMap F E) u} : Set _)
  let f : (T u.val ⊗[F] E)ˣ →* C :=
    { toFun x := ⟨repUnits u.val x,by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        apply Units.ext
        have hmem : rep u.val x.val ∈ Set.range (rep (E:=E) u.val) := ⟨x.val,rfl⟩
        rwa [hr] at hmem⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (map_mul _ _ _) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Units.ext
    exact hi (congrArg (fun z : C => z.val.val) h)
  · intro a
    obtain ⟨x,hx⟩ := repUnits_surj_centralizer (E:=E) u hu a.val a.property
    exact ⟨x,Subtype.ext hx⟩

variable [FiniteDimensional F E] [IsGalois F E]

omit [FiniteDimensional F E] [IsGalois F E] in
theorem cyclicProduct_tensorUnits (D : Type*) [Field D] [Algebra F D]
    (σ : Gal(E/F)) (x : (D ⊗[F] E)ˣ) (m : ℕ) :
    (twistedNorm (orderUnitFrob (A:=D) σ) m x).val =
      ∏ i ∈ Finset.range m, tensorRightAut (A:=D) (σ^i) x.val := by
  induction m with
  | zero => simp [twistedNorm]
  | succ m hm =>
    rw [twistedNorm,Units.val_mul,hm,Finset.prod_range_succ,orderUnitFrob_pow_val]
    have hp : tensorRightAut (A:=D) (σ^m) = (tensorRightAut (A:=D) σ)^m :=
      map_pow (tensorRightAutHom (R:=F) (A:=D) (S:=E)) σ m
    rw [hp]

theorem cyclicProduct_tensorNorm (D : Type*) [Field D] [Algebra F D]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (x : (D ⊗[F] E)ˣ) :
    (twistedNorm (orderUnitFrob (A:=D) σ) (orderOf σ) x).val =
      algebraMap D (D ⊗[F] E) (Algebra.norm D x.val) := by
  classical
  rw [cyclicProduct_tensorUnits, norm_tensor_eq_prod_galois]
  let e : Fin (orderOf σ) ≃ Gal(E/F) := Equiv.ofBijective (fun i => σ^i.val) (by
    constructor
    · intro i j h
      exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h)
    · intro g
      have hg : g ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top _
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hg)
      exact ⟨⟨i,Finset.mem_range.mp hi⟩,he⟩)
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => tensorRightAut (A:=D) (σ^i) x.val)]
  exact Fintype.prod_equiv e _ _ (fun i => rfl)

omit [FiniteDimensional F E] [IsGalois F E] in
theorem rep_galois (u : Matrix (Fin n) (Fin n) F)
    [Fact (Irreducible u.charpoly)] (τ : Gal(E/F)) (x : T u ⊗[F] E) :
    rep u (tensorRightAut (A:=T u) τ x) = (rep u x).map τ.toRingHom := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [show tensorRightAut (A:=T u) τ (a ⊗ₜ[F] b) = a ⊗ₜ[F] τ b from rfl]
    simp only [rep_tmul]
    ext i j
    simp [Matrix.smul_apply,smul_eq_mul,τ.commutes]
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add]
    exact (τ.toRingHom.mapMatrix.map_add _ _).symm

theorem repUnits_norm (u : Matrix (Fin n) (Fin n) F)
    [Fact (Irreducible u.charpoly)] (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (x : (T u ⊗[F] E)ˣ) :
    (cyclicNorm σ n (repUnits u x)).val =
      (rationalRep u (Algebra.norm (T u) x.val)).map (algebraMap F E) := by
  have he (x : (T u ⊗[F] E)ˣ) :
      repUnits u (orderUnitFrob (A:=T u) σ x) =
        glCoefficients n σ (repUnits u x) := Units.ext (rep_galois u σ x.val)
  have h := twistedNorm_map_intertwining (repUnits u) (orderUnitFrob (A:=T u) σ)
    (glCoefficients n σ) he (orderOf σ) x
  change (twistedNorm (glCoefficients n σ) (orderOf σ) (repUnits u x)).val = _
  rw [← h]
  change rep u (twistedNorm (orderUnitFrob (A:=T u) σ) (orderOf σ) x).val = _
  rw [cyclicProduct_tensorNorm _ σ hσ,rep_includeLeft]

/-- Arthur-Clozel I.1.3(i): exact norms at an arbitrary regular elliptic
matrix are the norm elements of its genuine cyclic étale centralizer. -/
theorem elliptic_exact_norm_iff (u : GeneralLinearGroup (Fin n) F)
    [Fact (Irreducible u.val.charpoly)]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
      ∃ x : (T u.val ⊗[F] E)ˣ, Algebra.norm (T u.val) x.val = AdjoinRoot.root u.val.charpoly := by
  have hu := Fact.out (p:=Irreducible u.val.charpoly)
  obtain ⟨hi,hr⟩ := rep_injective_range (E:=E) u.val hu
  constructor
  · rintro ⟨a,ha⟩
    let e := ellipticCentralizerUnitsEquiv (E:=E) u hu
    obtain ⟨x,h⟩ := e.surjective ⟨a,mem_rationalNorm_centralizer ha⟩
    have hx : repUnits u.val x = a := congrArg Subtype.val h
    refine ⟨x,?_⟩
    apply (Algebra.TensorProduct.includeLeft_injective (S:=T u.val) (A:=T u.val) (B:=E) (algebraMap F E).injective)
    apply hi
    change rep u.val (algebraMap (T u.val) (T u.val ⊗[F] E) _) = rep u.val (algebraMap (T u.val) (T u.val ⊗[F] E) _)
    rw [rep_includeLeft,rep_includeLeft,rationalRep_root]
    rw [← repUnits_norm u.val σ hσ x,hx,ha]
    rfl
  · rintro ⟨x,hx⟩
    let a := repUnits u.val x
    have h : cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u := by
      apply Units.ext
      rw [repUnits_norm u.val σ hσ x,hx,rationalRep_root]
      rfl
    exact ⟨a,h⟩



/-- On the rational conjugacy class, the same exact criterion uses the
existing injection of twisted classes. -/
theorem elliptic_norm_iff (u : GeneralLinearGroup (Fin n) F)
    [Fact (Irreducible u.val.charpoly)] [Infinite F]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    ConjClasses.mk u ∈ Set.range (rationalNormClasses σ hσ n) ↔
      ∃ x : (T u.val ⊗[F] E)ˣ, Algebra.norm (T u.val) x.val = AdjoinRoot.root u.val.charpoly := by
  rw [rationalNormClasses_mem_range_iff_exactRepresentative,← elliptic_exact_norm_iff u σ hσ]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,ha⟩, fun ⟨a,ha⟩ => ⟨⟨a,mem_rationalNorm_centralizer ha⟩,ha⟩⟩

/-- Splitting along an isomorphism of the elliptic field with E makes the
actual determinant norm on the whole tensor algebra surjective on units. -/
theorem tensorNorm_surj_of_equiv (D : Type*) [Field D] [Algebra F D]
    (e : D ≃ₐ[F] E) (z : Dˣ) :
    ∃ x : (D ⊗[F] E)ˣ, Algebra.norm D x.val = z.val := by
  classical
  let g : D ⊗[F] E ≃ₐ[F] E ⊗[F] E :=
    Algebra.TensorProduct.congr (S:=F) e (.refl : E ≃ₐ[F] E)
  obtain ⟨y,hy⟩ := norm_tensor_self_surjective F E
    (Units.map e.toMonoidHom z)
  let x := Units.map g.symm.toMonoidHom y
  have hx : g x.val = y.val := g.apply_symm_apply _
  have h := Algebra.norm_eq_of_equiv_equiv e.toRingEquiv g.toRingEquiv
    (by ext a; rfl) x.val
  change Algebra.norm D x.val = e.symm (Algebra.norm E (g x.val)) at h
  rw [hx,hy] at h
  exact ⟨x,by simpa using h⟩


/-- Determinant of an actual matrix equals the field-algebra norm of the
canonical root of its characteristic polynomial. -/
theorem norm_root_charpoly {F₀ : Type*} [Field F₀] {m : ℕ} (u : Matrix (Fin m) (Fin m) F₀) :
    Algebra.norm F₀ (AdjoinRoot.root u.charpoly) = u.det := by
  rw [← AdjoinRoot.powerBasis_gen u.charpoly_monic.ne_zero,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic u.charpoly_monic,
    AdjoinRoot.powerBasis_dim,Matrix.charpoly_natDegree_eq_dim,
    Matrix.det_eq_sign_charpoly_coeff]

/-- The elliptic field element represented by the invertible matrix,
as an actual unit of the characteristic field. -/
def ellipticRootUnit (u : GeneralLinearGroup (Fin n) F)
    [Fact (Irreducible u.val.charpoly)] : (T u.val)ˣ :=
  Units.mk0 (AdjoinRoot.root u.val.charpoly) (by
    intro h
    let : FiniteDimensional F (T u.val) :=
      (AdjoinRoot.powerBasis' u.val.charpoly_monic).finite
    apply (GeneralLinearGroup.det u).ne_zero
    change u.val.det = 0
    rw [← norm_root_charpoly u.val,h,Algebra.norm_zero])

/-- Lemma I.1.3(ii): if the elliptic field is F-isomorphic to the cyclic
extension, the specified rational class is an actual cyclic norm. -/
theorem elliptic_norm_of_field_equiv (u : GeneralLinearGroup (Fin n) F)
    [Fact (Irreducible u.val.charpoly)]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (e : Algebra.adjoin F ({u.val} : Set _) ≃ₐ[F] E) :
    ∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u := by
  let eT := (rationalGeneratedFieldEquiv u.val (Fact.out (p:=Irreducible u.val.charpoly))).trans e
  obtain ⟨x,hx⟩ := tensorNorm_surj_of_equiv (E:=E) (T u.val) eT (ellipticRootUnit u)
  exact (elliptic_exact_norm_iff u σ hσ).mpr ⟨x,hx⟩

end EllipticNorm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
