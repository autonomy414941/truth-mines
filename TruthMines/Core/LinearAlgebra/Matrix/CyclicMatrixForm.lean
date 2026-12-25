/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.CyclicModules
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Rational conjugacy from cyclic polynomial modules

The actual matrix operator is classified by its polynomial module. We
realize the ordered cyclic decomposition using the native power basis
of each polynomial quotient. Its matrix entries are remainders modulo
monic polynomials, so coefficient extension commutes with this realization.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix Polynomial Module

namespace TruthMines.Core.LinearAlgebra.CyclicModules

variable {K L : Type*} [Field K] [Field L]

/-- Multiplication by the variable on the actual cyclic quotient factors,
written in their power bases and then indexed by the chosen finite set. -/
def blockMatrix {ι κ : Type*} [DecidableEq ι] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i, Fin (d i)) ≃ κ) : Matrix κ κ K := fun i j =>
  if (e.symm i).1 = (e.symm j).1 then
    ((X ^ ((e.symm j).2.val+1)) %ₘ p (e.symm i).1).coeff (e.symm i).2.val
  else 0

theorem blockMatrix_map {ι κ : Type*} [DecidableEq ι] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i, Fin (d i)) ≃ κ) (hp : ∀ i, (p i).Monic) (f : K →+* L) :
    (blockMatrix p d e).map f = blockMatrix (fun i => (p i).map f) d e := by
  ext i j
  simp only [blockMatrix,Matrix.map_apply]
  split_ifs with h
  · rw [← coeff_map, map_modByMonic f (hp _),Polynomial.map_pow,Polynomial.map_X]
  · exact map_zero f

def factorBasis (q : K[X]) (hq : q.Monic) (d : ℕ) (hd : q.natDegree = d) :
    Basis (Fin d) K (Block q) :=
  (AdjoinRoot.powerBasisAux' hq).reindex (finCongr hd)

private theorem factorBasis_apply (q : K[X]) (hq : q.Monic) (d : ℕ)
    (hd : q.natDegree = d) (j : Fin d) :
    factorBasis q hq d hd j = Ideal.Quotient.mk _ (X^j.val) := by
  subst d
  change (AdjoinRoot.powerBasisAux' hq) j = AdjoinRoot.mk q (X^j.val)
  rw [show AdjoinRoot.powerBasisAux' hq j = AdjoinRoot.root q ^ j.val from
    (AdjoinRoot.powerBasis' hq).basis_eq_pow j, ← AdjoinRoot.mk_X, ← map_pow]

private theorem factorBasis_repr (q : K[X]) (hq : q.Monic) (d : ℕ)
    (hd : q.natDegree = d) (i : Fin d) (t : K[X]) :
    (factorBasis q hq d hd).repr (Ideal.Quotient.mk _ t) i = (t %ₘ q).coeff i.val := by
  subst d
  change (AdjoinRoot.powerBasisAux' hq).repr (AdjoinRoot.mk q t) i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.modByMonicHom_mk]

def familyBasis {ι κ : Type*} [Fintype ι] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i,Fin (d i)) ≃ κ) (hp : ∀ i,(p i).Monic)
    (hd : ∀ i,(p i).natDegree = d i) :
    Basis κ K (∀ i,Block (p i)) :=
  (Pi.basis fun i => factorBasis (p i) (hp i) (d i) (hd i)).reindex e

theorem blockMatrix_eq_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i, Fin (d i)) ≃ κ) (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i) :
    blockMatrix p d e = LinearMap.toMatrix (familyBasis p d e hp hd)
      (familyBasis p d e hp hd) (Algebra.lsmul K K (∀ i, Block (p i)) (X : K[X])) := by
  ext i j
  obtain ⟨⟨a,s⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,t⟩,rfl⟩ := e.surjective j
  rw [LinearMap.toMatrix_apply]
  unfold familyBasis
  rw [Basis.reindex_apply,Basis.repr_reindex]
  simp only [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Pi.basis_repr,Pi.basis_apply]
  unfold blockMatrix
  simp only [Equiv.symm_apply_apply]
  split_ifs with h
  · subst b
    change _ = (factorBasis (p a) (hp a) (d a) (hd a)).repr
      ((X : K[X]) • (Pi.single a (factorBasis (p a) (hp a) (d a) (hd a) t) : ∀ i,Block (p i)) a) s
    rw [Pi.single_eq_same,factorBasis_apply]
    change _ = (factorBasis (p a) (hp a) (d a) (hd a)).repr
      (Ideal.Quotient.mk _ (X * X ^ (t : ℕ))) s
    rw [← pow_succ',factorBasis_repr]
    have ht := congrArg (fun x : Σ i, Fin (d i) => x.2.val) (e.symm_apply_apply ⟨a,t⟩)
    have hs := congrArg (fun x : Σ i, Fin (d i) => x.2.val) (e.symm_apply_apply ⟨a,s⟩)
    change (e.symm (e ⟨a,t⟩)).2.val = t.val at ht
    change (e.symm (e ⟨a,s⟩)).2.val = s.val at hs
    rw [ht,hs]
  · change _ = (factorBasis (p a) (hp a) (d a) (hd a)).repr
      ((X : K[X]) • (Pi.single b (factorBasis (p b) (hp b) (d b) (hd b) t) : ∀ i,Block (p i)) a) s
    rw [Pi.single_eq_of_ne h,smul_zero,map_zero,Finsupp.zero_apply]

/-- The polynomial module associated to a matrix acting on the actual
coordinate vector space. -/
abbrev MatrixModule {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (A : Matrix κ κ R) :=
  Module.AEval' (Matrix.toLin' A)

set_option maxHeartbeats 600000 in
def blockModuleEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i, Fin (d i)) ≃ κ) (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i) :
    MatrixModule (blockMatrix p d e) ≃ₗ[K[X]] (∀ i, Block (p i)) := by
  let b := familyBasis p d e hp hd
  refine LinearEquiv.ofAEval (Matrix.toLin' (blockMatrix p d e)) b.equivFun.symm ?_
  intro v
  change b.equivFun.symm (Matrix.toLin' (blockMatrix p d e) v) =
    Algebra.lsmul K K (∀ i, Block (p i)) (X : K[X]) (b.equivFun.symm v)
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  change Matrix.toLin' (blockMatrix p d e) v =
    b.equivFun (Algebra.lsmul K K (∀ i, Block (p i)) (X : K[X]) (b.equivFun.symm v))
  have h := LinearMap.toMatrix_mulVec_repr b b (Algebra.lsmul K K (∀ i,Block (p i)) (X : K[X])) (b.equivFun.symm v)
  rw [blockMatrix_eq_toMatrix p d e hp hd,Matrix.toLin'_apply]
  have hv : (⇑(b.repr (b.equivFun.symm v)) : κ → K) = v := by
    rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
  rw [hv] at h
  exact h

/-- Similarity of matrices over a commutative ring is exactly isomorphism
of their polynomial modules. -/
theorem isConj_iff_matrixModuleEquiv {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix κ κ R) :
    IsConj A B ↔ Nonempty (MatrixModule A ≃ₗ[R[X]] MatrixModule B) := by
  constructor
  · rintro ⟨g,hg⟩
    let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
    have h (v : κ → R) : e (Matrix.toLin' A v) = Matrix.toLin' B (e v) := by
      change Matrix.toLin' g.val (Matrix.toLin' A v) = Matrix.toLin' B (Matrix.toLin' g.val v)
      rw [← Matrix.toLin'_mul_apply,hg.eq,Matrix.toLin'_mul_apply]
    refine ⟨LinearEquiv.ofAEval _ (e.trans (Module.AEval'.of (Matrix.toLin' B))) ?_⟩
    intro v
    change (Module.AEval'.of (Matrix.toLin' B)) (e (Matrix.toLin' A v)) =
      X • (Module.AEval'.of (Matrix.toLin' B)) (e v)
    rw [h,Module.AEval'.X_smul_of]
  · rintro ⟨f⟩
    let e := (Module.AEval'.of (Matrix.toLin' A)).trans
      ((f.restrictScalars R).trans (Module.AEval'.of (Matrix.toLin' B)).symm)
    let g : GeneralLinearGroup κ R := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    refine ⟨g,?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    have hg : Matrix.toLin' g.val = e.toLinearMap := by
      change (Matrix.GeneralLinearGroup.toLin g).val = _
      rw [show Matrix.GeneralLinearGroup.toLin g = LinearMap.GeneralLinearGroup.ofLinearEquiv e from
        (Matrix.GeneralLinearGroup.toLin).apply_symm_apply _]
      rfl
    rw [hg]
    apply LinearMap.ext
    intro v
    change e (Matrix.toLin' A v) = Matrix.toLin' B (e v)
    change (Module.AEval'.of (Matrix.toLin' B)).symm
      (f (Module.AEval'.of (Matrix.toLin' A) (Matrix.toLin' A v))) = _
    rw [← Module.AEval'.X_smul_of,f.map_smul,Module.AEval.of_symm_X_smul]
    rfl

private abbrev Index (l : List K[X]) :=
  Σ i : Fin l.length, Fin (l.get i).natDegree

private def listMatrix {κ : Type*} (l : List K[X]) (e : Index l ≃ κ) :
    Matrix κ κ K :=
  blockMatrix (fun i : Fin l.length => l.get i) (fun i => (l.get i).natDegree) e

private def listModuleEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (l : List K[X]) (hl : Ordered l) (e : Index l ≃ κ) :
    MatrixModule (listMatrix l e) ≃ₗ[K[X]] Blocks l :=
  blockModuleEquiv _ _ e (fun i => (hl.1 (l.get i) (List.get_mem _ _)).1) (fun _ => rfl)

private theorem exists_listMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ K) :
    ∃ l : List K[X], Ordered l ∧ ∃ e : Index l ≃ κ, IsConj A (listMatrix l e) := by
  classical
  obtain ⟨l,hl,⟨g⟩⟩ := exists_orderedBlocks
    (Module.AEval.isTorsion_of_finiteDimensional K (κ → K) (Matrix.toLin' A))
  let b : Basis (Index l) K (Blocks l) :=
    Pi.basis fun i : Fin l.length => factorBasis (l.get i) (hl.1 _ (List.get_mem _ _)).1 _ rfl
  have hc : Fintype.card (Index l) = Fintype.card κ := by
    calc
      _ = Module.finrank K (Blocks l) := (Module.finrank_eq_card_basis b).symm
      _ = Module.finrank K (MatrixModule A) := (g.restrictScalars K).finrank_eq.symm
      _ = Module.finrank K (κ → K) := (Module.AEval'.of (Matrix.toLin' A)).finrank_eq.symm
      _ = _ := Module.finrank_fintype_fun_eq_card K
  let e := Fintype.equivOfCardEq hc
  exact ⟨l,hl,e,(isConj_iff_matrixModuleEquiv _ _).mpr
    ⟨g.trans (listModuleEquiv l hl e).symm⟩⟩

private theorem ordered_map (f : K →+* L) (l : List K[X]) (hl : Ordered l) :
    Ordered (l.map (Polynomial.map f)) := by
  refine ⟨?_,List.pairwise_map.mpr (hl.2.imp ?_)⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    refine ⟨(hl.1 p hp).1.map f,fun h => (hl.1 p hp).2 ?_⟩
    apply Polynomial.map_injective f f.injective
    simpa only [Polynomial.map_one] using h
  · intro p q h
    exact map_dvd (Polynomial.mapRingHom f) h

private def mappedBlocksEquiv (l : List K[X]) (f : K →+* L) :
    (∀ i : Fin l.length, Block ((l.get i).map f)) ≃ₗ[L[X]]
      Blocks (l.map (Polynomial.map f)) := by
  let e : Fin l.length ≃ Fin (l.map (Polynomial.map f)).length := finCongr (by simp)
  have h (i : Fin l.length) :
      (l.map (Polynomial.map f)).get (e i) = (l.get i).map f := by
    simp [e, List.get_eq_getElem]
  exact (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _
      (show (Ideal.span {(l.get i).map f} : Submodule L[X] L[X]) =
        (Ideal.span {(l.map (Polynomial.map f)).get (e i)} : Submodule L[X] L[X]) by rw [h])).trans
    (LinearEquiv.piCongrLeft L[X] (fun i => Block ((l.map (Polynomial.map f)).get i)) e)

private theorem mappedList_module {κ : Type*} [Fintype κ] [DecidableEq κ]
    (l : List K[X]) (hl : Ordered l) (e : Index l ≃ κ) (f : K →+* L) :
    Nonempty (MatrixModule ((listMatrix l e).map f) ≃ₗ[L[X]]
      Blocks (l.map (Polynomial.map f))) := by
  let p : Fin l.length → K[X] := fun i => l.get i
  have hp (i) : (p i).Monic := (hl.1 _ (List.get_mem _ _)).1
  change Nonempty (MatrixModule ((blockMatrix p (fun i => (p i).natDegree) e).map f) ≃ₗ[L[X]] _)
  rw [blockMatrix_map _ _ _ hp]
  exact ⟨(blockModuleEquiv _ _ e (fun i => (hp i).map f)
    (fun i => (hp i).natDegree_map f)).trans (mappedBlocksEquiv l f)⟩

/-- Ordinary matrix conjugacy is reflected by arbitrary field extension.
This follows from the uniqueness of the ordered cyclic factors, rather
than a determinant-locus argument (so finite base fields are allowed). -/
theorem isConj_map_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : K →+* L) (A B : Matrix κ κ K) :
    IsConj (A.map f) (B.map f) ↔ IsConj A B := by
  constructor
  · intro h
    obtain ⟨l,hl,e,he⟩ := exists_listMatrix A
    obtain ⟨k,hk,g,hg⟩ := exists_listMatrix B
    have h' := (f.mapMatrix.toMonoidHom.map_isConj he).symm.trans (h.trans (f.mapMatrix.toMonoidHom.map_isConj hg))
    obtain ⟨u⟩ := (isConj_iff_matrixModuleEquiv _ _).mp h'
    obtain ⟨v⟩ := mappedList_module l hl e f
    obtain ⟨w⟩ := mappedList_module k hk g f
    have eq := orderedBlocks_unique _ _ (ordered_map f l hl) (ordered_map f k hk)
      (v.symm.trans (u.trans w))
    have hEq := (List.map_injective_iff.mpr (Polynomial.map_injective f f.injective)) eq
    subst k
    have hh : IsConj (listMatrix l e) (listMatrix l g) :=
      (isConj_iff_matrixModuleEquiv _ _).mpr ⟨(listModuleEquiv l hl e).trans
        (listModuleEquiv l hl g).symm⟩
    exact he.trans (hh.trans hg.symm)
  · intro h; exact f.mapMatrix.toMonoidHom.map_isConj h

/-- The ordinary conjugacy relation on matrix units agrees with
ordinary conjugacy in the matrix ring. -/
theorem matrix_conj_iff {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : GeneralLinearGroup κ R) :
    IsConj (a : Matrix κ κ R) b ↔ IsConj a b := by
  constructor
  · rintro ⟨c,hc⟩
    apply isConj_iff.mpr
    refine ⟨c,Units.ext ?_⟩
    change c.val * a.val * c⁻¹.val = b.val
    rw [hc.eq,mul_assoc,Units.mul_inv,mul_one]
  · exact fun h => (Units.coeHom (Matrix κ κ R)).map_isConj h

/-- The same scalar-extension reflection on the actual general linear group. -/
theorem generalLinear_isConj_map_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : K →+* L) (a b : GeneralLinearGroup κ K) :
    IsConj (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f b) ↔ IsConj a b :=
  (matrix_conj_iff _ _).symm.trans
    ((isConj_map_iff f a.val b.val).trans (matrix_conj_iff a b))

private theorem descendPolynomial (f : K →+* L) (σ : L →+* L)
    (hfixed : ∀ z, σ z = z → z ∈ Set.range f) (p : L[X]) (hp : p.map σ = p) :
    ∃ q : K[X], q.map f = p := by
  exact (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts p).mpr fun i => hfixed _ (by rw [← coeff_map,hp]))

/-- If a field automorphism preserves a matrix's conjugacy class and its
fixed coefficients lie in the base field, the matrix is conjugate over the
extension to a matrix over that base. No regularity or semisimplicity
assumption is used. -/
theorem exists_conj_of_invariant_class {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : K →+* L) (σ : L →+* L) (hfixed : ∀ z, σ z = z → z ∈ Set.range f)
    (A : Matrix κ κ L) (h : IsConj A (A.map σ)) :
    ∃ B : Matrix κ κ K, IsConj A (B.map f) := by
  classical
  obtain ⟨l,hl,e,he⟩ := exists_listMatrix A
  have hh := he.symm.trans (h.trans (σ.mapMatrix.toMonoidHom.map_isConj he))
  obtain ⟨g⟩ := (isConj_iff_matrixModuleEquiv _ _).mp hh
  obtain ⟨g'⟩ := mappedList_module l hl e σ
  have hEq := orderedBlocks_unique _ _ hl (ordered_map σ l hl)
    ((listModuleEquiv l hl e).symm.trans (g.trans g'))
  let p : Fin l.length → L[X] := fun i => l.get i
  have hp (i) : (p i).Monic := (hl.1 _ (List.get_mem _ _)).1
  have hfix (i) : (p i).map σ = p i :=
    (List.map_inj_left (f:=Polynomial.map σ) (g:=id)).mp
      (by simpa only [List.map_id] using hEq.symm) _ (List.get_mem _ _)
  choose q hq using fun i => descendPolynomial f σ hfixed (p i) (hfix i)
  have hm (i) : (q i).Monic := Polynomial.monic_map_iff.mp (hq i ▸ hp i)
  refine ⟨blockMatrix q (fun i => (p i).natDegree) e,?_⟩
  rw [blockMatrix_map _ _ _ hm]
  have hq' : (fun i => (q i).map f) = p := funext hq
  rw [hq']
  exact he


/-- The native block polynomial-module isomorphism has the actual power
basis coordinates of the matrix on each factor. -/
private theorem blockModuleEquiv_repr_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (p : ι → K[X]) (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ κ)
    (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i)
    (v : κ → K) (i : ι) (j : Fin (d i)) :
    (factorBasis (p i) (hp i) (d i) (hd i)).repr
      ((blockModuleEquiv p d e hp hd) ((Module.AEval'.of (Matrix.toLin' (blockMatrix p d e))) v) i) j =
      v (e ⟨i,j⟩) := by
  let b := familyBasis p d e hp hd
  change (factorBasis (p i) (hp i) (d i) (hd i)).repr (b.equivFun.symm v i) j = _
  have hh := congrFun (b.equivFun.apply_symm_apply v) (e ⟨i,j⟩)
  change b.repr (b.equivFun.symm v) (e ⟨i,j⟩) = v (e ⟨i,j⟩) at hh
  conv at hh => lhs; unfold b familyBasis
  rw [Basis.repr_reindex] at hh
  simp only [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Pi.basis_repr] at hh
  exact hh

/-- The coordinates of each block factor are the coefficients of the
canonical monic remainder. This makes coefficient compatibility a
statement about the actual block matrix module, without a second basis. -/
theorem blockModuleEquiv_modByMonic_coeff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (p : ι → K[X]) (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ κ)
    (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i)
    (v : κ → K) (i : ι) (j : Fin (d i)) (t : K[X])
    (ht : ((blockModuleEquiv p d e hp hd)
      ((Module.AEval'.of (Matrix.toLin' (blockMatrix p d e))) v) i) = Ideal.Quotient.mk _ t) :
    (t %ₘ p i).coeff j.val = v (e ⟨i,j⟩) := by
  have hh := blockModuleEquiv_repr_apply p d e hp hd v i j
  rw [ht,factorBasis_repr] at hh
  exact hh


/-- A coefficient automorphism of the actual field, fixing the monic
factors, is compatible with the actual block-module coordinate maps.
The factor automorphisms are specified by their effect on quotient
polynomial representatives, so no alternate coefficient model enters. -/
theorem blockModuleEquiv_coefficients {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (p : ι → K[X]) (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ κ)
    (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i)
    (hn : ∀ i, p i ≠ 1) (σ : K ≃+* K)
    (hfix : ∀ i, (p i).map σ = p i)
    (aut : ∀ i, Block (p i) ≃+* Block (p i))
    (haut : ∀ i t, aut i (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ (t.map σ))
    (v : κ → K) (i : ι) :
    aut i ((blockModuleEquiv p d e hp hd)
      ((Module.AEval'.of (Matrix.toLin' (blockMatrix p d e))) v) i) =
      (blockModuleEquiv p d e hp hd)
        ((Module.AEval'.of (Matrix.toLin' (blockMatrix p d e))) (fun j => σ (v j))) i := by
  let g := blockModuleEquiv p d e hp hd
  let h := Module.AEval'.of (Matrix.toLin' (blockMatrix p d e))
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (g (h v) i)
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (g (h (fun j => σ (v j))) i)
  change aut i (g (h v) i) = _
  rw [← ht,← hu,haut]
  apply (AdjoinRoot.mk_leftInverse (hp i)).injective
  change AdjoinRoot.modByMonicHom (hp i) (AdjoinRoot.mk (p i) (t.map σ)) =
    AdjoinRoot.modByMonicHom (hp i) (AdjoinRoot.mk (p i) u)
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk]
  ext n
  by_cases hnd : n < d i
  · let j : Fin (d i) := ⟨n,hnd⟩
    have h₁ := blockModuleEquiv_modByMonic_coeff p d e hp hd v i j t ht.symm
    have h₂ := blockModuleEquiv_modByMonic_coeff p d e hp hd (fun j => σ (v j)) i j u hu.symm
    have hm : (t.map σ) %ₘ p i = (t %ₘ p i).map σ := by
      have hh : (t %ₘ p i).map σ.toRingHom = t.map σ.toRingHom %ₘ (p i).map σ.toRingHom :=
        Polynomial.map_modByMonic σ.toRingHom (hp i)
      have hfix' : (p i).map σ.toRingHom = p i := hfix i
      rw [hfix'] at hh
      exact hh.symm
    rw [hm,Polynomial.coeff_map]
    change σ ((t %ₘ p i).coeff j.val) = (u %ₘ p i).coeff j.val
    rw [h₁,h₂]
  · have htdeg := natDegree_modByMonic_lt (t.map σ) (hp i) (hn i)
    have hudeg := natDegree_modByMonic_lt u (hp i) (hn i)
    rw [hd] at htdeg hudeg
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le htdeg (Nat.le_of_not_gt hnd)),
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hudeg (Nat.le_of_not_gt hnd))]

end TruthMines.Core.LinearAlgebra.CyclicModules


noncomputable section
open Polynomial Module
open TruthMines.Core.LinearAlgebra.CyclicModules
universe u v
namespace TruthMines.Core.LinearAlgebra.CyclicModules
variable {K : Type u} [Field K]

/-- Remove the zero-length summands in the native prime-power PID decomposition. -/
private def stripZeros {ι : Type*} (p : ι → K[X]) (k : ι → ℕ) :
    ((i : ι) → Block (p i ^ k i)) ≃ₗ[K[X]]
      ((i : {i : ι // 0 < k i}) → Block (p i.val ^ k i.val)) where
  toFun f i := f i.val
  invFun g i := if h : 0 < k i then g ⟨i,h⟩ else 0
  left_inv f := by
    funext i
    by_cases h : 0 < k i
    · simp [h]
    · have he : k i = 0 := Nat.eq_zero_of_not_pos h
      simp only [dite_eq_right h]
      have hs : Subsingleton (Block (p i ^ k i)) := by
        rw [he,pow_zero]
        exact Ideal.Quotient.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
  right_inv g := by funext i; simp [i.property]
  map_add' f g := rfl
  map_smul' r f := rfl

open scoped DirectSum in
/-- Group the genuine monic prime powers of the native PID decomposition
by the irreducible polynomial and its positive length. -/
theorem primaryDecomposition {M : Type v} [AddCommGroup M] [Module K[X] M]
    [Module.Finite K[X] M] (hM : Module.IsTorsion K[X] M) :
    ∃ (β : Type u) (_ : Fintype β) (p : β → K[X]) (k m : β → ℕ),
      (∀ b, (p b).Monic ∧ Irreducible (p b)) ∧ (∀ b, 0 < k b) ∧ (∀ b, 0 < m b) ∧
      Function.Injective (fun b => (p b,k b)) ∧
      Nonempty (M ≃ₗ[K[X]] ((i : Σ b,Fin (m b)) → Block (p i.1 ^ k i.1))) := by
  classical
  obtain ⟨ι,_,p,hp,k,⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  let p' : ι → K[X] := fun i => normalize (p i)
  have hmonic (i : ι) : (p' i).Monic := monic_normalize (hp i).ne_zero
  have hirr (i : ι) : Irreducible (p' i) := (associated_normalize (p i)).irreducible_iff.mp (hp i)
  let g : ((i : ι) → Block (p i ^ k i)) ≃ₗ[K[X]] ((i : ι) → Block (p' i ^ k i)) :=
    LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _
      (congrArg (fun I : Ideal K[X] => (I : Submodule K[X] K[X]))
        (Ideal.span_singleton_eq_span_singleton.mpr (show Associated (p i ^ k i) (p' i ^ k i) from by
          obtain ⟨u,hu⟩ := associated_normalize (p i)
          refine ⟨u ^ k i,?_⟩
          rw [Units.val_pow_eq_pow_val,← mul_pow,hu])))
  let J := {i : ι // 0 < k i}
  let key : J → K[X] × ℕ := fun i => (p' i.val,k i.val)
  let β := Set.range key
  let : Fintype β := Fintype.ofFinite β
  let a : J → β := fun i => ⟨key i,⟨i,rfl⟩⟩
  let p₀ : β → K[X] := fun b => b.val.1
  let k₀ : β → ℕ := fun b => b.val.2
  let m₀ : β → ℕ := fun b => Fintype.card {i : J // a i = b}
  let E : (Σ b : β, Fin (m₀ b)) ≃ J :=
    (Equiv.sigmaCongrRight fun b => (Fintype.equivFin {i : J // a i = b}).symm).trans
      (Equiv.sigmaFiberEquiv a)
  have hE (i : Σ b : β,Fin (m₀ b)) : a (E i) = i.1 := by
    change a ((Fintype.equivFin {j : J // a j = i.1}).symm i.2).val = i.1
    exact ((Fintype.equivFin {j : J // a j = i.1}).symm i.2).property
  have hpE (i : Σ b : β,Fin (m₀ b)) : p' (E i).val = p₀ i.1 := by
    exact congrArg p₀ (hE i)
  have hkE (i : Σ b : β,Fin (m₀ b)) : k (E i).val = k₀ i.1 := by
    exact congrArg k₀ (hE i)
  let g₀ := e.trans (DFinsupp.linearEquivFunOnFintype.trans (g.trans (stripZeros p' k)))
  let g₁ := (LinearEquiv.piCongrLeft K[X] (fun i : J => Block (p' i.val ^ k i.val)) E).symm
  let g₂ : ((i : Σ b : β,Fin (m₀ b)) → Block (p' (E i).val ^ k (E i).val)) ≃ₗ[K[X]]
      ((i : Σ b : β,Fin (m₀ b)) → Block (p₀ i.1 ^ k₀ i.1)) :=
    LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (by rw [hpE,hkE])
  refine ⟨β,inferInstance,p₀,k₀,m₀,?_,?_,?_,?_,⟨g₀.trans (g₁.trans g₂)⟩⟩
  · intro b
    obtain ⟨i,hi⟩ := b.property
    have h : a i = b := Subtype.ext hi
    rw [← h]
    exact ⟨hmonic i.val,hirr i.val⟩
  · intro b
    obtain ⟨i,hi⟩ := b.property
    have h : a i = b := Subtype.ext hi
    rw [← h]
    exact i.property
  · intro b
    obtain ⟨i,hi⟩ := b.property
    exact Fintype.card_pos_iff.mpr ⟨⟨i,Subtype.ext hi⟩⟩
  · intro b c h
    exact Subtype.ext h
end TruthMines.Core.LinearAlgebra.CyclicModules

namespace TruthMines.Core.LinearAlgebra.CyclicModules

variable {K : Type u} [Field K]

/-- The genuine matrix of any finite-dimensional operator can be grouped
by its monic irreducible polynomial and positive primary length. -/
theorem exists_primaryBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ K) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (p : β → K[X]) (k m : β → ℕ),
      (∀ b, (p b).Monic ∧ Irreducible (p b)) ∧ (∀ b, 0 < k b) ∧ (∀ b, 0 < m b) ∧
      Function.Injective (fun b => (p b,k b)) ∧
      ∃ (e : (Σ i : Σ b, Fin (m b), Fin ((p i.1 ^ k i.1).natDegree)) ≃ κ),
        IsConj A (blockMatrix (fun i : Σ b, Fin (m b) => p i.1 ^ k i.1)
          (fun i : Σ b, Fin (m b) => (p i.1 ^ k i.1).natDegree) e) := by
  classical
  obtain ⟨β,_,p,k,m,hp,hk,hm,hinj,⟨g⟩⟩ := primaryDecomposition
    (Module.AEval.isTorsion_of_finiteDimensional K (κ → K) (Matrix.toLin' A))
  let q : (Σ b,Fin (m b)) → K[X] := fun i => p i.1 ^ k i.1
  have hq (i : Σ b,Fin (m b)) : (q i).Monic := (hp i.1).1.pow (k i.1)
  let J := Σ i : Σ b,Fin (m b), Fin ((q i).natDegree)
  let b : Basis J K ((i : Σ b,Fin (m b)) → Block (q i)) :=
    Pi.basis fun i => factorBasis (q i) (hq i) _ rfl
  have hc : Fintype.card J = Fintype.card κ := by
    calc
      _ = Module.finrank K ((i : Σ b,Fin (m b)) → Block (q i)) := (Module.finrank_eq_card_basis b).symm
      _ = Module.finrank K (MatrixModule A) := (g.restrictScalars K).finrank_eq.symm
      _ = Module.finrank K (κ → K) := (Module.AEval'.of (Matrix.toLin' A)).finrank_eq.symm
      _ = _ := Module.finrank_fintype_fun_eq_card K
  let e := Fintype.equivOfCardEq hc
  refine ⟨β,inferInstance,Classical.decEq β,p,k,m,hp,hk,hm,hinj,e,?_⟩
  exact (isConj_iff_matrixModuleEquiv _ _).mpr
    ⟨g.trans (blockModuleEquiv q (fun i => (q i).natDegree) e hq (fun _ => rfl)).symm⟩
end TruthMines.Core.LinearAlgebra.CyclicModules
