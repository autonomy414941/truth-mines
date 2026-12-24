/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.CyclicModules
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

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

private def factorBasis (q : K[X]) (hq : q.Monic) (d : ℕ) (hd : q.natDegree = d) :
    Basis (Fin d) K (Block q) :=
  (AdjoinRoot.powerBasisAux' hq).reindex (finCongr hd)

private theorem factorBasis_apply (q : K[X]) (hq : q.Monic) (d : ℕ)
    (hd : q.natDegree = d) (j : Fin d) :
    factorBasis q hq d hd j = Ideal.Quotient.mk _ (X^j.val) := by
  subst d
  change (AdjoinRoot.powerBasisAux' hq) j = AdjoinRoot.mk q (X^j.val)
  rw [← Basis.repr_symm_single_one,AdjoinRoot.powerBasisAux'_repr_symm_apply]
  rw [Finset.sum_eq_single j]
  · simp [monomial_one_right_eq_X_pow]
  · intro k _ hk
    simp [Finsupp.single_eq_of_ne hk]
  · simp

private theorem factorBasis_repr (q : K[X]) (hq : q.Monic) (d : ℕ)
    (hd : q.natDegree = d) (i : Fin d) (t : K[X]) :
    (factorBasis q hq d hd).repr (Ideal.Quotient.mk _ t) i = (t %ₘ q).coeff i.val := by
  subst d
  change (AdjoinRoot.powerBasisAux' hq).repr (AdjoinRoot.mk q t) i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.modByMonicHom_mk]

private def familyBasis {ι κ : Type*} [Fintype ι] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i,Fin (d i)) ≃ κ) (hp : ∀ i,(p i).Monic)
    (hd : ∀ i,(p i).natDegree = d i) :
    Basis κ K (∀ i,Block (p i)) :=
  (Pi.basis fun i => factorBasis (p i) (hp i) (d i) (hd i)).reindex e

private theorem blockMatrix_eq_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i, Fin (d i)) ≃ κ) (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i) :
    blockMatrix p d e = LinearMap.toMatrix (familyBasis p d e hp hd)
      (familyBasis p d e hp hd) (polyAction (∀ i, Block (p i)) (X : K[X])) := by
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
private def blockModuleEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι → K[X]) (d : ι → ℕ)
    (e : (Σ i, Fin (d i)) ≃ κ) (hp : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = d i) :
    MatrixModule (blockMatrix p d e) ≃ₗ[K[X]] (∀ i, Block (p i)) := by
  let b := familyBasis p d e hp hd
  refine LinearEquiv.ofAEval (Matrix.toLin' (blockMatrix p d e)) b.equivFun.symm ?_
  intro v
  change b.equivFun.symm (Matrix.toLin' (blockMatrix p d e) v) =
    polyAction (∀ i, Block (p i)) (X : K[X]) (b.equivFun.symm v)
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  change Matrix.toLin' (blockMatrix p d e) v =
    b.equivFun (polyAction (∀ i, Block (p i)) (X : K[X]) (b.equivFun.symm v))
  have h := LinearMap.toMatrix_mulVec_repr b b (polyAction (∀ i,Block (p i)) (X : K[X])) (b.equivFun.symm v)
  rw [blockMatrix_eq_toMatrix p d e hp hd,Matrix.toLin'_apply]
  have hv : (⇑(b.repr (b.equivFun.symm v)) : κ → K) = v := by
    rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
  rw [hv] at h
  exact h

private theorem isConj_iff_matrixModuleEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix κ κ K) :
    IsConj A B ↔ Nonempty (MatrixModule A ≃ₗ[K[X]] MatrixModule B) := by
  constructor
  · rintro ⟨g,hg⟩
    let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
    have h (v : κ → K) : e (Matrix.toLin' A v) = Matrix.toLin' B (e v) := by
      change Matrix.toLin' g.val (Matrix.toLin' A v) = Matrix.toLin' B (Matrix.toLin' g.val v)
      rw [← Matrix.toLin'_mul_apply,hg.eq,Matrix.toLin'_mul_apply]
    refine ⟨LinearEquiv.ofAEval _ (e.trans (Module.AEval'.of (Matrix.toLin' B))) ?_⟩
    intro v
    change (Module.AEval'.of (Matrix.toLin' B)) (e (Matrix.toLin' A v)) =
      X • (Module.AEval'.of (Matrix.toLin' B)) (e v)
    rw [h,Module.AEval'.X_smul_of]
  · rintro ⟨f⟩
    let e := (Module.AEval'.of (Matrix.toLin' A)).trans
      ((f.restrictScalars K).trans (Module.AEval'.of (Matrix.toLin' B)).symm)
    let g : GeneralLinearGroup κ K := Matrix.GeneralLinearGroup.toLin.symm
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

private theorem isConj_map_forward {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : K →+* L) {A B : Matrix κ κ K} (h : IsConj A B) :
    IsConj (A.map f) (B.map f) := by
  obtain ⟨g,hg⟩ := h
  let F : Matrix κ κ K →+* Matrix κ κ L := f.mapMatrix
  refine ⟨Units.map F.toMonoidHom g,?_⟩
  change F g.val * F A = F B * F g.val
  rw [← F.map_mul,← F.map_mul,hg.eq]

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
    have h' := (isConj_map_forward f he).symm.trans (h.trans (isConj_map_forward f hg))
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
  · exact isConj_map_forward f

/-- The ordinary conjugacy relation on matrix units agrees with
ordinary conjugacy in the matrix ring. -/
theorem matrix_conj_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : GeneralLinearGroup κ K) :
    IsConj (a : Matrix κ κ K) b ↔ IsConj a b := by
  constructor
  · rintro ⟨c,hc⟩
    apply isConj_iff.mpr
    refine ⟨c,Units.ext ?_⟩
    change c.val * a.val * c⁻¹.val = b.val
    rw [hc.eq,mul_assoc,Units.mul_inv,mul_one]
  · exact fun h => (Units.coeHom (Matrix κ κ K)).map_isConj h

/-- The same scalar-extension reflection on the actual general linear group. -/
theorem generalLinear_isConj_map_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : K →+* L) (a b : GeneralLinearGroup κ K) :
    IsConj (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f b) ↔ IsConj a b :=
  (matrix_conj_iff _ _).symm.trans
    ((isConj_map_iff f a.val b.val).trans (matrix_conj_iff a b))

private theorem list_fixed_of_map_eq {T : Type*} (f : T → T) (l : List T) (h : l.map f = l) :
    ∀ t ∈ l, f t = t := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons,List.cons.injEq] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact h.1
      · exact ih h.2 _ ht

private theorem descendPolynomial (f : K →+* L) (σ : L →+* L)
    (hfixed : ∀ z, σ z = z → z ∈ Set.range f) (p : L[X]) (hp : p.map σ = p) :
    ∃ q : K[X], q.map f = p := by
  classical
  have hc (i : ℕ) : p.coeff i ∈ Set.range f :=
    hfixed _ (by rw [← coeff_map,hp])
  choose c hc using hc
  refine ⟨∑ i ∈ p.support,monomial i (c i),?_⟩
  change (Polynomial.mapRingHom f) (∑ i ∈ p.support,monomial i (c i)) = p
  rw [map_sum]
  change (∑ i ∈ p.support,(monomial i (c i)).map f) = p
  simp only [Polynomial.map_monomial,hc]
  exact p.sum_monomial_eq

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
  have hh := he.symm.trans (h.trans (isConj_map_forward σ he))
  obtain ⟨g⟩ := (isConj_iff_matrixModuleEquiv _ _).mp hh
  obtain ⟨g'⟩ := mappedList_module l hl e σ
  have hEq := orderedBlocks_unique _ _ hl (ordered_map σ l hl)
    ((listModuleEquiv l hl e).symm.trans (g.trans g'))
  let p : Fin l.length → L[X] := fun i => l.get i
  have hp (i) : (p i).Monic := (hl.1 _ (List.get_mem _ _)).1
  have hfix (i) : (p i).map σ = p i :=
    list_fixed_of_map_eq _ l hEq.symm _ (List.get_mem _ _)
  choose q hq using fun i => descendPolynomial f σ hfixed (p i) (hfix i)
  have hm (i) : (q i).Monic := Polynomial.monic_map_iff.mp (hq i ▸ hp i)
  refine ⟨blockMatrix q (fun i => (p i).natDegree) e,?_⟩
  rw [blockMatrix_map _ _ _ hm]
  have hq' : (fun i => (q i).map f) = p := funext hq
  rw [hq']
  exact he

end TruthMines.Core.LinearAlgebra.CyclicModules
