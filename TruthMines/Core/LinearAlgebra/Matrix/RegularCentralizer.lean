/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable

/-!
Commutativity of the actual matrix centralizer of a separable characteristic polynomial.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix Module Polynomial Set Function

namespace TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

section Split
variable {k V : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every commuting endomorphism acts by scalars on the same actual basis
of a split regular semisimple endomorphism. -/
private theorem exists_regularEigenbasis (a : End k V) (ha : a.charpoly.Separable) :
    ∃ (b : Basis a.charpoly.roots.toFinset k V),
      ∀ (d : End k V), Commute d a → ∀ i, ∃ z : k, z • b i = d (b i) := by
  let S := a.charpoly.roots.toFinset
  have hroot (i : S) : i.val ∈ a.charpoly.roots := Multiset.mem_toFinset.mp i.prop
  have hev (i : S) : a.HasEigenvalue i.val :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly a i.val).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic a).ne_zero).mp (hroot i))
  have hvec (i : S) := (hev i).exists_hasEigenvector
  choose x hx using hvec
  have hlin : LinearIndependent k x :=
    a.eigenvectors_linearIndependent' Subtype.val Subtype.val_injective x hx
  have hcard : Fintype.card S = finrank k V := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ha),
      IsAlgClosed.card_roots_eq_natDegree,LinearMap.charpoly_natDegree]
  let basis := Basis.mk hlin (hlin.span_eq_top_of_card_eq_finrank' hcard).ge
  have hdim (i : S) : finrank k (a.eigenspace i.val)=1 := by
    have hle := LinearMap.finrank_eigenspace_le a i.val
    rw [← Polynomial.count_roots,Multiset.count_eq_one_of_mem (Polynomial.nodup_roots ha) (hroot i)] at hle
    exact le_antisymm hle (Submodule.one_le_finrank_iff.mpr (hev i))
  have hpres (d : End k V) (hd : Commute d a) (i : S) :
      ∃ z : k, z • x i = d (x i) := by
    have hm : d (x i) ∈ a.eigenspace i.val := by
      rw [Module.End.mem_eigenspace_iff]
      calc
        a (d (x i)) = d (a (x i)) := congrArg (fun f : End k V => f (x i)) hd.eq.symm
        _ = i.val • d (x i) := by rw [(hx i).apply_eq_smul,map_smul]
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (hdim i) (hx i).1 (hx i).2] at hm
    exact Submodule.mem_span_singleton.mp hm
  refine ⟨basis,?_⟩
  intro d hd i
  change ∃ z : k, z • (Basis.mk hlin (hlin.span_eq_top_of_card_eq_finrank' hcard).ge) i = d ((Basis.mk hlin (hlin.span_eq_top_of_card_eq_finrank' hcard).ge) i)
  rw [Basis.mk_apply]
  exact hpres d hd i

/-- A regular semisimple operator has one-dimensional eigenspaces
forming a basis. In particular its actual centralizer is commutative. -/
theorem commute_end_of_charpoly_separable (a b c : End k V)
    (ha : a.charpoly.Separable) (hb : Commute b a) (hc : Commute c a) :
    Commute b c := by
  obtain ⟨basis,hpres⟩ := exists_regularEigenbasis a ha
  change b*c=c*b
  apply basis.ext
  intro i
  obtain ⟨lmb,hlmb⟩ := hpres b hb i
  obtain ⟨mu,hmu⟩ := hpres c hc i
  change b (c (basis i)) = c (b (basis i))
  calc
    b (c (basis i)) = mu • b (basis i) := by rw [←hmu,map_smul]
    _ = (mu*lmb) • basis i := by rw [←hlmb,smul_smul]
    _ = (lmb*mu) • basis i := by rw [mul_comm]
    _ = lmb • c (basis i) := by rw [←hmu,smul_smul]
    _ = c (b (basis i)) := by rw [←hlmb,map_smul]


/-- The operators commuting with a split regular semisimple operator
and having its characteristic polynomial form a finite set. The
eigenvalue tuple in the fixed common eigenbasis determines the operator. -/
theorem finite_commuting_end_same_charpoly (a : End k V) (ha : a.charpoly.Separable) :
    Finite {d : End k V // Commute d a ∧ d.charpoly = a.charpoly} := by
  obtain ⟨b,hb⟩ := exists_regularEigenbasis a ha
  let S := a.charpoly.roots.toFinset
  let D := {d : End k V // Commute d a ∧ d.charpoly = a.charpoly}
  have H : ∀ (d : D) (i : S), ∃ z : S, (z.val : k) • b i = d.val (b i) := by
    intro d i
    obtain ⟨z,hz⟩ := hb d.val d.prop.1 i
    have hvec : d.val.HasEigenvector z (b i) := by
      refine ⟨?_,b.ne_zero i⟩
      rw [Module.End.mem_eigenspace_iff,← hz]
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly d.val z).mp (Module.End.hasEigenvalue_of_hasEigenvector hvec)
    have hm : z ∈ S := by
      change z ∈ a.charpoly.roots.toFinset
      rw [← d.prop.2]
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr hr)
    exact ⟨⟨z,hm⟩,hz⟩
  choose f hf using H
  apply Finite.of_injective f
  intro d d' he
  apply Subtype.ext
  apply b.ext
  intro i
  rw [← hf d i,← hf d' i,he]

/-- The commutator image of a split regular semisimple operator intersects
its centralizer only at zero. In the shared eigenbasis every commutator
with the diagonal operator has zero diagonal entries. -/
theorem commuting_end_eq_zero_of_commutator (a x y : End k V) (ha : a.charpoly.Separable)
    (hx : Commute x a) (h : x = y*a - a*y) : x=0 := by
  obtain ⟨b,hb⟩ := exists_regularEigenbasis a ha
  choose μ hμ using hb a (Commute.refl a)
  choose lmb hlmb using hb x hx
  have hcoord (z : V) (i : a.charpoly.roots.toFinset) : b.repr (a z) i = μ i * b.repr z i := by
    have he := congrArg (fun w : V => b.repr (a w) i) (b.sum_repr z)
    simp only [map_sum,map_smul,← hμ,Basis.repr_self,Finsupp.finsetSum_apply,Finsupp.smul_apply,
      smul_eq_mul,Finsupp.single_apply] at he
    rw [Finset.sum_eq_single i] at he
    · simpa [mul_comm] using he.symm
    · intro j hj hji
      simp [hji]
    · simp
  apply b.ext
  intro i
  have he := congrArg (fun f : End k V => b.repr (f (b i)) i) h
  change b.repr (x (b i)) i = b.repr (y (a (b i)) - a (y (b i))) i at he
  simp only [← hlmb i,← hμ i,map_smul,map_sub,Finsupp.smul_apply,Finsupp.sub_apply,
    Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one,hcoord,sub_self] at he
  rw [← hlmb i,he,zero_smul]
  rfl

end Split

variable {k : Type*} [Field k] {n : ℕ}

private theorem commute_toLin'_map {L : Type*} [Field L] (φ : k →+* L)
    {a b : Matrix (Fin n) (Fin n) k} (h : Commute b a) :
    Commute (b.map φ).toLin' (a.map φ).toLin' := by
  change _ * _ = _ * _
  rw [Module.End.mul_eq_comp,Module.End.mul_eq_comp,← Matrix.toLin'_mul,← Matrix.toLin'_mul,← Matrix.map_mul,← Matrix.map_mul]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) k => (M.map φ).toLin') h.eq

theorem commute_matrix_of_charpoly_separable (a b c : Matrix (Fin n) (Fin n) k)
    (ha : a.charpoly.Separable) (hb : Commute b a) (hc : Commute c a) : Commute b c := by
  let L := AlgebraicClosure k
  let φ := algebraMap k L
  have hA : ((a.map φ).toLin').charpoly.Separable := by
    rw [Matrix.charpoly_toLin',Matrix.charpoly_map]
    exact ha.map
  have hB := commute_toLin'_map φ hb
  have hC := commute_toLin'_map φ hc
  have h := commute_end_of_charpoly_separable _ _ _ hA hB hC
  change b*c=c*b
  apply Matrix.map_injective φ.injective
  apply Matrix.toLin'.injective
  change ((b*c).map φ).toLin' = ((c*b).map φ).toLin'
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.toLin'_mul,Matrix.toLin'_mul]
  exact h.eq

/-- Actual matrices commuting with a regular semisimple matrix and having
its characteristic polynomial form a finite set over the original field. -/
theorem finite_commuting_matrix_same_charpoly (a : Matrix (Fin n) (Fin n) k)
    (ha : a.charpoly.Separable) :
    Finite {b : Matrix (Fin n) (Fin n) k // Commute b a ∧ b.charpoly = a.charpoly} := by
  let L := AlgebraicClosure k
  let φ := algebraMap k L
  let A := (a.map φ).toLin'
  have hA : A.charpoly.Separable := by
    rw [show A = (a.map φ).toLin' from rfl,Matrix.charpoly_toLin',Matrix.charpoly_map]
    exact ha.map
  let := finite_commuting_end_same_charpoly A hA
  let f : {b : Matrix (Fin n) (Fin n) k // Commute b a ∧ b.charpoly = a.charpoly} →
      {B : End L (Fin n → L) // Commute B A ∧ B.charpoly = A.charpoly} := fun b =>
    ⟨(b.val.map φ).toLin',commute_toLin'_map φ b.prop.1, by
      change ((b.val.map φ).toLin').charpoly = ((a.map φ).toLin').charpoly
      rw [Matrix.charpoly_toLin',Matrix.charpoly_toLin',Matrix.charpoly_map,Matrix.charpoly_map,b.prop.2]⟩
  apply Finite.of_injective f
  intro b c he
  apply Subtype.ext
  apply Matrix.map_injective φ.injective
  apply Matrix.toLin'.injective
  exact congrArg Subtype.val he

/-- Over an arbitrary field, the actual matrix commutator image of a
regular semisimple matrix meets its centralizer trivially. -/
theorem commuting_matrix_eq_zero_of_commutator (a x y : Matrix (Fin n) (Fin n) k)
    (ha : a.charpoly.Separable) (hx : Commute x a) (h : x = y*a - a*y) : x=0 := by
  let L := AlgebraicClosure k
  let φ := algebraMap k L
  have hA : ((a.map φ).toLin').charpoly.Separable := by
    rw [Matrix.charpoly_toLin',Matrix.charpoly_map]
    exact ha.map
  have he := commuting_end_eq_zero_of_commutator (a.map φ).toLin' (x.map φ).toLin'
    (y.map φ).toLin' hA (commute_toLin'_map φ hx) (by
      rw [Module.End.mul_eq_comp,Module.End.mul_eq_comp,← Matrix.toLin'_mul,← Matrix.toLin'_mul,← map_sub,← Matrix.map_mul,← Matrix.map_mul,
        ← Matrix.map_sub φ (map_sub φ)]; exact congrArg (fun z : Matrix (Fin n) (Fin n) k => (z.map φ).toLin') h)
  apply Matrix.map_injective φ.injective
  change x.map φ = (0 : Matrix (Fin n) (Fin n) k).map φ
  rw [Matrix.map_zero _ (map_zero φ)]
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact he

end TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
