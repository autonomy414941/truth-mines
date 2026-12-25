/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.BaseChange
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Projection

/-!
# Splitting is invariant under matrix stabilization

A corner of a split matrix algebra is the endomorphism algebra of the
image of its associated idempotent. Apply this to the actual first
matrix-unit corner of a stabilization to descend splitting to the
original algebra. In particular the native Brauer class is trivial
if and only if its central simple algebra is split.
-/

@[expose] public noncomputable section

open Module

namespace TruthMines.Core.Algebra.BrauerGroup

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [IsSimpleRing A]

/-- If a nonzero matrix stabilization is split, the original simple
algebra is split. The proof uses the actual matrix-unit corner and
its image subspace in the split representation. -/
theorem split_of_matrix_stabilization {m n : ℕ} (hm : m ≠ 0)
    (e : Matrix (Fin m) (Fin m) A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ r : ℕ, r ≠ 0 ∧ Nonempty (A ≃ₐ[K] Matrix (Fin r) (Fin r) K) := by
  classical
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let V := Fin n → K
  let F : Matrix (Fin m) (Fin m) A ≃ₐ[K] Module.End K V := e.trans Matrix.toLinAlgEquiv'
  let E (a : A) := F (Matrix.single i i a)
  let p := E 1
  let W := LinearMap.range p
  have hp : p*p = p := by rw [show p = F (Matrix.single i i (1:A)) from rfl,← map_mul]; simp
  have hpE (a : A) : p*E a = E a := by dsimp [E,p]; rw [← map_mul]; simp
  have hEp (a : A) : E a*p = E a := by dsimp [E,p]; rw [← map_mul]; simp
  have hpx (x : W) : p x.val = x.val := by
    obtain ⟨v,hv⟩ := x.prop
    rw [← hv]
    exact congrFun (congrArg DFunLike.coe hp) v
  have hpn : p ≠ 0 := by
    intro h
    have hh := F.injective (h.trans (map_zero F).symm)
    change Matrix.single i i (1:A) = 0 at hh
    exact (one_ne_zero (α := A)) (by simpa using congrArg (fun M : Matrix (Fin m) (Fin m) A => M i i) hh)
  let : Nontrivial W := by
    have hne : ∃ v, p v ≠ 0 := by
      by_contra! h
      exact hpn (LinearMap.ext fun v => h v)
    obtain ⟨v,hv⟩ := hne
    exact ⟨⟨⟨p v,⟨v,rfl⟩⟩,0,fun h => hv (congrArg Subtype.val h)⟩⟩
  let f : A →ₐ[K] Module.End K W := {
    toFun a := {
      toFun x := ⟨E a x.val, ⟨E a x.val, congrFun (congrArg DFunLike.coe (hpE a)) x.val⟩⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add (E a) x.val y.val
      map_smul' := by intro k x; apply Subtype.ext; exact (E a).map_smul k x.val }
    map_one' := by apply LinearMap.ext; intro x; exact Subtype.ext (hpx x)
    map_mul' a b := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change E (a*b) x.val = E a (E b x.val)
      have h : E (a*b) = E a * E b := by dsimp [E]; rw [← map_mul,Matrix.single_mul_single_same]
      rw [h]; rfl
    map_zero' := by apply LinearMap.ext; intro x; apply Subtype.ext; simp [E]
    map_add' a b := by apply LinearMap.ext; intro x; apply Subtype.ext; simp [E,Matrix.single_add]
    commutes' k := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      change E (algebraMap K A k) x.val = k • x.val
      have he : Matrix.single i i (algebraMap K A k) = k • Matrix.single i i (1:A) := by
        rw [Matrix.smul_single,Algebra.smul_def,mul_one]
      have hE : E (algebraMap K A k) = k • p := by dsimp [E,p]; rw [he,map_smul]
      rw [hE,LinearMap.smul_apply,hpx] }
  have hsurj : Function.Surjective f := by
    intro g
    let q : Module.End K V := W.subtype.comp (g.comp p.rangeRestrict)
    have hq : p*q*p = q := by
      apply LinearMap.ext
      intro v
      change p (g (p.rangeRestrict (p v))).val = (g (p.rangeRestrict v)).val
      have hv : p.rangeRestrict (p v) = p.rangeRestrict v := Subtype.ext
        (congrFun (congrArg DFunLike.coe hp) v)
      rw [hv,hpx]
    let a₀ := F.symm q
    have hc : Matrix.single i i (1:A) * a₀ * Matrix.single i i (1:A) = a₀ := by
      apply F.injective
      rw [map_mul,map_mul]
      change p * F (F.symm q) * p = F (F.symm q)
      rw [AlgEquiv.apply_symm_apply,hq]
    rw [Matrix.single_mul_mul_single,one_mul,mul_one] at hc
    refine ⟨a₀ i i,?_⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change F (Matrix.single i i (a₀ i i)) x.val = (g x).val
    rw [hc]
    change F (F.symm q) x.val = (g x).val
    rw [AlgEquiv.apply_symm_apply]
    change (g (p.rangeRestrict x.val)).val = (g x).val
    have hx : p.rangeRestrict x.val = x := Subtype.ext (hpx x)
    rw [hx]
  let r := Module.finrank K W
  exact ⟨r,ne_of_gt (Module.finrank_pos (R := K) (M := W)),
    ⟨(AlgEquiv.ofBijective f ⟨f.toRingHom.injective,hsurj⟩).trans (LinearMap.toMatrixAlgEquiv (Module.finBasis K W))⟩⟩

universe u
variable {k : Type u} [Field k]

/-- A central simple algebra represents the neutral native Brauer
class exactly when it is actually a split matrix algebra. -/
theorem brauerClass_eq_one_iff_split (B : CSA.{u,u} k) :
    (Quotient.mk _ B : _root_.BrauerGroup.{u,u} k) = 1 ↔
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (B ≃ₐ[k] Matrix (Fin n) (Fin n) k) := by
  rw [← brauerClass_field]
  constructor
  · intro h
    have he : IsBrauerEquivalent B (fieldCSA k) := Quotient.exact h
    obtain ⟨m,n,hm,hn,⟨e⟩⟩ := he
    exact split_of_matrix_stabilization hm e
  · rintro ⟨n,hn,⟨e⟩⟩
    exact Quotient.sound (brauerEquivalent_field_of_matrixAlgEquiv hn e)

end TruthMines.Core.Algebra.BrauerGroup
