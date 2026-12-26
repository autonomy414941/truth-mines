/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.BaseChange
public import TruthMines.Core.Algebra.CentralSimple.InnerAutomorphism
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Data.Matrix.Basis

/-!
# Fixed-degree uniqueness of Brauer representatives

Brauer-equivalent central simple algebras of the same degree are
isomorphic. Equality of dimensions forces the stabilization sizes to
be equal. Skolem–Noether aligns the two scalar matrix subalgebras;
the resulting algebra isomorphism identifies their first matrix-unit
corners, recovering the original algebras.
-/

@[expose] public noncomputable section

open Module
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K]

/-- The genuine Brauer relation together with equality of dimensions
implies an actual algebra isomorphism, not merely stable equivalence. -/
theorem exists_algEquiv_of_brauerEquivalent_finrank_eq (A B : CSA.{u,u} K)
    (h : IsBrauerEquivalent A B) (hdim : Module.finrank K A = Module.finrank K B) :
    Nonempty (A ≃ₐ[K] B) := by
  classical
  obtain ⟨m,n,hm,hn,⟨e⟩⟩ := h
  have hd := e.toLinearEquiv.finrank_eq
  simp only [Module.finrank_matrix,Fintype.card_fin] at hd
  rw [← hdim] at hd
  have hmn : m = n := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change m ^ 2 = n ^ 2
    rw [pow_two,pow_two]
    exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := A)) hd
  subst n
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let fA : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m) (Fin m) A := (Algebra.ofId K A).mapMatrix
  let fB : Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m) (Fin m) B := (Algebra.ofId K B).mapMatrix
  obtain ⟨u,hu⟩ := skolemNoether (e.toAlgHom.comp fA) fB
  let E := e.trans (unitConjugationHom K (Matrix (Fin m) (Fin m) B) u)
  have hE (x : Matrix (Fin m) (Fin m) K) : E (fA x) = fB x := (hu x).symm
  let pA := Matrix.single i i (1:A)
  let pB := Matrix.single i i (1:B)
  have hpA : fA (Matrix.single i i (1:K)) = pA := by
    ext a b; by_cases ha : a = i <;> by_cases hb : b = i <;> simp [fA,pA,ha,hb,eq_comm]
  have hpB : fB (Matrix.single i i (1:K)) = pB := by
    ext a b; by_cases ha : a = i <;> by_cases hb : b = i <;> simp [fB,pB,ha,hb,eq_comm]
  have hp : E pA = pB := by rw [← hpA,hE,hpB]
  let g (a : A) := E (Matrix.single i i a) i i
  have hg (a : A) : Matrix.single i i (g a) = E (Matrix.single i i a) := by
    have hh : pB * E (Matrix.single i i a) * pB = E (Matrix.single i i a) := by
      rw [← hp,← map_mul,← map_mul]
      simp [pA]
    change Matrix.single i i (1:B) * E (Matrix.single i i a) * Matrix.single i i (1:B) = _ at hh
    simpa [g] using hh
  let f : A →ₐ[K] B := {
    toFun := g
    map_one' := by change E pA i i = 1; rw [hp]; simp [pB]
    map_mul' a b := by
      have hh := E.map_mul (Matrix.single i i a) (Matrix.single i i b)
      change E (Matrix.single i i a * Matrix.single i i b) = E (Matrix.single i i a) * E (Matrix.single i i b) at hh
      rw [Matrix.single_mul_single_same,← hg a,← hg b,Matrix.single_mul_single_same] at hh
      simpa [g] using congrArg (fun M : Matrix (Fin m) (Fin m) B => M i i) hh
    map_zero' := by simp [g]
    map_add' a b := by
      have hh := E.map_add (Matrix.single i i a) (Matrix.single i i b)
      rw [← Matrix.single_add] at hh
      exact congrArg (fun M : Matrix (Fin m) (Fin m) B => M i i) hh
    commutes' k := by
      change E (Matrix.single i i (algebraMap K A k)) i i = algebraMap K B k
      have hh : Matrix.single i i (algebraMap K A k) = k • pA := by
        change Matrix.single i i (algebraMap K A k) = k • Matrix.single i i (1:A)
        rw [Matrix.smul_single,Algebra.smul_def,mul_one]
      rw [hh,map_smul,hp,Matrix.smul_apply]
      simp [pB,Algebra.smul_def] }
  have hsurj : Function.Surjective f := by
    intro b
    let M := E.symm (Matrix.single i i b)
    have hM : pA * M * pA = M := by
      apply E.injective
      rw [map_mul,map_mul,hp]
      change pB * E (E.symm (Matrix.single i i b)) * pB = E (E.symm (Matrix.single i i b))
      rw [AlgEquiv.apply_symm_apply]
      simp [pB]
    change Matrix.single i i (1:A) * M * Matrix.single i i (1:A) = M at hM
    rw [Matrix.single_mul_mul_single,one_mul,mul_one] at hM
    refine ⟨M i i, ?_⟩
    change E (Matrix.single i i (M i i)) i i = b
    rw [hM]
    change E (E.symm (Matrix.single i i b)) i i = b
    rw [AlgEquiv.apply_symm_apply,Matrix.single_apply_same]
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective,hsurj⟩⟩

end TruthMines.Core.Algebra.BrauerGroup
