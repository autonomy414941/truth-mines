/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar
import TruthMines.Core.InformationTheory.Quantum.UhlmannFidelity
import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.UnitaryCommutant
import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Factorization
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.NoncommRing

/-! # Polynomial continuation from actual unitary matrices

The spectral polar factorization, with the native nonnegative singular
spectrum, reduces polynomial identities to independent unit-circle
variables. The result applies to arbitrary complex matrices, singular or
not, and to all polynomial expressions in their entries.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix MatrixOrder ComplexOrder
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
variable {N : ℕ}

/-- The genuine unitary factors of the singular spectrum of a square matrix. -/
theorem exists_unitary_spectral_polar (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ L R : UN N, M=L.val*diagonal
      (fun i => (Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues i):ℂ))*R.val := by
  obtain ⟨W,hW,hM⟩ := exists_unitary_polar_right M
  let L : UN N := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvectorUnitary
  let R : UN N := L⁻¹ * ⟨W,hW⟩
  refine ⟨L,R,?_⟩
  have hspec := cfc_sqrt_eq_spectral (Matrix.posSemidef_self_mul_conjTranspose M)
  change CFC.sqrt (M*Mᴴ)=L.val*diagonal
    (fun i => (Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues i):ℂ))*L.valᴴ at hspec
  nth_rw 1 [hM]
  rw [hspec]
  change L.val*diagonal _*L.valᴴ*W = L.val*diagonal _*(L.valᴴ*W)
  noncomm_ring

/-- Polynomial identities on two independent actual unitary matrices extend to all complex matrices. -/
theorem polynomial_funext_unitary_pair
    (p q : MvPolynomial (Sum (Fin N × Fin N) (Fin N × Fin N)) ℂ)
    (h : ∀ A B : UN N, MvPolynomial.eval (Sum.elim (fun ij => A.val ij.1 ij.2)
      (fun ij => B.val ij.1 ij.2)) p = MvPolynomial.eval (Sum.elim
      (fun ij => A.val ij.1 ij.2) (fun ij => B.val ij.1 ij.2)) q) :
    p=q := by
  apply MvPolynomial.funext
  intro a
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => a (Sum.inl (i,j))
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => a (Sum.inr (i,j))
  obtain ⟨L,R,hA⟩ := exists_unitary_spectral_polar A
  obtain ⟨P,Q,hB⟩ := exists_unitary_spectral_polar B
  let x : Fin N → ℂ := fun i => (Real.sqrt
    ((Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues i):ℂ)
  let y : Fin N → ℂ := fun i => (Real.sqrt
    ((Matrix.posSemidef_self_mul_conjTranspose B).isHermitian.eigenvalues i):ℂ)
  change A = L.val*diagonal x*R.val at hA
  change B = P.val*diagonal y*Q.val at hB
  let J := Sum (Fin N) (Fin N)
  let AA : Matrix (Fin N) (Fin N) (MvPolynomial J ℂ) :=
    (L.val.map MvPolynomial.C)*diagonal (fun i => MvPolynomial.X (Sum.inl i))*(R.val.map MvPolynomial.C)
  let BB : Matrix (Fin N) (Fin N) (MvPolynomial J ℂ) :=
    (P.val.map MvPolynomial.C)*diagonal (fun i => MvPolynomial.X (Sum.inr i))*(Q.val.map MvPolynomial.C)
  let z := Sum.elim (fun ij : Fin N × Fin N => AA ij.1 ij.2) (fun ij : Fin N × Fin N => BB ij.1 ij.2)
  have hm (w : J → ℂ) (f : Fin N → J) (L R : UN N) :
      ((L.val.map MvPolynomial.C)*diagonal (fun i => MvPolynomial.X (f i))*(R.val.map MvPolynomial.C)).map
        (MvPolynomial.eval w) = L.val*diagonal (fun i => w (f i))*R.val := by
    rw [Matrix.map_mul,Matrix.map_mul]
    have hL : (L.val.map MvPolynomial.C).map (MvPolynomial.eval w)=L.val := by ext i j; simp
    have hR : (R.val.map MvPolynomial.C).map (MvPolynomial.eval w)=R.val := by ext i j; simp
    have hd : (diagonal fun i => MvPolynomial.X (f i) : Matrix (Fin N) (Fin N) (MvPolynomial J ℂ)).map
      (MvPolynomial.eval w)=diagonal (fun i => w (f i)) := by
      ext i j
      by_cases e:i=j <;> simp [Matrix.diagonal,e]
    rw [hL,hR,hd]
  have hEval (w : J → ℂ) (r : MvPolynomial (Sum (Fin N × Fin N) (Fin N × Fin N)) ℂ) :
      MvPolynomial.eval w (MvPolynomial.bind₁ z r) = MvPolynomial.eval
        (Sum.elim (fun ij => (L.val*diagonal (fun i => w (Sum.inl i))*R.val) ij.1 ij.2)
          (fun ij => (P.val*diagonal (fun i => w (Sum.inr i))*Q.val) ij.1 ij.2)) r := by
    change MvPolynomial.eval₂Hom (RingHom.id ℂ) w (MvPolynomial.bind₁ z r) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
    refine congrArg (fun f => MvPolynomial.eval₂Hom (RingHom.id ℂ) f r) ?_
    funext k
    cases k with
    | inl ij =>
      exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ij.1 ij.2)
        (hm w Sum.inl L R)
    | inr ij =>
      exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M ij.1 ij.2)
        (hm w Sum.inr P Q)
  have he : MvPolynomial.bind₁ z p = MvPolynomial.bind₁ z q := by
    apply MvPolynomial.funext_set (fun _ : J => {u : ℂ | ‖u‖=1})
      (fun _ => TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.infinite_unit_circle)
    intro w hw
    rw [hEval,hEval]
    let U : UN N := ⟨diagonal fun i => w (Sum.inl i),
       SUNSchurWeingarten.diagonal_unitary _ (fun i => hw (Sum.inl i) (Set.mem_univ _))⟩
    let V : UN N := ⟨diagonal fun i => w (Sum.inr i),
       SUNSchurWeingarten.diagonal_unitary _ (fun i => hw (Sum.inr i) (Set.mem_univ _))⟩
    exact h (L*U*R) (P*V*Q)
  have hh := congrArg (MvPolynomial.eval (Sum.elim x y)) he
  rw [hEval,hEval] at hh
  change MvPolynomial.eval (Sum.elim (fun ij => (L.val*diagonal x*R.val) ij.1 ij.2)
    (fun ij => (P.val*diagonal y*Q.val) ij.1 ij.2)) p =
    MvPolynomial.eval (Sum.elim (fun ij => (L.val*diagonal x*R.val) ij.1 ij.2)
    (fun ij => (P.val*diagonal y*Q.val) ij.1 ij.2)) q at hh
  rw [← hA,← hB] at hh
  have hf : (Sum.elim (fun ij => A ij.1 ij.2) (fun ij => B ij.1 ij.2))=a := by
    funext k; cases k <;> rfl
  rwa [hf] at hh


end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
