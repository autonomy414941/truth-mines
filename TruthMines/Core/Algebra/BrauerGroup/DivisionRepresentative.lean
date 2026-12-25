/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.SplittingDegree
public import TruthMines.Core.Algebra.BrauerGroup.SplittingClass
public import TruthMines.Core.Algebra.BrauerGroup.MaximalFieldSplitting
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Actual central division representatives and splitting degree divisibility

Artin–Wedderburn applied to a native central simple representative
gives a genuine central division representative of its Brauer
class. Its degree divides the degree of every finite splitting
field, not only Galois or separable splitting fields.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable (K D : Type u) [Field K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- The native central simple algebra of a central division algebra. -/
def divisionCSA : CSA.{u,u} K where
  toAlgCat := AlgCat.of K D
  isCentral := inferInstance
  isSimple := inferInstance
  fin_dim := inferInstance

variable {K D}

/-- The actual Artin–Wedderburn matrix decomposition has a central
division coefficient algebra, since the ambient algebra is central. -/
theorem exists_centralDivisionMatrixDecomposition (A : CSA.{u,u} K) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D)
      (_ : FiniteDimensional K D) (_ : Algebra.IsCentral K D),
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n,hn,D,hD,hAlg,hFin,⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  let : DivisionRing D := hD
  let : Algebra K D := hAlg
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) :=
    Algebra.IsCentral.of_algEquiv K A _ e
  let : Algebra.IsCentral K D := by
    constructor
    intro z hz
    have h : Matrix.scalarAlgHom (Fin n) K z ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact ⟨z,hz,rfl⟩
    obtain ⟨k,hk⟩ := Algebra.IsCentral.out h
    have hh := congrArg (fun X : Matrix (Fin n) (Fin n) D => X 0 0) hk
    exact ⟨k,by simpa [Matrix.algebraMap_eq_diagonal,Matrix.scalar_apply] using hh⟩
  exact ⟨n,hn,D,hD,hAlg,hFin,inferInstance,⟨e⟩⟩

/-- A genuine matrix algebra over a central division algebra
represents that division algebra's native Brauer class. -/
theorem brauerClass_eq_divisionCSA_of_matrixEquiv (A : CSA.{u,u} K)
    {n : ℕ} (hn : n ≠ 0) (e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D) :
    (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) = Quotient.mk _ (divisionCSA K D) := by
  apply Quotient.sound
  let e₀ : Matrix (Fin 1) (Fin 1) A ≃ₐ[K] A := by
    convert (Matrix.uniqueAlgEquiv (m := Fin 1) (R := K) (A := A)) using 1 <;>
      congr <;> apply Subsingleton.elim
  exact ⟨1,n,one_ne_zero,hn,⟨e₀.trans e⟩⟩

/-- Every actual Brauer class has a central division representative,
using the native Artin–Wedderburn theorem. -/
theorem exists_centralDivisionRepresentative (x : _root_.BrauerGroup.{u,u} K) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (_ : FiniteDimensional K D)
      (_ : Algebra.IsCentral K D), x = Quotient.mk _ (divisionCSA K D) := by
  classical
  obtain ⟨A,hA⟩ := Quotient.exists_rep x
  obtain ⟨n,hn,D,hD,hAlg,hFin,hCent,⟨e⟩⟩ := exists_centralDivisionMatrixDecomposition A
  let : DivisionRing D := hD
  let : Algebra K D := hAlg
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K D := hCent
  exact ⟨D,hD,hAlg,hFin,hCent,hA.symm.trans
    (brauerClass_eq_divisionCSA_of_matrixEquiv A hn.out e)⟩

/-- The degree of an actual central division representative divides
every finite splitting field degree. -/
theorem divisionDegree_dvd_of_split {L : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] {d : ℕ} (hdim : Module.finrank K D = d^2)
    (hx : brauerBaseChange (K := K) (L := L)
      (Quotient.mk _ (divisionCSA K D)) = 1) :
    d ∣ Module.finrank K L := by
  obtain ⟨n,hn,⟨e⟩⟩ := (brauerBaseChange_eq_one_iff_split (divisionCSA K D)).1 hx
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at h
  have he : d = n := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change d^2 = n^2
    rw [← hdim,pow_two]
    exact h
  subst n
  exact splittingField_degree_dvd (K := K) (L := L) (D := D) hn e

end TruthMines.Core.Algebra.BrauerGroup
