module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Quotients
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# The generalized semiregularity map in cohomology

We use the quotient of homogeneous cycles by homogeneous boundaries.
The source is H²(A/I), the target H^{2k+2} of the truncated cyclic
complex. Over a field of characteristic zero the formula and normalization are those of Definition 2.5 of
Bandiera, Lepri and Manetti.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open DirectSum

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] {P : Pair K R}

namespace QuotientData

section Graded

variable {V : Type*} [AddCommGroup V] [Module K V]
  {G : ℤ → Submodule K V} [Decomposition G] {d : V →ₗ[K] V} (Q : QuotientData G d)

/-- Representatives of cycles in degree n of the quotient by Q.N. -/
def cycles (n : ℤ) : Submodule K V := G n ⊓ Q.N.comap d

/-- The subspace of representatives of boundaries. -/
def coboundaries (n : ℤ) : Submodule K V := Q.N ⊔ (G (n-1)).map d

/-- The ordinary cohomology of the quotient complex, computed using
representatives in the original graded algebra. -/
abbrev H (n : ℤ) := Q.cycles n ⧸ (Q.coboundaries n).comap (Q.cycles n).subtype

/-- Take the class of a cycle. -/
def toH (n : ℤ) : Q.cycles n →ₗ[K] Q.H n :=
  ((Q.coboundaries n).comap (Q.cycles n).subtype).mkQ

theorem toH_eq_zero (n : ℤ) (z : Q.cycles n) :
    Q.toH n z = 0 ↔ ∃ u ∈ G (n-1), z.val - d u ∈ Q.N := by
  rw [toH, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change z.val ∈ Q.N ⊔ (G (n-1)).map d ↔ _
  constructor
  · intro h
    obtain ⟨v,hv,_,⟨u,hu,he⟩,hh⟩ := Submodule.mem_sup.mp h
    exact ⟨u,hu,by rw [← hh, he, add_sub_cancel_right]; exact hv⟩
  · rintro ⟨u,hu,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,⟨u,hu,rfl⟩,sub_add_cancel _ _⟩

end Graded

variable (Q : QuotientData P.degree P.D)

theorem class_zero_of_mem {n : ℤ} {z : Q.cycles (n+1)}
    (hz : z.val ∈ Q.N ⊔ LinearMap.range P.D) : Q.toH (n+1) z = 0 := by
  obtain ⟨v,hv,_,⟨u,rfl⟩,he⟩ := Submodule.mem_sup.mp hz
  apply (Q.toH_eq_zero _ z).mpr
  rw [add_sub_cancel_right]
  refine ⟨GradedAlgebra.proj P.degree n u, (decompose P.degree u n).property,?_⟩
  have h : GradedAlgebra.proj P.degree (n+1) (v + P.D u) = z.val := by
    rw [he, GradedAlgebra.proj_apply, decompose_of_mem_same _ z.property.1]
  rw [map_add] at h
  rw [P.diff_proj, ← h, add_sub_cancel_right]
  exact Q.graded _ v hv

end QuotientData

variable (P : Pair K R)

/-- Multiplication by the k-th curvature power on representatives. -/
def powerOnCycles (k : ℕ) :
    P.lieQuotient.cycles 2 →ₗ[K] (P.cyclicQuotient k).cycles (2*(k:ℤ)+2) :=
  ((LinearMap.mulLeft K (P.F^k)).comp (P.lieQuotient.cycles 2).subtype).codRestrict _ (by
    intro z
    refine ⟨SetLike.mul_mem_graded (P.curve_power k) z.property.1,?_⟩
    change P.D (P.F ^ k * z.val) ∈ P.truncation k
    rw [P.diff_curve_mul]
    exact P.curve_mul_mem z.property.2 k)

theorem power_exact (k : ℕ) (z : P.lieQuotient.cycles 2)
    (hz : z.val ∈ P.lieQuotient.coboundaries 2) :
    (P.powerOnCycles k z).val ∈ (P.cyclicQuotient k).coboundaries (2*(k:ℤ)+2) := by
  obtain ⟨v,hv,_,⟨u,hu,rfl⟩,he⟩ := Submodule.mem_sup.mp hz
  change P.F ^ k * z.val ∈ _
  rw [← he, mul_add, ← P.diff_curve_mul]
  refine Submodule.add_mem_sup (P.curve_mul_mem hv k) ⟨P.F ^ k * u,?_,rfl⟩
  rw [show 2*(k:ℤ)+2-1 = 2*k+(2-1) by ring]
  exact SetLike.mul_mem_graded (P.curve_power k) hu

/-- The k-th semiregularity map of the curved DG-pair. -/
def sigma [CharZero K] (k : ℕ) :
    P.lieQuotient.H 2 →ₗ[K] (P.cyclicQuotient k).H (2*(k:ℤ)+2) :=
  (k.factorial : K)⁻¹ • Submodule.mapQ
    ((P.lieQuotient.coboundaries 2).comap (P.lieQuotient.cycles 2).subtype)
    (((P.cyclicQuotient k).coboundaries (2*(k:ℤ)+2)).comap
      ((P.cyclicQuotient k).cycles (2*(k:ℤ)+2)).subtype) (P.powerOnCycles k)
    (fun z hz => P.power_exact k z hz)

theorem sigma_apply [CharZero K] (k : ℕ) (z : P.lieQuotient.cycles 2) :
    P.sigma k (P.lieQuotient.toH 2 z) =
      (k.factorial : K)⁻¹ • (P.cyclicQuotient k).toH _ (P.powerOnCycles k z) := rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
