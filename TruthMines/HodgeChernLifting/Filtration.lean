module

public import TruthMines.HodgeChernLifting.Primary
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Chern classes in the filtered total complex

Record the holomorphic degree with X. Scalar cochains carry the
differential d₀ + X d₁. The filtration on cohomology is the image of
closed cochains divisible by a power of X. In particular the curvature
representative itself need not be divisible. In this convention we use
unnormalized power traces, which differ from the Chern character
components by invertible scalars over the complex numbers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open Polynomial TruthMines.Core.Geometry.Hodge.PolynomialCylinder

variable {S : Type*} [Ring S]

/-- The two differentials of the scalar double complex. The terms in a
polynomial carry their holomorphic degrees explicitly. -/
structure DoubleComplex (S : Type*) [Ring S] where
  d : S →+ S
  e : S →+ S
  vertical : ∀ z, d (d z) = 0
  horizontal : ∀ z, e (e z) = 0
  anticommuting : ∀ z, d (e z) + e (d z) = 0

namespace DoubleComplex

variable (M : DoubleComplex S)

def differential : S[X] →+ S[X] := pencil M.d M.e

theorem square (p : S[X]) : M.differential (M.differential p) = 0 := by
  have h₀ : coeffMap M.d (coeffMap M.d p) = 0 := by
    ext i; simp only [coeff_coeffMap, M.vertical, coeff_zero]
  have h₁ : coeffMap M.e (coeffMap M.e p) = 0 := by
    ext i; simp only [coeff_coeffMap, M.horizontal, coeff_zero]
  have h : coeffMap M.d (coeffMap M.e p) + coeffMap M.e (coeffMap M.d p) = 0 := by
    ext i; simp only [coeff_add, coeff_coeffMap, M.anticommuting, coeff_zero]
  unfold differential
  simp only [pencil_apply, map_add, coeffMap_X_mul, h₀, h₁, mul_zero, add_zero, zero_add]
  rw [← mul_add, add_comm, h, mul_zero]

abbrev cycles := M.differential.ker

def intoCycles : S[X] →+ M.cycles where
  toFun z := ⟨M.differential z, M.square z⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' z w := Subtype.ext (map_add _ z w)

def boundaries : AddSubgroup M.cycles := M.intoCycles.range

/-- Total cohomology as closed cochains modulo exact ones. -/
abbrev cohomology := M.cycles ⧸ M.boundaries

def classOf (z : S[X]) (h : M.differential z = 0) : M.cohomology :=
  QuotientAddGroup.mk (⟨z,h⟩ : M.cycles)

/-- The image on total cohomology of the subcomplex in columns ≥ p. -/
def filtration (p : ℕ) : Set M.cohomology :=
  { c | ∃ (z : S[X]) (h : M.differential z = 0), X^p ∣ z ∧ M.classOf z h = c }

/-- A test which kills both differentials is independent of the chosen
representative. Its polynomial retains the cohomological filtration. -/
theorem integrate_filtered {A : Type*} [Ring A] (l : S →+ A)
    (hd : ∀ z, l (M.d z) = 0) (he : ∀ z, l (M.e z) = 0)
    {z : S[X]} {p : ℕ} (hz : M.differential z = 0)
    (h : M.classOf z hz ∈ M.filtration p) :
    X^p ∣ coeffMap l z := by
  obtain ⟨w,hw,hdv,heq⟩ := h
  obtain ⟨r,hr'⟩ := AddMonoidHom.mem_range.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp heq.symm)
  have hr : M.differential r = z - w := congrArg Subtype.val hr'
  have vanish : coeffMap l (M.differential r) = 0 := by
    have hd' : coeffMap l (coeffMap M.d r) = 0 := by ext i; simp [hd]
    have he' : coeffMap l (coeffMap M.e r) = 0 := by ext i; simp [he]
    rw [differential, pencil_apply, map_add, coeffMap_X_mul, hd', he', mul_zero, zero_add]
  rw [hr,map_sub,sub_eq_zero] at vanish
  rw [vanish]
  exact X_pow_dvd_iff.mpr fun i hi => by
    rw [coeff_coeffMap, X_pow_dvd_iff.mp hdv i hi, map_zero]

end DoubleComplex

variable {A R U W ι : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} {P : Ambient C R} {τ : R →ₗ[A] A} {b : R}

/-- A cochain trace before integration, a closed test functional, and
their compatibility with the scalar trace of a connection. -/
structure Period (L : Connection P τ b) (S : Type*) [Ring S] where
  forms : DoubleComplex S
  tr : R →+ S
  eval : S →+ A
  vertical : ∀ z, tr (P.D z) = forms.d (tr z)
  horizontal : ∀ z, tr (L.e z) = forms.e (tr z)
  stokes_d : ∀ z, eval (forms.d z) = 0
  stokes_e : ∀ z, eval (forms.e z) = 0
  scalar : ∀ z, eval (tr z) = τ z

namespace Period

variable {L : Connection P τ b} (Q : Period L S)

private theorem intertwine (p : R[X]) :
    Q.forms.differential (coeffMap Q.tr p) =
      coeffMap Q.tr (pencil P.D.toAddMonoidHom L.e.toAddMonoidHom p) := by
  unfold DoubleComplex.differential
  rw [pencil_apply, pencil_apply, map_add, coeffMap_X_mul]
  congr 1
  · ext i; simp only [coeff_coeffMap, LinearMap.toAddMonoidHom_coe, Q.vertical]
  · congr 1
    ext i; simp only [coeff_coeffMap, LinearMap.toAddMonoidHom_coe, Q.horizontal]

/-- Unnormalized Chern representative of positive index j+1. -/
def powerTrace (j : ℕ) : S[X] := coeffMap Q.tr (total (P.two C.f) b L.c ^ (j+1))

theorem closed (j : ℕ) : Q.forms.differential (Q.powerTrace j) = 0 := by
  unfold powerTrace
  rw [Q.intertwine]
  suffices h : pencil P.D.toAddMonoidHom L.e.toAddMonoidHom
      (total (P.two C.f) b L.c ^ (j+1)) = 0 by rw [h,map_zero]
  induction j with
  | zero => rw [pow_one]; exact L.curved.bianchi
  | succ j ih =>
    rw [pow_succ _ (j+1), L.curved.leibniz, L.curved.bianchi, ih, mul_zero, zero_mul, add_zero]

def chernClass (j : ℕ) : Q.forms.cohomology :=
  Q.forms.classOf (Q.powerTrace j) (Q.closed j)

/-- Membership in F^(j+1) suffices, even when the original trace form
has components below that filtration step. -/
theorem hodge_of_filtered {j : ℕ}
    (h : Q.chernClass j ∈ Q.forms.filtration (j+1)) : L.hodge j := by
  apply L.hodge_of_divides
  have e : coeffMap τ.toAddMonoidHom (total (P.two C.f) b L.c ^ (j+1)) =
      coeffMap Q.eval (Q.powerTrace j) := by
    ext i
    simp only [powerTrace, coeff_coeffMap, Q.scalar, LinearMap.toAddMonoidHom_coe]
  rw [e]
  exact Q.forms.integrate_filtered Q.eval Q.stokes_d Q.stokes_e (Q.closed j) h

end Period
end TruthMines.HodgeChernLifting
