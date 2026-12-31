module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card

/-!
# One exceptional integer for lifting geometric cycles of growing degree

The equations are over algebraic integers, hence defined over the ring of
integers of some number field. A specialization is obtained by contracting
the geometric homogeneous ideal to algebraic integers and reducing. Equality
of the radical and equality of degrees encode specialization with exactly
one geometric component of multiplicity one. Embedded components are allowed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TateLiftingDegree

abbrev Qbar := AlgebraicClosure ℚ
abbrev O := integralClosure ℤ Qbar
abbrev V (N : ℕ) := Fin (N + 1)
abbrev Pol (N : ℕ) (R : Type) [CommRing R] := MvPolynomial (V N) R

variable {N : ℕ} {F : Type} [Field F]

def InCone (I : Ideal (Pol N F)) (x : V N → F) : Prop :=
  ∀ f ∈ I, MvPolynomial.eval x f = 0

def LinearForm (u x : V N → F) : F := ∑ i, u i * x i

/-- Cardinality in the indicated affine chart. An infinite set contributes zero. -/
def sectionSize (I : Ideal (Pol N F)) (s : ℕ)
    (u : V N → F) (L : Fin s → V N → F) : ℕ :=
  Nat.card {x : V N → F // InCone I x ∧ LinearForm u x = 1 ∧
    ∀ j, LinearForm (L j) x = 0}

/-- Over an algebraically closed field, the first number of linear cuts
for which a nonempty finite section exists is the projective dimension.
The maximum size at this first number is the geometric degree. -/
def IntegralCycle (I : Ideal (Pol N F)) (s d : ℕ) : Prop :=
  I.IsPrime ∧ (∀ x, InCone I x → ∀ t : F, InCone I (fun j => t * x j)) ∧
  0 < d ∧
  (∀ c : ℕ, c < s → ∀ u L, sectionSize I c u L = 0) ∧
  (∀ u L, sectionSize I s u L ≤ d) ∧ (∃ u L, sectionSize I s u L = d)

def onModel (A : Finset (Pol N O)) (r : O →+* F) (I : Ideal (Pol N F)) : Prop :=
  ∀ f ∈ A, MvPolynomial.map r f ∈ I

def reduction (r : O →+* F) (I : Ideal (Pol N Qbar)) : Ideal (Pol N F) :=
  Ideal.map (MvPolynomial.map r)
    (Ideal.comap (MvPolynomial.map O.val) I)

def Lifts (A : Finset (Pol N O)) (s D : ℕ) (r : O →+* F) : Prop :=
  ∀ (d : ℕ) (J : Ideal (Pol N F)), d ≤ D → IntegralCycle J s d → onModel A r J →
    ∃ I : Ideal (Pol N Qbar), IntegralCycle I s d ∧ onModel A O.val I ∧
      (reduction r I).radical = J

/-- The weighted total cost of exceptional primes has logarithm of order
at most D^(s+1) log(2D). All residue maps at the remaining primes work. -/
def Claim.oneReduction : Prop :=
  ∀ (N s : ℕ) (A : Finset (Pol N O)), s < N →
    (∀ f ∈ A, ∃ d : ℕ, f.IsHomogeneous d) →
    ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, 0 < D →
      ∃ B : ℕ, 0 < B ∧ B ≤ 2 ^ ((2 * D) ^ (C * D ^ (s+1))) ∧
        ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ B →
          ∀ r : O →+* AlgebraicClosure (ZMod p), Function.Surjective r →
            Lifts A s D r

end TruthMines.Results.TateLiftingDegree
