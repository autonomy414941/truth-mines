module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Artinian.Module

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- The ordinary derived tensor product of three modules is computed by
tensoring two projective resolutions and the third module in degree zero.
Here we use the native tensor totalization of the resolutions, followed
degreewise by the actual module tensor functor. -/
def tripleTensor (R : Type) [CommRing R] {A B : ModuleCat R}
    (P : ProjectiveResolution A) (Q : ProjectiveResolution B)
    (C : ModuleCat R) : ChainComplex (ModuleCat R) ℕ :=
  (((tensoringRight (ModuleCat R)).obj C).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (HomologicalComplex.tensorObj P.complex Q.complex)

/-- Gerko's Definition 4.1 for three modules: the actual derived product
has nonzero homology in degree zero and zero homology in every other degree.
The witness resolutions are genuine native projective resolutions. -/
def weaklyTorIndependent (R : Type) [CommRing R] (A B C : ModuleCat R) : Prop :=
  ∃ (P : ProjectiveResolution A) (Q : ProjectiveResolution B),
    ¬ IsZero ((tripleTensor R P Q C).homology 0) ∧
    ∀ n : ℕ, IsZero ((tripleTensor R P Q C).homology (n+1))

/-- Negative answer to Gerko's Remark 4.4 for finite modules over an
Artinian local ring. Even with cube-zero maximal ideal and all three
modules non-free, weak independence does not imply strong independence:
one pair has nonzero ordinary Tor in every positive degree. -/
def Claim.counterexample : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsArtinianRing R),
    (IsLocalRing.maximalIdeal R)^3 = ⊥ ∧
    ∃ A B C : ModuleCat R,
      Module.Finite R A ∧ Module.Finite R B ∧ Module.Finite R C ∧
      ¬ Module.Free R A ∧ ¬ Module.Free R B ∧ ¬ Module.Free R C ∧
      weaklyTorIndependent R A B C ∧
      ∀ n : ℕ, ¬ IsZero (((CategoryTheory.Tor (ModuleCat R) (n+1)).obj B).obj A)

end TruthMines.Results.GerkoWeakTorIndependence
