module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Detectable locally by bounded surfaces with unbounded global test degree

Smooth fourfolds of type (4,b) in projective six-space. The residue
characteristics, compatible coefficient jets and local degree bound
precede the unrestricted global degree and precision. The local and
global tests use actual geometric surfaces and cohomological pullbacks.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateFixedFibers

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev V := Option (Fin 6)
abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Integers (K : Type) [Field K] [CharZero K] := integralClosure ℤ K

structure Data (R : Type) [CommRing R] where
  quartic : MvPolynomial (Fin 6) R
  cover : MvPolynomial V R

def transport {R A : Type} [CommRing R] [CommRing A] (h : R →+* A) (u : Data R) :
    Data A := ⟨MvPolynomial.map h u.quartic, MvPolynomial.map h u.cover⟩

variable {K : Type} [Field K] (u : Data K)

def cone : MvPolynomial V K := MvPolynomial.rename some u.quartic

def Regular (b : ℕ) : Prop :=
  u.quartic.IsHomogeneous 4 ∧ u.cover.IsHomogeneous b ∧
  MvPolynomial.eval (fun i : V => if i = none then 1 else 0) u.cover = 1 ∧
  (∀ x : Fin 6 → AlgebraicClosure K, x ≠ 0 →
    MvPolynomial.aeval x u.quartic = 0 →
    ∃ i, MvPolynomial.aeval x (MvPolynomial.pderiv i u.quartic) ≠ 0) ∧
  ∀ x : V → AlgebraicClosure K, x ≠ 0 →
    MvPolynomial.aeval x (cone u) = 0 → MvPolynomial.aeval x u.cover = 0 →
    ∀ a c : AlgebraicClosure K,
      (∀ i, a * MvPolynomial.aeval x (MvPolynomial.pderiv i (cone u)) +
        c * MvPolynomial.aeval x (MvPolynomial.pderiv i u.cover) = 0) →
        a = 0 ∧ c = 0

def ideal : (ProjectiveSpace.scheme V K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K V) (cone u) ⊔
     Proj.basicOpen (ProjectiveSpace.homogeneous K V) u.cover).compl

abbrev fourfold := (ideal u).subschemeι ≫ ProjectiveSpace.projection V K
abbrev geom := geometricScheme K (AlgebraicClosure K) (fourfold u)

abbrev ambient : geom u ⟶ ProjectiveSpace.scheme V K :=
  Limits.pullback.fst (fourfold u) (fieldSpecMap K (AlgebraicClosure K)) ≫
    (ideal u).subschemeι

/-- Bound on the geometric degree by all proper intersections with two
equal-degree hypersurfaces. Nat.card gives zero on infinite supports. -/
def Small {S : Scheme.{0}} (i : S ⟶ geom u) (D : ℕ) : Prop :=
  ∀ e : ℕ, 0 < e → ∀ f g : MvPolynomial V K,
    f.IsHomogeneous e → g.IsHomogeneous e →
    Nat.card {x : S // (i ≫ ambient u) x ∉
      (Proj.basicOpen (ProjectiveSpace.homogeneous K V) f ⊔
       Proj.basicOpen (ProjectiveSpace.homogeneous K V) g)} ≤ D * e * e

variable [PerfectField K]

abbrev fixed (l : ℕ) [Fact l.Prime] [NeZero (l : AlgebraicClosure K)]
    (H : Subgroup (Gal K)) (c : ℕ) :=
  Representation.invariants
    ((twistedGeometricCohomology K (AlgebraicClosure K) (fourfold u) l (2*c)
      (c : ℤ)).comp H.subtype)

def Tested (d : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] [NeZero (l : AlgebraicClosure K)],
    ∀ H : Subgroup (Gal K), H.FiniteIndex →
      Module.finrank ℚ_[l] (fixed u l H 2) = d ∧
      ∀ c : ℕ, ∀ x ∈ fixed u l H c, x ≠ 0 →
        ∃ (S : Scheme.{0}) (i : S ⟶ geom u),
          IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = c ∧
            cohomPullback ℚ_[l] i (2*c) x ≠ 0

def BoundedTest (l D : ℕ) [Fact l.Prime] [NeZero (l : AlgebraicClosure K)] : Prop :=
  ∀ x ∈ fixed u l ⊤ 2, x ≠ 0 →
    ∃ (S : Scheme.{0}) (i : S ⟶ geom u),
      IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = 2 ∧
        Small u i D ∧ cohomPullback ℚ_[l] i 4 x ≠ 0

structure Mark where
  p : ℕ
  prime : p.Prime
  jets : ℕ → Data ℤ

instance (v : Mark) : Fact v.p.Prime := ⟨v.prime⟩

def Mark.residue (v : Mark) : Data (ZMod v.p) :=
  transport (Int.castRingHom (ZMod v.p)) (v.jets 0)

def Mark.Good (v : Mark) (b C : ℕ) : Prop :=
  (∀ m n : ℕ, m ≤ n →
     transport (Int.castRingHom (ZMod (v.p^(m+1)))) (v.jets m) =
     transport (Int.castRingHom (ZMod (v.p^(m+1)))) (v.jets n)) ∧
  Regular v.residue b ∧ Tested v.residue 4 ∧
    ∀ (l : ℕ) [Fact l.Prime] [NeZero (l : AlgebraicClosure (ZMod v.p))],
      BoundedTest v.residue l C

section Arithmetic

variable [CharZero K]

def Match (v : Mark) (a : ℕ) (w : Data (Integers K))
    (r : Integers K →+* ZMod v.p) : Prop :=
  Function.Surjective r ∧ (v.p : Integers K) ∉ RingHom.ker r ^ 2 ∧
  transport r w = v.residue ∧
  let j := transport (Int.castRingHom (Integers K)) (v.jets a)
  (∀ e, (w.quartic - j.quartic).coeff e ∈ RingHom.ker r ^ (a+1)) ∧
  (∀ e, (w.cover - j.cover).coeff e ∈ RingHom.ker r ^ (a+1))

def Frobenius (v : Mark) (r : Integers K →+* ZMod v.p) (σ : Gal K) : Prop :=
  ∃ P : Ideal (Integers (AlgebraicClosure K)), P.IsMaximal ∧
    (∀ x : Integers K, r x = 0 ↔ ∃ z : Integers (AlgebraicClosure K),
      (z : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) (x : K) ∧ z ∈ P) ∧
    ∀ x : Integers (AlgebraicClosure K), ∃ y : Integers (AlgebraicClosure K),
      (y : AlgebraicClosure K) = σ (x : AlgebraicClosure K) ∧ y - x ^ v.p ∈ P

variable {m : ℕ}

def TwoPlaces (v : Fin m → Mark) (σ : Fin m → Gal K) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], ∀ i j, i ≠ j → l ≠ (v i).p → l ≠ (v j).p →
    ∀ s t : ℕ, 0 < s → 0 < t →
      let A := fixed u l (Subgroup.closure ({σ i ^ s} : Set (Gal K))) 2
      let B := fixed u l (Subgroup.closure ({σ j ^ t} : Set (Gal K))) 2
      Module.finrank ℚ_[l] A = 4 ∧ Module.finrank ℚ_[l] B = 4 ∧
        A ⊓ B = fixed u l ⊤ 2

def Example (v : Fin m → Mark) (b D a : ℕ) (w : Data (Integers K)) : Prop :=
  let y := transport (Integers K).val w
  Regular y b ∧ Tested y 2 ∧ (∀ (l : ℕ) [Fact l.Prime], ¬ BoundedTest y l D) ∧
    ∃ (r : ∀ i, Integers K →+* ZMod (v i).p) (σ : Fin m → Gal K),
      (∀ i, Match (v i) a w (r i) ∧ Frobenius (v i) (r i) (σ i)) ∧ TwoPlaces y v σ

end Arithmetic

/-- Any prescribed number of fixed good reductions, arbitrarily large
residue characteristics, every precision, no bound on global surface degree.
The number field may depend on the degree threshold and precision. -/
def Claim.fixedFibers : Prop :=
  ∀ b m B : ℕ, 3 ≤ b → 3 ≤ m →
    ∃ (v : Fin m → Mark) (C : ℕ),
      Function.Injective (fun i => (v i).p) ∧
      (∀ i, B < (v i).p ∧ (v i).Good b C) ∧
      ∀ D a : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
        (w : Data (Integers L)), Example v b D a w

end TruthMines.Results.TateFixedFibers
