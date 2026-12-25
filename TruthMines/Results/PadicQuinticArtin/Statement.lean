module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Statements for Artin's Conjecture for Quintic Forms in `N ≥ 26` Variables over `ℚ₇`

Defines coordinate pullback (`pullbackCols`), coordinate-hyperplane restriction (`dropCoord`),
canonical 4-vertex tournament shapes (`CanonicalShape`, `HasCanonicalTournamentShape`), and the
exact finite-field certificate predicate `QuinaryCanonicalFaceObstruction7`, together with the
closed reduction claim `Claim.padic_quintic_artin_seven_of_certificate`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PadicQuinticArtin

open Finset MvPolynomial

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Pullback of an `N`-variable polynomial along `K` column vectors `z : Fin K → Fin N → R`. -/
noncomputable def pullbackCols {R : Type*} [CommRing R] {N K : ℕ} (z : Fin K → Fin N → R)
    (P : MvPolynomial (Fin N) R) : MvPolynomial (Fin K) R :=
  eval₂ C (fun i : Fin N => ∑ j : Fin K, C (z j i) * X j) P

/-- Restriction of a `(K + 1)`-variable polynomial over `𝔽₇` to the coordinate hyperplane `x_r = 0`. -/
noncomputable def dropCoord {K : ℕ} (r : Fin (K + 1))
    (P : MvPolynomial (Fin (K + 1)) (ZMod 7)) : MvPolynomial (Fin K) (ZMod 7) :=
  pullbackCols (fun j : Fin K => Pi.single (r.succAbove j) 1) P

/-- The four canonical 4-vertex tournament shapes `g₁, g₂, g₃, g₄` matching `shape_edges(1..4)` in
`certificates/quintic-artin-p7/verify.cpp`. -/
def CanonicalShape (s : Fin 4) (i j : Fin 4) : Bool :=
  match s.val with
  | 0 => decide ((i.val, j.val) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
  | 1 => decide ((i.val, j.val) ∈ [(0, 1), (2, 0), (0, 3), (1, 2), (1, 3), (2, 3)])
  | 2 => decide ((i.val, j.val) ∈ [(0, 1), (0, 2), (3, 0), (1, 2), (1, 3), (2, 3)])
  | _ => decide ((i.val, j.val) ∈ [(1, 0), (0, 2), (3, 0), (1, 2), (1, 3), (2, 3)])

/-- Exact 4-variable canonical tournament quintic predicate matching `verify.cpp` Stages 1–2:
homogeneous of degree `5`, nonsingular-zero-free over `𝔽₇`, coordinate degrees `≤ 3`, and
non-zero binary edge coefficients oriented according to `CanonicalShape s`. -/
def HasCanonicalTournamentShape (s : Fin 4) (g : MvPolynomial (Fin 4) (ZMod 7)) : Prop :=
  g.IsHomogeneous 5 ∧
  (∀ x : Fin 4 → ZMod 7, eval x g = 0 → ∀ i : Fin 4, eval x (pderiv i g) = 0) ∧
  (∀ m ∈ g.support, ∀ i : Fin 4, m i ≤ 3) ∧
  (∀ i j : Fin 4, i ≠ j →
    if CanonicalShape s i j then
      g.coeff (Finsupp.single i 3 + Finsupp.single j 2) ≠ 0 ∧
        g.coeff (Finsupp.single i 2 + Finsupp.single j 3) = 0
    else
      g.coeff (Finsupp.single i 3 + Finsupp.single j 2) = 0 ∧
        g.coeff (Finsupp.single i 2 + Finsupp.single j 3) ≠ 0)

/-- Exact finite-field certificate verified by `certificates/quintic-artin-p7/verify.cpp`. -/
def QuinaryCanonicalFaceObstruction7 : Prop :=
  ∀ G : MvPolynomial (Fin 5) (ZMod 7),
    G.IsHomogeneous 5 →
    (∀ x : Fin 5 → ZMod 7, eval x G = 0 → ∀ i : Fin 5, eval x (pderiv i G) = 0) →
    ¬ (∀ r : Fin 5, ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4),
        HasCanonicalTournamentShape s (rename σ (dropCoord r G)))

/-! ## Claims -/

/-- **Artin's Conjecture for Quintic Forms in `N ≥ 26` Variables over `ℚ₇`** (reduced to the
finite-field certificate `QuinaryCanonicalFaceObstruction7` checked by
`certificates/quintic-artin-p7`):
Every homogeneous quintic form `F : MvPolynomial (Fin N) ℚ_[7]` in `N ≥ 26` variables admits a
nontrivial `ℚ₇`-rational zero. -/
def Claim.padic_quintic_artin_seven_of_certificate : Prop :=
  QuinaryCanonicalFaceObstruction7 →
    ∀ {N : ℕ}, 26 ≤ N → ∀ (F : MvPolynomial (Fin N) ℚ_[7]), F.IsHomogeneous 5 →
      ∃ x : Fin N → ℚ_[7], x ≠ 0 ∧ eval x F = 0

end TruthMines.Results.PadicQuinticArtin
