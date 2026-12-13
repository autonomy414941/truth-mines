-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Witt.Vec, Witt.Defs, Certificate.
module

public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TruthMines.Core.NumberTheory.ABC.Witt.Weight
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.TransferInstance

/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC.Witt

/-- Truncated Witt vectors of length `s`. -/
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R

namespace W

variable {p s : ℕ} {R S : Type*}

@[ext] theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

/-- Equivalence with the slots. -/
def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩

/-- Forgetful equivalence with Mathlib. -/
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩

variable [Fact p.Prime] [CommRing R] [CommRing S]

/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩

instance : CommRing (W p s R) := setup.val

/-- Ring equivalence with Mathlib. -/
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

/-- Quotient map from full Witt vectors. -/
def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)

@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl

theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)


/-- A constructor for homomorphisms out of `W`. -/
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]

/-- Apply a ring map slot-wise. -/
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; ext j; simp)

/-- Base slot as a ring homomorphism. -/
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)


/-- Teichmüller lift. -/
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)

/-- Lower bound for the index of the first nonzero slot. -/
def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0

@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]

@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl

theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl

@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp

@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl

end W
end TruthMines.Core.NumberTheory.ABC.Witt
end
end

/-!
# Witt variables, Witt jets

Scalar polynomials `WP σ s R` on `σ` many Witt variables of length `s`
are ordinary multivariate polynomials on the slots, indexed by
`σ × Fin s`. We evaluate with `waeval` at a tuple of Witt vectors,
and put the variables themselves together as `wx` to construct Witt
vectors of polynomials.

`Jet` encodes congruence of two such polynomials through a weight.
`invDeriv` is the corresponding invariant derivative. `wt`, `scaledWt`
and `energy` are weights on the slots. Sum with multiplicity on monomials
using `Finsupp.weight`, and express degree bounds with `Deg`, etc.

See §2, in particular "Witt polynomials and jets" and "Substitution
and translation".
-/

@[expose] public section
noncomputable section
namespace TruthMines.Core.NumberTheory.ABC.Witt
open MvPolynomial

/-- Scalar polynomial. -/
abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R

variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]

/-- Slot weight. -/
def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val

/-- Slot weight scaled by a factor depending on the variable. -/
def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i

/-- Slot energy. -/
def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i

/-- Evaluate at a tuple of Witt vectors. This also serves for substitutions. -/
def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2

/-- Witt variable. -/
def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)

/-- A degree bound on a Witt vector of polynomials. -/
def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p:ℝ)^j.val) (x.slot j)

/-- Lower bound on weights in a Witt vector of polynomials. -/
def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p:ℝ)^j.val) (x.slot j)

/-- Homogeneity of a Witt vector of polynomials. -/
def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p:ℝ)^j.val) (x.slot j)

/-- Each slot `j` has weight ≤ `jp^j`. This is the energy bound
if the variables are slots with `w = energy p`. -/
def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)

variable [Fact p.Prime]

/-- Translate by a tuple of Witt vectors. -/
def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i

/-- Congruence of Witt jets through weight `d`. -/
def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))

variable (p) in
/-- Formal translation with increment variables on the left. -/
def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)

variable (p) in
/-- Invariant derivative. -/
def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap

/-- Evaluate a Witt ring polynomial at the Witt variables (`wx`). -/
def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx

end TruthMines.Core.NumberTheory.ABC.Witt
end
end

/-!
# Polynomial certificate for probe matrices

Section 2, Finite obstruction, hypothesis (iii). This definition
captures the certificate condition for a particular prime, reduction and
target. The jet congruence here expresses equality between products for
different alternatives (equivalently, vanishing for probe differences).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC

open TruthMines.Core.NumberTheory.ABC.Witt MvPolynomial

/-- The probes admit a polynomial certificate for the given target.
Both degree and radius are in units of slot weight, and the
jet bound (radius) is inclusive. -/
def HasCert {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → W p s K)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix Col Row (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c', Jet (z i) radius
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c', Jet (z target) radius
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      ((1 : Matrix Col Col (WP σ s K)) c c'))

end TruthMines.Core.NumberTheory.ABC
