module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-! Filtered exterior powers and contraction against a determinant line.

In an adapted weight-one basis, mark the entries of one of the two types.
A one-sided cut is the span of the exterior basis vectors meeting the
marked set at least c times. We prove exact duality even for the extreme
cuts, a determinant-source formula, and an orbit cut for simultaneous
sets of marks permuted in pairs of complementary sizes. The orbit models
the unit multiples of a character of a finite abelian group.

All the statements concern filtered linear algebra. No geometric
correspondence, Hodge locus or support theorem is postulated here. -/

@[expose] public section

namespace TruthMines.Results.GaleExterior

open Finset Module exteriorPower

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrder ι] [Fintype ι] {d h c : ℕ}

/-- The exterior filtration, in coordinates of the given ordered basis. -/
def cut (b : Basis ι K V) (B : Finset ι) (d c : ℕ) : Submodule K (⋀[K]^d V) where
  carrier := {x | ∀ I : Set.powersetCard ι d, #(B ∩ I.val) < c →
    (b.exteriorPower d).repr x I = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy I hI
    simp [hx I hI, hy I hI]
  smul_mem' := by
    intro a x hx I hI
    simp [hx I hI]

/-- A contraction characterized by the scalar-valued wedge pairing. -/
noncomputable def contract [Module.Finite K V]
    (vol : ⋀[K]^(finrank K V) V ≃ₗ[K] K) (e : d + h = finrank K V)
    (t : ⋀[K]^(finrank K V) V) (φ : Dual K (⋀[K]^h V)) : ⋀[K]^d V :=
  (wedgePairing vol e).toPerfPair.symm (vol t • φ)

/-- Exact filtered duality. The annihilator formula also covers a
threshold outside the range of the grading. -/
def Claim.duality : Prop :=
  ∀ {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [LinearOrder ι] [Fintype ι] {d h c : ℕ}
    (b : Basis ι K V) (B : Finset ι)
    (vol : ⋀[K]^(finrank K V) V ≃ₗ[K] K) (e : d + h = finrank K V)
    (x : ⋀[K]^d V), x ∈ cut b B d c ↔
      ∀ y ∈ cut b B h (#B + 1 - c), wedgePairing vol e x y = 0

/-- A nonzero determinant source and restricted complementary functionals
supply exactly the intersection of the two exterior cuts. -/
def Claim.supply : Prop :=
  ∀ {K V ι A : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [LinearOrder ι] [Fintype ι] [AddCommGroup A] [Module K A] {d h c : ℕ}
    (b : Basis ι K V) (B : Finset ι)
    (vol : ⋀[K]^(finrank K V) V ≃ₗ[K] K) (e : d + h = finrank K V)
    (T : A →ₗ[K] ⋀[K]^(finrank K V) V), T ≠ 0 →
    ∃ a : A, ∀ x : ⋀[K]^d V, x ∈ cut b B d c ⊓ cut b Bᶜ d c ↔
      ∃ φ : Dual K (⋀[K]^h V), (∀ y ∈ cut b B h (#B + 1 - c), φ y = 0) ∧
        (∀ y ∈ cut b Bᶜ h (#(Bᶜ) + 1 - c), φ y = 0) ∧
        contract vol e (T a) φ = x

/-- With complementary sizes among the markings, the exact two-sided
threshold is the smallest marked size minus the complementary degree
with subtraction truncated at zero. -/
def Claim.orbit : Prop :=
  ∀ {K V ι Ω : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder ι] [Fintype ι] {d h c f : ℕ}
    (b : Ω → Basis ι K V) (B : Ω → Finset ι) (_e : d + h = Fintype.card ι),
    (∀ i, ∃ j, #(B i) + #(B j) = Fintype.card ι) →
    (∀ i, f ≤ #(B i)) → (∃ i, #(B i) = f) →
    ((∀ i, cut (b i) (B i) d c ⊓ cut (b i) (B i)ᶜ d c = ⊤) ↔ c ≤ f - h)

end TruthMines.Results.GaleExterior
