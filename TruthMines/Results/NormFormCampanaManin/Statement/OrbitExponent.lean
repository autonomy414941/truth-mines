module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Galois-Orbit Exponent Definitions for Norm-Form Campana Points

Core definitions (and the four structure lemmas referenced by `equivBoundedRep` and `MulAction`)
extracted from `OrbitExponent.lean` so `Statement.lean` declares `Claim.*` without importing
proof modules.
-/

open Finset

@[expose] public section

namespace TruthMines.Results.NormFormCampanaManin

variable {G : Type*} [Group G] [Fintype G]


/-- Boundary weight vectors `Γ_{M°}(G, m) = {w : G → ℕ | (∃ g, w g = 0) ∧ ∑ g, w g = m}`
parameterizing boundary strata of total multiplicity `m` not vanishing identically on `T`. -/
structure WeightVec (G : Type*) [Fintype G] (m : ℕ) where
  toFun : G → ℕ
  exists_zero : ∃ g : G, toFun g = 0
  sum_eq : ∑ g : G, toFun g = m

namespace WeightVec

variable {G : Type*} [Fintype G] {m : ℕ}

instance : FunLike (WeightVec G m) G ℕ where
  coe := WeightVec.toFun
  coe_injective a b h := by cases a; cases b; congr

@[ext]
lemma ext {w₁ w₂ : WeightVec G m} (h : ∀ g, w₁ g = w₂ g) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

lemma sum_coe (w : WeightVec G m) : ∑ g : G, w g = m := w.sum_eq

lemma exists_coe_zero (w : WeightVec G m) : ∃ g : G, w g = 0 := w.exists_zero

lemma apply_le (w : WeightVec G m) (g : G) : w g ≤ m := by
  calc
    w g ≤ ∑ x : G, w x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g)
    _ = m := w.sum_coe

/-- Bounded `Fin (m + 1)` representation giving computable `Fintype` and `DecidableEq`. -/
abbrev BoundedRep (G : Type*) [Fintype G] (m : ℕ) : Type _ :=
  {v : G → Fin (m + 1) //
    (∃ g : G, (v g : ℕ) = 0) ∧ ∑ g : G, (v g : ℕ) = m}

def equivBoundedRep (G : Type*) [Fintype G] (m : ℕ) :
    BoundedRep G m ≃ WeightVec G m where
  toFun v := ⟨fun g => (v.1 g : ℕ), v.2.1, v.2.2⟩
  invFun w := ⟨fun g => ⟨w g, Nat.lt_succ_of_le (w.apply_le g)⟩, w.exists_coe_zero, w.sum_coe⟩
  left_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv _ := WeightVec.ext fun _ => rfl

instance : DecidableEq (WeightVec G m) :=
  fun a b => decidable_of_iff ((a : G → ℕ) = (b : G → ℕ)) DFunLike.coe_fn_eq

instance [DecidableEq G] : Fintype (WeightVec G m) :=
  Fintype.ofEquiv (BoundedRep G m) (equivBoundedRep G m)



variable {G : Type*} [Group G] [Fintype G] {m : ℕ}

instance : MulAction G (WeightVec G m) where
  smul y w :=
    { toFun := fun g => w (g * y)
      exists_zero := by
        obtain ⟨g₀, hg₀⟩ := w.exists_coe_zero
        exact ⟨g₀ * y⁻¹, by simp [hg₀]⟩
      sum_eq := (Fintype.sum_equiv (Equiv.mulRight y)
        (fun g => w (g * y)) (fun g => w g) (fun _ => rfl)).trans w.sum_coe }
  one_smul w := WeightVec.ext fun g => by change w (g * 1) = w g; simp
  mul_smul y₁ y₂ w := WeightVec.ext fun g => by
    change w (g * (y₁ * y₂)) = w (g * y₁ * y₂)
    rw [mul_assoc]

end WeightVec

/-- The `G`-orbit quotient `Γ_{M°}(G, m) / G`. -/
abbrev WeightOrbit (G : Type*) [Group G] [Fintype G] (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient G (WeightVec G m)

/-- Projection `Γ_{M°}(G, m) → Γ_{M°}(G, m) / G`. -/
def toWeightOrbit {G : Type*} [Group G] [Fintype G] {m : ℕ} (w : WeightVec G m) :
    WeightOrbit G m :=
  Quotient.mk (MulAction.orbitRel G (WeightVec G m)) w

instance (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    DecidableRel (MulAction.orbitRel G (WeightVec G m)).r :=
  fun _ _ => Fintype.decidableExistsFintype

instance (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    Fintype (WeightOrbit G m) :=
  Quotient.fintype (MulAction.orbitRel G (WeightVec G m))

/-- The exact Galois-orbit log-Manin exponent `b(G, m) = #(Γ_{M°}(G, m) / G)`. -/
def orbitExponent (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) : ℕ :=
  Fintype.card (WeightOrbit G m)

end TruthMines.Results.NormFormCampanaManin
