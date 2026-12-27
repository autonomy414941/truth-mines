module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TruthMines.ZetaMultiplicity.Cosets
public import TruthMines.Core.NumberTheory.Arith.Artin.Decompose
public import TruthMines.Core.NumberTheory.Arith.Artin.Open

/-!
# Multiplicities in permutation representations

Evaluate the character on fixed cosets, and use Frobenius reciprocity
to realize the multiplicity as a dimension of invariants.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory Artin
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

abbrev cosetRep (H : Subgroup G) : Artin ℂ G :=
  perm ℂ (isOpen_discrete (H : Set G))

theorem coset_character (g : G) (H : Subgroup G) :
    (cosetRep H).character g = (fixed g H : ℂ) := by
  rw [cosetRep, character_perm]
  rfl

theorem mult_identity (H₁ H₂ H₃ H₄ : Subgroup G) (a b c d : ℕ)
    (h : ∀ g, a * fixed g H₁ + b * fixed g H₂ = c * fixed g H₃ + d * fixed g H₄)
    (i : Irr ℂ G) :
    a * (cosetRep H₁).mult i + b * (cosetRep H₂).mult i =
      c * (cosetRep H₃).mult i + d * (cosetRep H₄).mult i := by
  have hc : (((cosetRep H₁).copies a).prod ((cosetRep H₂).copies b)).character =
      (((cosetRep H₃).copies c).prod ((cosetRep H₄).copies d)).character := by
    simp only [character_prod, character_copies]
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, coset_character]
    exact_mod_cast h g
  simpa only [mult_prod, mult_copies] using congrFun (mult_congr hc) i

theorem coset_antitone {I J : Subgroup G} (h : I ≤ J) (i : Irr ℂ G) : (cosetRep J).mult i ≤ (cosetRep I).mult i := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm, pair_perm]
  apply Submodule.finrank_mono
  intro x hx g
  exact hx ⟨g.val, h g.property⟩

end TruthMines.ZetaMultiplicity
