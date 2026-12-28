module

public import TruthMines.Results.ZetaMultiplicity.CriticalOrders
public import TruthMines.Results.ZetaMultiplicity.NonGalois
public import TruthMines.Results.ZetaMultiplicity.Constituents
public import TruthMines.Results.ZetaMultiplicity.OddAll
public import TruthMines.Results.ZetaMultiplicity.RefinedConstituent
public import TruthMines.Results.ZetaMultiplicity.TetrahedralMaximal
public import TruthMines.Results.ZetaMultiplicity.TetrahedralRefined

/-!
# Orders for odd PSL₂ actions and primitive fixed fields

For a fixed field we give a constituent multiplicity bound, the weighted lower
proportion, the two frequency conclusions and the conditions making
the extension primitive and nonnormal. The acting group is PSL₂ throughout.
-/

@[expose] public noncomputable section

open Filter TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin ERH
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

/-- Order q−1 in the top field for every odd q ≥ 7. -/
theorem regular_orders (hq : Fintype.card F % 2 = 1) (hl : 7 ≤ Fintype.card F)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z) :
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      liminf (proportion M (Fintype.card F - 1)) atTop ∧
    Frequent Z (Fintype.card F - 1) := by
  have hc := certificate_odd ρ hρ hq
  have hp : (5 : ℝ) < Fintype.card F := by exact_mod_cast (show 5 < Fintype.card F by omega)
  exact ⟨hc.trans (certified_le _ _),
    frequent_of_certified _ hZ ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le hc)⟩

variable [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]

/-- The split torus normalizer gives many double or higher zeros.
The fixed field is primitive and nonnormal for q ≥ 23. -/
theorem dihedral_fixed_orders (hq : Fintype.card F % 8 = 7) :
    (∃ i : Irr ℂ PSL(2,F), 2 ≤ (cosetRep (D F)).mult i) ∧
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      liminf (proportion (subfield ρ (D F)) 2) atTop ∧
    (∀ ⦃Z : ℂ → ℂ⦄, IsDedekindZeta (subfield ρ (D F)) Z → Frequent Z 2) ∧
    (23 ≤ Fintype.card F → subfield ρ ⊤ ⋖ subfield ρ (D F) ∧
      (letI := (IntermediateField.inclusion (base_le ρ (D F))).toAlgebra
       ¬ Normal (subfield ρ ⊤) (subfield ρ (D F)))) := by
  have hc := dihedral_certificate ρ hρ hq
  have hp : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  refine ⟨repeated hq, hc.trans (certified_le _ _), ?_, primitive ρ hρ hq⟩
  intro Z hZ
  exact frequent_of_certified _ hZ ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le hc)

/-- A stabilizer of order twelve for which both the constituent multiplicity
and the threshold on the critical line are at least ⌊q/12⌋. -/
theorem tetrahedral_orders (hq : Fintype.card F % 12 = 1) :
    ∃ H : Subgroup PSL(2,F), Tetrahedral H ∧ Nat.card H = 12 ∧
      (∃ i : Irr ℂ PSL(2,F), Fintype.card F / 12 ≤ (cosetRep H).mult i) ∧
      ((Fintype.card F : ℝ) - 3) / (2 * Fintype.card F) ≤
        liminf (proportion (subfield ρ H) (Fintype.card F / 12)) atTop ∧
      (∀ ⦃Z : ℂ → ℂ⦄, IsDedekindZeta (subfield ρ H) Z → Frequent Z (Fintype.card F / 12)) ∧
      ((Fintype.card F).Prime → Fintype.card F % 24 = 13 →
        (Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3) →
        subfield ρ ⊤ ⋖ subfield ρ H ∧
          (letI := (IntermediateField.inclusion (base_le ρ H)).toAlgebra
           ¬ Normal (subfield ρ ⊤) (subfield ρ H))) := by
  obtain ⟨H, h⟩ := tetrahedral_exists hq
  have hc := h.refined hq ρ hρ
  refine ⟨H, h, h.card, h.refined_repeated hq, hc.trans (certified_le _ _), ?_,
    fun hp h₁ h₂ => h.primitive hp h₁ h₂ ρ hρ⟩
  intro Z hZ
  have hp : (3 : ℝ) < Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    exact_mod_cast (show 3 < Fintype.card F by omega)
  exact frequent_of_certified _ hZ ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le hc)

end TruthMines.ZetaMultiplicity.Odd
