/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfSliceTimeEquivalences
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSliceProduct

/-!
# Exact product of two reflected Coulomb halves and crossing fields

The true slice arrays split into two copies of the same half
configuration space, two independent mean-zero axial crossing
fields, and the common harmonic cut scalar. The negative axial
links carry the required orientation reversal. This is an actual
linear equivalence, not an assumed decoupling of the lattice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev CoulombHalfData (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) (M : ℕ) :=
  (PosSliceTime (L α) M → TransverseCoulomb L α) ×
    (PosInternalTime (L α) M → TransverseZeroMean L α)

abbrev CoulombHalfProduct (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) (M : ℕ) :=
  (CoulombHalfData L α M × CoulombHalfData L α M) ×
    ((Bool → TransverseZeroMean L α) × ℝ)

/-- Exact restriction to the two strict reflected halves, the
crossing axial links, and the common scalar. -/
def sliceDataToHalves (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombSliceData L α) : CoulombHalfProduct L α M :=
  (((fun t ↦ d.1 (halfSliceTimeEquiv α M hL hM (Sum.inl t)),
      fun t ↦ d.2.1 (axialSliceTimeEquiv α M hL hM (Sum.inl (Sum.inl t)))),
    (fun t ↦ d.1 (halfSliceTimeEquiv α M hL hM (Sum.inr t)),
      fun t ↦ -d.2.1 (axialSliceTimeEquiv α M hL hM (Sum.inl (Sum.inr t))))),
    (fun b ↦ d.2.1 (axialSliceTimeEquiv α M hL hM (Sum.inr b)),d.2.2))

/-- Literal reconstruction of the complete axial and spatial
arrays, using the proved site and link slice permutations. -/
def halvesToSliceData (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) : CoulombSliceData L α :=
  (fun t ↦ Sum.elim d.1.1.1 d.1.2.1 ((halfSliceTimeEquiv α M hL hM).symm t),
    (fun t ↦ Sum.elim
      (Sum.elim d.1.1.2 (fun u ↦ -d.1.2.2 u)) d.2.1
      ((axialSliceTimeEquiv α M hL hM).symm t),d.2.2))

theorem halvesToSliceData_leftInverse (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    Function.LeftInverse (halvesToSliceData (L := L) α M hL hM) (sliceDataToHalves α M hL hM) := by
  intro d
  apply Prod.ext
  · funext t
    obtain ⟨s,rfl⟩ := (halfSliceTimeEquiv α M hL hM).surjective t
    cases s <;> simp [halvesToSliceData,sliceDataToHalves]
  · apply Prod.ext
    · funext t
      obtain ⟨s,rfl⟩ := (axialSliceTimeEquiv α M hL hM).surjective t
      rcases s with (s|s)|s <;> simp [halvesToSliceData,sliceDataToHalves]
    · rfl

theorem halvesToSliceData_rightInverse (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    Function.RightInverse (halvesToSliceData (L := L) α M hL hM) (sliceDataToHalves α M hL hM) := by
  intro d
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · funext t; simp [halvesToSliceData,sliceDataToHalves]
      · funext t; simp [halvesToSliceData,sliceDataToHalves]
    · apply Prod.ext
      · funext t; simp [halvesToSliceData,sliceDataToHalves]
      · funext t; simp [halvesToSliceData,sliceDataToHalves]
  · apply Prod.ext
    · funext b; simp [halvesToSliceData,sliceDataToHalves]
    · rfl

/-- Actual linear independent-half coordinate chart. -/
def halfCoulombSliceEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    CoulombHalfProduct L α M ≃ₗ[ℝ] CoulombSliceData L α where
  toFun := halvesToSliceData α M hL hM
  invFun := sliceDataToHalves α M hL hM
  left_inv := halvesToSliceData_rightInverse α M hL hM
  right_inv := halvesToSliceData_leftInverse α M hL hM
  map_add' d e := by
    apply Prod.ext
    · funext t
      obtain ⟨s,rfl⟩ := (halfSliceTimeEquiv α M hL hM).surjective t
      cases s <;> simp [halvesToSliceData]
    · apply Prod.ext
      · funext t
        obtain ⟨s,rfl⟩ := (axialSliceTimeEquiv α M hL hM).surjective t
        rcases s with (s|s)|s <;> simp [halvesToSliceData]
        exact add_comm _ _
      · rfl
  map_smul' r d := by
    apply Prod.ext
    · funext t
      obtain ⟨s,rfl⟩ := (halfSliceTimeEquiv α M hL hM).surjective t
      cases s <;> simp [halvesToSliceData]
    · apply Prod.ext
      · funext t
        obtain ⟨s,rfl⟩ := (axialSliceTimeEquiv α M hL hM).surjective t
        rcases s with (s|s)|s <;> simp [halvesToSliceData,smul_neg]
      · rfl

/-- Native coordinates on the actual Coulomb subspace, from the two
equal half spaces and the crossing variables. -/
def halfCoulombEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    CoulombHalfProduct L α M ≃ₗ[ℝ] twoCutCoulomb (L := L) α M :=
  (halfCoulombSliceEquiv α M hL hM).trans (coulombSliceEquiv α M)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
