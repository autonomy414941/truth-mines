/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualRegulatedHalfPairing
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ReflectionFoldGeometry

/-!
# Reflection positivity and Cauchy–Schwarz at positive regulator

The same actual crossing weights occur for both diagonal pairs and
the mixed pair. Hence the Hilbert-space estimate applies to the
genuine finite regulated Coulomb integral while retaining all
neutral tuples.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actualRegulatedHalfPairing_CS (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQ : ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2)
    (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ)
    (μ : Measure (CoulombHalfData L α M)) [IsFiniteMeasure μ]
    (e₀ : ℝ) (h k : NoncompactGaugeConfig L)
    (A : (Link4D L → ℂ) → Matrix ι ι ℂ) (hA : Continuous A)
    (F G : CoulombHalfData L α M → ℂ) (hF : Continuous F) (hG : Continuous G)
    (C D : ℝ) (hC0 : 0≤C) (hD0 : 0≤D) (hC : ∀ x, ‖F x‖≤C) (hD : ∀ x, ‖G x‖≤D) :
    let P := fun h k F G ↦ actualRegulatedHalfPairing α M hL hM b μ e₀ h k A
      N r cut leftEnabled rightEnabled freq F G
    (0≤(P h h F F).re ∧ (P h h F F).im=0) ∧
      ‖P h k F G‖^2 ≤ (P h h F F).re*(P k k G G).re := by
  classical
  obtain ⟨w,hw,he⟩ :=
    actualRegulatedHalfPairing_eq α M hL hM a ha b hQ N r cut leftEnabled rightEnabled freq
  dsimp only
  rw [he μ e₀ h h A hA F F hF hF C C hC0 hC0 hC hC,
    he μ e₀ h k A hA F G hF hG C D hC0 hD0 hC hD,
    he μ e₀ k k A hA G G hG hG D D hD0 hD0 hD hD]
  let f t := halfTupleAmplitude α M hL hM e₀ h A N t F
  let g t := halfTupleAmplitude α M hL hM e₀ k A N t G
  have hf (t : Fin N → CutMinorIndex ι) : Continuous (f t) ∧
      ∃ B : ℝ, 0≤B ∧ ∀ x, ‖f t x‖≤B :=
    actualHalfAmplitude_continuous_bounded α M hL hM e₀ h A hA N t F hF C hC0 hC
  have hg (t : Fin N → CutMinorIndex ι) : Continuous (g t) ∧
      ∃ B : ℝ, 0≤B ∧ ∀ x, ‖g t x‖≤B :=
    actualHalfAmplitude_continuous_bounded α M hL hM e₀ k A hA N t G hG D hD0 hD
  choose C' hC'0 hC' using fun t ↦ (hf t).2
  choose D' hD'0 hD' using fun t ↦ (hg t).2
  let B := halfBoundaryTrace α M hL hM
  have hB := continuous_halfBoundaryTrace (L := L) α M hL hM
  exact ⟨regulatedNeutralPairing_self_nonneg μ B hB w hw f (fun t ↦ (hf t).1) C' hC'0 hC',
    regulatedNeutralPairing_cauchySchwarz μ B hB w hw f g (fun t ↦ (hf t).1) (fun t ↦ (hg t).1)
      C' D' hC'0 hD'0 hC' hD'⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Each independent half block only sees strict-positive links, so
changing its external field outside that half has no effect. -/
theorem independentHalfBlock_congr (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (A : (Link4D L → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ U V, (∀ p, AxisPosLink α M p → U p=V p) → A U=A V)
    (h k : NoncompactGaugeConfig L)
    (hh : ∀ p, AxisPosLink α M p → h p=k p) (d : CoulombHalfData L α M) :
    A (periodicLinks e₀ (positiveHalfExtension α M hL hM d+h)) =
      A (periodicLinks e₀ (positiveHalfExtension α M hL hM d+k)) := by
  apply hA
  intro p hp
  unfold periodicLinks linkU1
  rw [Pi.add_apply,Pi.add_apply,hh p hp]

omit [Fintype ι] [DecidableEq ι] in
theorem independentHalfBlock_fold_true (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (A : (Link4D L → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ U V, (∀ p, AxisPosLink α M p → U p=V p) → A U=A V)
    (h : NoncompactGaugeConfig L) (d : CoulombHalfData L α M) :
    A (periodicLinks e₀ (positiveHalfExtension α M hL hM d+reflectionFold α M true h)) =
      A (periodicLinks e₀ (positiveHalfExtension α M hL hM d+h)) :=
  independentHalfBlock_congr α M hL hM e₀ A hA _ _ (reflectionFold_of_pos α M h) d

omit [Fintype ι] [DecidableEq ι] in
theorem independentHalfBlock_fold_false (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (A : (Link4D L → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ U V, (∀ p, AxisPosLink α M p → U p=V p) → A U=A V)
    (h : NoncompactGaugeConfig L) (d : CoulombHalfData L α M) :
    A (periodicLinks e₀ (positiveHalfExtension α M hL hM d+reflectionFold α M false h)) =
      A (periodicLinks e₀ (positiveHalfExtension α M hL hM d+axisReflectReal α h)) := by
  apply independentHalfBlock_congr α M hL hM e₀ A hA
  intro p hp
  simp [reflectionFold,axisPosLink_not_crossing α M p hp,hp]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
