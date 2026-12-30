/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ReflectionFoldGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfSpaceNeighbors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact zero-curvature count under both folds

The map on the actual oriented plaquette labels is an involution,
and it interchanges the strict halves while fixing the crossing
plaquettes. The two folded fields preserve each strict-half
curvature or its reflected partner, and annihilate each crossing
curvature. Thus the zero-count increases by exactly twice the
number of previously nonzero crossing labels.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev OrientedPlaquette (L : Fin 4 → ℕ) := Site4D L × Fin 4 × Fin 4

/-- A representative link that decides the half of an oriented
plaquette: use its axial link whenever it has one. -/
def plaquetteAnchor (α : Fin 4) (p : OrientedPlaquette L) : Link4D L :=
  (p.1, if α = p.2.1 ∨ α = p.2.2 then α else p.2.1)

def reflectPlaquette (α : Fin 4) (p : OrientedPlaquette L) : OrientedPlaquette L :=
  ((axisReflectPartner α (plaquetteAnchor α p)).1, p.2)

omit [∀ μ, NeZero (L μ)] in
theorem reflectPlaquette_base (α : Fin 4) (p : OrientedPlaquette L) :
    (reflectPlaquette α p).1 =
      if α = p.2.1 ∨ α = p.2.2 then unshiftSite (axisReflectSite α p.1) α
      else axisReflectSite α p.1 := by
  by_cases h : α = p.2.1 ∨ α = p.2.2
  · simp [reflectPlaquette, plaquetteAnchor, axisReflectPartner, h]
  · have hμ : p.2.1 ≠ α := fun h' ↦ h (Or.inl h'.symm)
    simp [reflectPlaquette, plaquetteAnchor, axisReflectPartner, h, hμ]

omit [∀ μ, NeZero (L μ)] in
theorem plaquetteAnchor_reflect (α : Fin 4) (p : OrientedPlaquette L) :
    plaquetteAnchor α (reflectPlaquette α p) = axisReflectPartner α (plaquetteAnchor α p) := by
  apply Prod.ext
  · rfl
  · simp [plaquetteAnchor, reflectPlaquette, axisReflectPartner_snd]
    rfl

/-- Reflection is an actual permutation of oriented plaquette labels,
including the diagonal labels whose curvature is identically zero. -/
def reflectPlaquetteEquiv (α : Fin 4) : OrientedPlaquette L ≃ OrientedPlaquette L where
  toFun := reflectPlaquette α
  invFun := reflectPlaquette α
  left_inv p := by
    apply Prod.ext
    · change (axisReflectPartner α (plaquetteAnchor α (reflectPlaquette α p))).1 = p.1
      rw [plaquetteAnchor_reflect, axisReflectPartner_involutive]
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · change (axisReflectPartner α (plaquetteAnchor α (reflectPlaquette α p))).1 = p.1
      rw [plaquetteAnchor_reflect, axisReflectPartner_involutive]
      rfl
    · rfl

def crossingLabel (α : Fin 4) (M : ℕ) (p : OrientedPlaquette L) : Prop :=
  AxisCrossingPlaquette α M p.1 p.2.1 p.2.2

instance (α : Fin 4) (M : ℕ) : DecidablePred (crossingLabel (L := L) α M) :=
  fun p ↦ inferInstanceAs
    (Decidable ((α = p.2.1 ∨ α = p.2.2) ∧ ((p.1 α).val = 0 ∨ (p.1 α).val = M)))

def positiveLabel (α : Fin 4) (M : ℕ) (p : OrientedPlaquette L) : Prop :=
  AxisPosLink α M (plaquetteAnchor α p)

instance (α : Fin 4) (M : ℕ) : DecidablePred (positiveLabel (L := L) α M) :=
  fun p ↦ inferInstanceAs (Decidable (AxisPosLink α M (plaquetteAnchor α p)))

omit [∀ μ, NeZero (L μ)] in
theorem crossingLabel_anchor (α : Fin 4) (M : ℕ) (p : OrientedPlaquette L) :
    crossingLabel α M p ↔ AxisCrossingLink α M (plaquetteAnchor α p) := by
  by_cases h : α = p.2.1 ∨ α = p.2.2
  · simp [crossingLabel, AxisCrossingPlaquette, plaquetteAnchor, AxisCrossingLink, h]
  · have hμ : p.2.1 ≠ α := fun h' ↦ h (Or.inl h'.symm)
    simp [crossingLabel, AxisCrossingPlaquette, plaquetteAnchor, AxisCrossingLink, h, hμ]

omit [∀ μ, NeZero (L μ)] in
theorem positiveLabel_not_crossing (α : Fin 4) (M : ℕ) (p : OrientedPlaquette L)
    (hp : positiveLabel α M p) : ¬ crossingLabel α M p :=
  fun hc ↦ axisPosLink_not_crossing α M _ hp ((crossingLabel_anchor α M p).mp hc)

theorem reflectPlaquette_positive (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (p : OrientedPlaquette L) (hc : ¬ crossingLabel α M p) :
    positiveLabel α M (reflectPlaquette α p) ↔ ¬ positiveLabel α M p := by
  unfold positiveLabel
  rw [plaquetteAnchor_reflect]
  exact axisReflectPartner_positive α M hL hM _ (fun h ↦ hc ((crossingLabel_anchor α M p).mpr h))

theorem reflectPlaquette_crossing_fixed (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (p : OrientedPlaquette L) (hc : crossingLabel α M p) :
    reflectPlaquette α p = p := by
  apply Prod.ext
  · rw [reflectPlaquette_base, ite_eq_left hc.1]
    exact axisCrossingPlaquette_reflect_base α M hL hM p.1 p.2.1 p.2.2 hc
  · rfl

private theorem positiveLabel_edges (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x : Site4D L) (μ ν : Fin 4) (hmn : μ ≠ ν)
    (hp : positiveLabel α M (x,μ,ν)) :
    AxisPosLink α M (x,μ) ∧ AxisPosLink α M (x,ν) ∧
      AxisPosLink α M (shiftSite x μ,ν) ∧ AxisPosLink α M (shiftSite x ν,μ) := by
  by_cases hμ : μ = α
  · subst μ
    have hν : ν ≠ α := Ne.symm hmn
    have hval : 1 ≤ (x α).val ∧ (x α).val < M := by
      simpa only [positiveLabel, plaquetteAnchor, true_or, ite_true, AxisPosLink] using hp
    have hx : AxisPosSite α M x := ⟨hval.1,hval.2.le⟩
    have hs := positive_axis_shift_val α M hL hM ⟨x,hx⟩
    have hs' : (shiftSite x α α).val = (x α).val + 1 := hs
    simp only [AxisPosLink, ite_true, hν, ite_false, hs']
    have hcoord : shiftSite x ν α = x α := by simp [shiftSite, Ne.symm hν]
    rw [hcoord]
    omega
  · by_cases hν : ν = α
    · subst ν
      have hval : 1 ≤ (x α).val ∧ (x α).val < M := by
        simpa only [positiveLabel, plaquetteAnchor, or_true, ite_true, AxisPosLink] using hp
      have hx : AxisPosSite α M x := ⟨hval.1,hval.2.le⟩
      have hs := positive_axis_shift_val α M hL hM ⟨x,hx⟩
      have hs' : (shiftSite x α α).val = (x α).val + 1 := hs
      simp only [AxisPosLink, ite_true, hμ, ite_false, hs']
      have hcoord : shiftSite x μ α = x α := by simp [shiftSite, Ne.symm hμ]
      rw [hcoord]
      omega
    · have hval : 1 ≤ (x α).val ∧ (x α).val ≤ M := by
        simpa [positiveLabel, plaquetteAnchor, AxisPosLink, Ne.symm hμ, Ne.symm hν, hμ] using hp
      simp only [AxisPosLink, hμ, hν, ite_false]
      have hcoord₁ : shiftSite x μ α = x α := by simp [shiftSite, Ne.symm hμ]
      have hcoord₂ : shiftSite x ν α = x α := by simp [shiftSite, Ne.symm hν]
      rw [hcoord₁, hcoord₂]
      exact ⟨hval,hval,hval,hval⟩

/-- A strict positive-half plaquette has its original curvature in
the positive fold, and the curvature of the reflected original in
the negative fold. -/
theorem reflectionFold_curvature_positive (α : Fin 4) (M : ℕ)
    (hL : L α = 2 * M) (hM : 2 ≤ M) (h : NoncompactGaugeConfig L)
    (p : OrientedPlaquette L) (hp : positiveLabel α M p) :
    fieldStrength (reflectionFold α M true h) p.2.1 p.2.2 p.1 =
      fieldStrength h p.2.1 p.2.2 p.1 ∧
    fieldStrength (reflectionFold α M false h) p.2.1 p.2.2 p.1 =
      fieldStrength (axisReflectReal α h) p.2.1 p.2.2 p.1 := by
  rcases p with ⟨x,μ,ν⟩
  by_cases hmn : μ = ν
  · subst ν
    simp [fieldStrength]
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := positiveLabel_edges α M hL hM x μ ν hmn hp
    have hf (q : Link4D L) (hq : AxisPosLink α M q) :
        reflectionFold α M false h q = axisReflectReal α h q := by
      simp [reflectionFold, hq, axisPosLink_not_crossing α M q hq]
    simp only [fieldStrength, fwdDiff, reflectionFold_of_pos α M h _ h₁,
      reflectionFold_of_pos α M h _ h₂, reflectionFold_of_pos α M h _ h₃,
      reflectionFold_of_pos α M h _ h₄, hf _ h₁, hf _ h₂, hf _ h₃, hf _ h₄]
    exact ⟨True.intro,True.intro⟩

/-- Indicator of vanishing curvature at an actual oriented
plaquette. -/
def zeroCurvatureIndicator (h : NoncompactGaugeConfig L) (p : OrientedPlaquette L) : ℕ :=
  if fieldStrength h p.2.1 p.2.2 p.1 = 0 then 1 else 0

omit [∀ μ, NeZero (L μ)] in
theorem zeroCurvatureIndicator_reflect (α : Fin 4) (h : NoncompactGaugeConfig L) (p : OrientedPlaquette L) :
    zeroCurvatureIndicator (axisReflectReal α h) p =
      zeroCurvatureIndicator h (reflectPlaquette α p) := by
  unfold zeroCurvatureIndicator
  rw [fieldStrength_axisReflectReal, ← reflectPlaquette_base]
  have hs : reflectedPlaquetteSign α p.2.1 p.2.2 ≠ 0 := by
    unfold reflectedPlaquetteSign
    split_ifs <;> norm_num
  simp [mul_eq_zero, hs, reflectPlaquette]
  rfl

/-- Each strict plaquette contributes its original and reflected
indicators across the two folds. Each crossing plaquette contributes
two, regardless of its original curvature. -/
theorem reflectionFold_zeroIndicator_sum (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (h : NoncompactGaugeConfig L) (p : OrientedPlaquette L) :
    zeroCurvatureIndicator (reflectionFold α M true h) p +
      zeroCurvatureIndicator (reflectionFold α M false h) p =
    zeroCurvatureIndicator h p + zeroCurvatureIndicator h (reflectPlaquette α p) +
      (if crossingLabel α M p ∧ fieldStrength h p.2.1 p.2.2 p.1 ≠ 0 then 2 else 0) := by
  by_cases hc : crossingLabel α M p
  · have h₁ := reflectionFold_crossing_curvature α M hL hM true h p.1 p.2.1 p.2.2 hc
    have h₂ := reflectionFold_crossing_curvature α M hL hM false h p.1 p.2.1 p.2.2 hc
    rw [reflectPlaquette_crossing_fixed α M hL hM p hc]
    unfold zeroCurvatureIndicator
    rw [h₁,h₂]
    by_cases hz : fieldStrength h p.2.1 p.2.2 p.1 = 0 <;> simp [hz,hc]
  · have htpos (q : OrientedPlaquette L) (hq : positiveLabel α M q) :
        zeroCurvatureIndicator (reflectionFold α M true h) q +
          zeroCurvatureIndicator (reflectionFold α M false h) q =
        zeroCurvatureIndicator h q + zeroCurvatureIndicator h (reflectPlaquette α q) := by
      obtain ⟨h₁,h₂⟩ := reflectionFold_curvature_positive α M hL hM h q hq
      have h₃ : zeroCurvatureIndicator (reflectionFold α M true h) q = zeroCurvatureIndicator h q := by
        unfold zeroCurvatureIndicator; rw [h₁]
      have h₄ : zeroCurvatureIndicator (reflectionFold α M false h) q =
          zeroCurvatureIndicator (axisReflectReal α h) q := by
        unfold zeroCurvatureIndicator; rw [h₂]
      rw [h₃,h₄,zeroCurvatureIndicator_reflect]
    simp only [hc, false_and, ite_false, add_zero]
    by_cases hp : positiveLabel α M p
    · exact htpos p hp
    · have hR := (reflectPlaquette_positive α M hL hM p hc).mpr hp
      have hh := htpos (reflectPlaquette α p) hR
      have hRR : reflectPlaquette α (reflectPlaquette α p) = p :=
        (reflectPlaquetteEquiv α).left_inv p
      rw [hRR] at hh
      have h₁ : zeroCurvatureIndicator (reflectionFold α M true h) p =
          zeroCurvatureIndicator (reflectionFold α M true h) (reflectPlaquette α p) := by
        rw [← zeroCurvatureIndicator_reflect, reflectionFold_invariant α M hL hM]
      have h₂ : zeroCurvatureIndicator (reflectionFold α M false h) p =
          zeroCurvatureIndicator (reflectionFold α M false h) (reflectPlaquette α p) := by
        rw [← zeroCurvatureIndicator_reflect, reflectionFold_invariant α M hL hM]
      rw [h₁,h₂,hh,add_comm]

/-- Total zero-curvature count and count of nonzero crossing
plaquettes, respectively. -/
def zeroCurvatureCount (h : NoncompactGaugeConfig L) : ℕ :=
  ∑ p : OrientedPlaquette L, zeroCurvatureIndicator h p

def nonzeroCrossingCount (α : Fin 4) (M : ℕ) (h : NoncompactGaugeConfig L) : ℕ :=
  ∑ p : OrientedPlaquette L,
    if crossingLabel α M p ∧ fieldStrength h p.2.1 p.2.2 p.1 ≠ 0 then 1 else 0

theorem reflectionFold_zeroCount (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (h : NoncompactGaugeConfig L) :
    zeroCurvatureCount (reflectionFold α M true h) +
      zeroCurvatureCount (reflectionFold α M false h) =
      2 * zeroCurvatureCount h + 2 * nonzeroCrossingCount α M h := by
  unfold zeroCurvatureCount nonzeroCrossingCount
  rw [← Finset.sum_add_distrib]
  simp_rw [reflectionFold_zeroIndicator_sum α M hL hM]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hR : (∑ p : OrientedPlaquette L, zeroCurvatureIndicator h (reflectPlaquette α p)) =
      ∑ p : OrientedPlaquette L, zeroCurvatureIndicator h p :=
    Equiv.sum_comp (reflectPlaquetteEquiv α) (zeroCurvatureIndicator h)
  rw [hR, ← two_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> omega

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
