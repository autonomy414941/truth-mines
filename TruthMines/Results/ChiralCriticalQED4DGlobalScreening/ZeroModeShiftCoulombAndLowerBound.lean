/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Discrete Maxwell geometry and the harmonic zero-mode decomposition

The finite torus difference operators are used exactly as defined in
the specification. Their adjoint identity, gauge-gradient invariance,
and Maxwell energy identity underpin the Gaussian and Coulomb-slice
calculations.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

theorem shift_unshiftSite (x : Site4D L) (μ : Fin 4) :
    shiftSite (unshiftSite x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst ν; simp [shiftSite, unshiftSite]
  · simp [shiftSite, unshiftSite, h]

theorem unshift_shiftSite (x : Site4D L) (μ : Fin 4) :
    unshiftSite (shiftSite x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst ν; simp [shiftSite, unshiftSite]
  · simp [shiftSite, unshiftSite, h]

theorem shift_unshift_comm (x : Site4D L) (μ ν : Fin 4) :
    unshiftSite (shiftSite x μ) ν = shiftSite (unshiftSite x ν) μ := by
  by_cases h : μ = ν
  · subst ν
    rw [unshift_shiftSite, shift_unshiftSite]
  · ext γ
    by_cases h₁ : γ = μ
    · subst γ; simp [shiftSite, unshiftSite, h]
    · by_cases h₂ : γ = ν
      · subst γ; simp [shiftSite, unshiftSite, h₁]
      · simp [shiftSite, unshiftSite, h₁, h₂]

/-- The shift is an actual bijection of the specified torus. -/
def noncompactShiftEquiv (μ : Fin 4) : Site4D L ≃ Site4D L where
  toFun x := shiftSite x μ
  invFun x := unshiftSite x μ
  left_inv x := unshift_shiftSite x μ
  right_inv x := shift_unshiftSite x μ

theorem sum_shiftSite_real [∀ μ, NeZero (L μ)] (μ : Fin 4) (f : Site4D L → ℝ) :
    (∑ x, f (shiftSite x μ)) = ∑ x, f x := by
  exact Equiv.sum_comp (noncompactShiftEquiv μ) f

theorem sum_fwdDiff_zero [∀ μ, NeZero (L μ)] (μ : Fin 4) (f : Site4D L → ℝ) :
    (∑ x, fwdDiff μ f x) = 0 := by
  simp only [fwdDiff, Finset.sum_sub_distrib, sum_shiftSite_real, sub_self]

/-- The backward difference is the negative adjoint of the forward
difference for counting measure on the torus. -/
theorem sum_mul_fwdDiff [∀ μ, NeZero (L μ)] (μ : Fin 4) (f g : Site4D L → ℝ) :
    (∑ x, f x * fwdDiff μ g x) = -(∑ x, bwdDiff μ f x * g x) := by
  have h := sum_shiftSite_real μ (fun x ↦ f (unshiftSite x μ) * g x)
  have hshift : (∑ x, f (unshiftSite x μ) * g x) =
      ∑ x, f x * g (shiftSite x μ) := by
    simpa only [unshift_shiftSite] using h.symm
  simp only [fwdDiff, bwdDiff, mul_sub, sub_mul, Finset.sum_sub_distrib, hshift]
  ring

theorem bwdDiff_fwdDiff_comm (μ ν : Fin 4) (f : Site4D L → ℝ) (x : Site4D L) :
    bwdDiff μ (fwdDiff ν f) x = fwdDiff ν (bwdDiff μ f) x := by
  unfold bwdDiff fwdDiff
  rw [← shift_unshift_comm x ν μ]
  ring

theorem fwdDiff_comm (μ ν : Fin 4) (f : Site4D L → ℝ) (x : Site4D L) :
    fwdDiff μ (fwdDiff ν f) x = fwdDiff ν (fwdDiff μ f) x := by
  unfold fwdDiff
  rw [shiftSite_comm x μ ν]
  ring

/-- Gauge gradients on real link fields, using the same forward
difference as in the specified non-compact field strength. -/
def gaugeGradient (χ : Site4D L → ℝ) : NoncompactGaugeConfig L :=
  fun p ↦ fwdDiff p.2 χ p.1

theorem fieldStrength_add (A B : NoncompactGaugeConfig L)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (A + B) μ ν x = fieldStrength A μ ν x + fieldStrength B μ ν x := by
  simp only [fieldStrength, fwdDiff, Pi.add_apply]
  ring

theorem fieldStrength_smul (r : ℝ) (A : NoncompactGaugeConfig L)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (r • A) μ ν x = r * fieldStrength A μ ν x := by
  simp only [fieldStrength, fwdDiff, Pi.smul_apply, smul_eq_mul]
  ring

theorem fieldStrength_harmonic (a : Fin 4 → ℝ) (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (fun p : Link4D L ↦ a p.2) μ ν x = 0 := by
  simp [fieldStrength, fwdDiff]

theorem fieldStrength_gradient_zero (χ : Site4D L → ℝ) (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (gaugeGradient χ) μ ν x = 0 := by
  change fwdDiff μ (fwdDiff ν χ) x - fwdDiff ν (fwdDiff μ χ) x = 0
  rw [fwdDiff_comm μ ν χ x, sub_self]

theorem fieldStrength_add_gradient (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (A + gaugeGradient χ) μ ν x = fieldStrength A μ ν x := by
  rw [fieldStrength_add, fieldStrength_gradient_zero, add_zero]

theorem gaugeDivergence_harmonic (a : Fin 4 → ℝ) (x : Site4D L) :
    gaugeDivergence (fun p : Link4D L ↦ a p.2) x = 0 := by
  simp [gaugeDivergence, bwdDiff]

theorem gaugeDivergence_add (A B : NoncompactGaugeConfig L) (x : Site4D L) :
    gaugeDivergence (A + B) x = gaugeDivergence A x + gaugeDivergence B x := by
  unfold gaugeDivergence bwdDiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Pi.add_apply]
  ring

theorem maxwellAction_add_gradient [∀ μ, NeZero (L μ)] (A : NoncompactGaugeConfig L)
    (χ : Site4D L → ℝ) : maxwellAction (A + gaugeGradient χ) = maxwellAction A := by
  unfold maxwellAction
  simp_rw [fieldStrength_add_gradient]

theorem maxwellAction_nonneg [∀ μ, NeZero (L μ)] (A : NoncompactGaugeConfig L) :
    0 ≤ maxwellAction A := by
  unfold maxwellAction
  positivity

theorem gaugeFixingAction_nonneg [∀ μ, NeZero (L μ)] {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (A : NoncompactGaugeConfig L) : 0 ≤ gaugeFixingAction ξ₀ A := by
  unfold gaugeFixingAction
  positivity

theorem continuous_fieldStrength (μ ν : Fin 4) (x : Site4D L) :
    Continuous (fun A : NoncompactGaugeConfig L ↦ fieldStrength A μ ν x) := by
  unfold fieldStrength fwdDiff
  fun_prop

theorem continuous_gaugeDivergence (x : Site4D L) :
    Continuous (fun A : NoncompactGaugeConfig L ↦ gaugeDivergence A x) := by
  unfold gaugeDivergence bwdDiff
  fun_prop

theorem continuous_maxwellAction [∀ μ, NeZero (L μ)] :
    Continuous (maxwellAction (L := L)) := by
  unfold maxwellAction
  exact continuous_const.mul
    (continuous_finsetSum _ fun x _ ↦
      continuous_finsetSum _ fun μ _ ↦
        continuous_finsetSum _ fun ν _ ↦ (continuous_fieldStrength μ ν x).pow 2)

theorem continuous_gaugeFixingAction [∀ μ, NeZero (L μ)] (ξ₀ : ℝ) :
    Continuous (gaugeFixingAction (L := L) ξ₀) := by
  unfold gaugeFixingAction
  exact continuous_const.mul
    (continuous_finsetSum _ fun x _ ↦ (continuous_gaugeDivergence x).pow 2)

theorem continuous_freeMaxwellBoltzmannWeight [∀ μ, NeZero (L μ)] (ξ₀ : ℝ) :
    Continuous (freeMaxwellBoltzmannWeight L ξ₀) :=
  Real.continuous_exp.comp ((continuous_maxwellAction.add (continuous_gaugeFixingAction ξ₀)).neg)

/-- The cross derivative in the Maxwell quadratic form is precisely
the divergence pairing after summation by parts. -/
theorem sum_fwdDiff_cross [∀ μ, NeZero (L μ)] (μ ν : Fin 4) (f g : Site4D L → ℝ) :
    (∑ x, fwdDiff μ f x * fwdDiff ν g x) =
      ∑ x, bwdDiff ν f x * bwdDiff μ g x := by
  calc
    (∑ x, fwdDiff μ f x * fwdDiff ν g x) =
        ∑ x, fwdDiff ν g x * fwdDiff μ f x := by
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
    _ = -(∑ x, bwdDiff μ (fwdDiff ν g) x * f x) :=
      sum_mul_fwdDiff μ (fwdDiff ν g) f
    _ = -(∑ x, f x * fwdDiff ν (bwdDiff μ g) x) := by
      congr 1
      exact Finset.sum_congr rfl (fun x _ ↦ by rw [bwdDiff_fwdDiff_comm, mul_comm])
    _ = ∑ x, bwdDiff ν f x * bwdDiff μ g x := by
      rw [sum_mul_fwdDiff, neg_neg]

theorem sum_maxwell_cross_eq_divergence [∀ μ, NeZero (L μ)] (A : NoncompactGaugeConfig L) :
    (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      fwdDiff μ (fun y ↦ A (y, ν)) x * fwdDiff ν (fun y ↦ A (y, μ)) x) =
       ∑ x : Site4D L, (gaugeDivergence A x) ^ 2 := by
  calc
    (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      fwdDiff μ (fun y ↦ A (y, ν)) x * fwdDiff ν (fun y ↦ A (y, μ)) x) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4D L,
        fwdDiff μ (fun y ↦ A (y, ν)) x * fwdDiff ν (fun y ↦ A (y, μ)) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4D L,
        bwdDiff ν (fun y ↦ A (y, ν)) x * bwdDiff μ (fun y ↦ A (y, μ)) x := by
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      exact sum_fwdDiff_cross μ ν _ _
    _ = ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        bwdDiff ν (fun y ↦ A (y, ν)) x * bwdDiff μ (fun y ↦ A (y, μ)) x := by
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ x : Site4D L, (gaugeDivergence A x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [gaugeDivergence, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun ν _ ↦ mul_comm _ _)

/-- Exact quadratic Maxwell/Hodge identity on the finite torus.  In
Feynman gauge the full quadratic energy is the sum of forward gradient
energies, with harmonic zero modes the only degeneracy. -/
theorem maxwellAction_hodge [∀ μ, NeZero (L μ)] (A : NoncompactGaugeConfig L) :
    maxwellAction A + gaugeFixingAction 1 A =
      (1 / 2 : ℝ) * ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (fwdDiff μ (fun y ↦ A (y, ν)) x) ^ 2 := by
  have hswap : (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (fwdDiff ν (fun y ↦ A (y, μ)) x) ^ 2) =
      ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (fwdDiff μ (fun y ↦ A (y, ν)) x) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  unfold maxwellAction gaugeFixingAction fieldStrength
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hswap, sum_maxwell_cross_eq_divergence]
  ring

/-- A function invariant under every unit shift is constant, because the
coordinate unit shifts generate the product of cyclic groups. -/
theorem site_function_constant_of_fwdDiff_zero [∀ μ, NeZero (L μ)]
    (f : Site4D L → ℝ) (h : ∀ μ x, fwdDiff μ f x = 0) (x y : Site4D L) :
    f x = f y := by
  classical
  have hshift (z : Site4D L) (μ : Fin 4) :
      f (shiftSite z μ) = f z := sub_eq_zero.mp (h μ z)
  have hupdate_nat (z : Site4D L) (μ : Fin 4) (n : ℕ) :
      f (Function.update z μ (z μ + (n : ZMod (L μ)))) = f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : Function.update z μ (z μ + ((n + 1 : ℕ) : ZMod (L μ))) =
          shiftSite (Function.update z μ (z μ + (n : ZMod (L μ)))) μ := by
        ext a
        by_cases ha : a = μ
        · subst a; simp [shiftSite, Nat.cast_succ, add_assoc]
        · simp [shiftSite, ha]
      rw [heq, hshift, ih]
  have hupdate (z : Site4D L) (μ : Fin 4) (t : ZMod (L μ)) :
      f (Function.update z μ t) = f z := by
    have hu := hupdate_nat z μ (t - z μ).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel_left] at hu
    exact hu
  let z (s : Finset (Fin 4)) : Site4D L := fun μ ↦ if μ ∈ s then y μ else x μ
  have hz : ∀ s : Finset (Fin 4), f (z s) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [z]
    | insert a s ha ih =>
      have heq : z (insert a s) = Function.update (z s) a (y a) := by
        ext b
        by_cases hb : b = a
        · subst b; simp [z]
        · simp [z, hb]
      rw [heq, hupdate, ih]
  simpa [z] using (hz Finset.univ).symm

/-- Simultaneous vanishing of curvature and divergence implies that
the link field is harmonic, i.e. constant at each link direction. -/
theorem harmonic_of_fieldStrength_divergence_zero [∀ μ, NeZero (L μ)]
    (A : NoncompactGaugeConfig L)
    (hF : ∀ μ ν x, fieldStrength A μ ν x = 0)
    (hD : ∀ x, gaugeDivergence A x = 0) :
    ∀ μ x y, A (x, μ) = A (y, μ) := by
  have hh := maxwellAction_hodge A
  simp only [maxwellAction, gaugeFixingAction, hF, hD, zero_pow,
    OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero, mul_zero, add_zero] at hh
  have hsum : (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (fwdDiff μ (fun y ↦ A (y, ν)) x) ^ 2) = 0 := by linarith
  have hgrad (ν μ : Fin 4) (x : Site4D L) :
      fwdDiff μ (fun y ↦ A (y, ν)) x = 0 := by
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ sq_nonneg _)).mp hsum
      x (Finset.mem_univ x)
    have hμ := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ ↦
      Finset.sum_nonneg fun ν _ ↦ sq_nonneg _)).mp hx μ (Finset.mem_univ μ)
    have hν := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ ↦ sq_nonneg _)).mp hμ
      ν (Finset.mem_univ ν)
    exact (sq_eq_zero_iff).mp hν
  intro ν x y
  exact site_function_constant_of_fwdDiff_zero (fun z ↦ A (z, ν)) (hgrad ν) x y

/-- The four harmonic coordinates, given by the actual constant-mode
means in the frozen domain definition. -/
def harmonicMean (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun A μ := (∑ x : Site4D L, A (x, μ)) / (Fintype.card (Site4D L) : ℝ)
  map_add' A B := by
    ext μ
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' r A := by
    ext μ
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Inclusion of constant link fields. -/
def harmonicEmbedding (L : Fin 4 → ℕ) :
    (Fin 4 → ℝ) →ₗ[ℝ] NoncompactGaugeConfig L where
  toFun a p := a p.2
  map_add' a b := rfl
  map_smul' r a := rfl

theorem harmonicMean_embedding [∀ μ, NeZero (L μ)] (a : Fin 4 → ℝ) :
    harmonicMean L (harmonicEmbedding L a) = a := by
  ext μ
  change (∑ _ : Site4D L, a μ) / (Fintype.card (Site4D L) : ℝ) = a μ
  have hc : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Exact splitting of the specified non-compact link space into its
harmonic mean and the zero-mean subspace. -/
def harmonicMeanEquiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L ≃ₗ[ℝ]
      (Fin 4 → ℝ) × (harmonicMean L).ker where
  toFun A := (harmonicMean L A, ⟨A - harmonicEmbedding L (harmonicMean L A), by
    change harmonicMean L (A - harmonicEmbedding L (harmonicMean L A)) = 0
    rw [map_sub, harmonicMean_embedding, sub_self]⟩)
  invFun a := harmonicEmbedding L a.1 + a.2
  left_inv A := by dsimp; abel
  right_inv a := by
    have ha : harmonicMean L a.2 = 0 := a.2.property
    apply Prod.ext
    · change harmonicMean L (harmonicEmbedding L a.1 + a.2) = a.1
      rw [map_add, harmonicMean_embedding, ha, add_zero]
    · apply Subtype.ext
      change harmonicEmbedding L a.1 + a.2 -
        harmonicEmbedding L (harmonicMean L (harmonicEmbedding L a.1 + a.2)) = (a.2 : NoncompactGaugeConfig L)
      rw [map_add, harmonicMean_embedding, ha, add_zero]
      abel
  map_add' A B := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply Subtype.ext
      change A + B - harmonicEmbedding L (harmonicMean L (A + B)) =
        A - harmonicEmbedding L (harmonicMean L A) + (B - harmonicEmbedding L (harmonicMean L B))
      rw [map_add, map_add]
      abel
  map_smul' r A := by
    apply Prod.ext
    · exact map_smul _ _ _
    · apply Subtype.ext
      change r • A - harmonicEmbedding L (harmonicMean L (r • A)) =
        r • (A - harmonicEmbedding L (harmonicMean L A))
      rw [map_smul, map_smul, smul_sub]

/-- The frozen zero-mode domain restricts exactly the four mean coordinates. -/
theorem zeroModeDomain_iff_harmonicMean [∀ μ, NeZero (L μ)] (e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    A ∈ zeroModeDomain L e₀ ↔
      ∀ μ : Fin 4, harmonicMean L A μ ∈ Set.Ico 0 (2 * Real.pi / (e₀ * (L μ : ℝ))) :=
  Iff.rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
