module

public import TruthMines.PlaquetteInfrared.Spin

/-!
# Simultaneous replacement of finitely many links
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer
open scoped Matrix

variable {D I : Type}

def turn [DecidableEq D] (d : D) (r : Spin) (x : Spins D) : Spins D :=
  Function.update x d (r * x d)

theorem turn_cont [DecidableEq D] (d : D) (r : Spin) : Continuous (turn d r) :=
  (continuous_update d).comp (continuous_id.prodMk (continuous_const.mul (continuous_apply d)))

/-- Simultaneous substitution at a list of distinct links. -/
def patch (e : I ↪ D) (x : Spins D) (y : Spins I) (d : D) : Spin := by
  classical
  exact if h : ∃ i, e i = d then y h.choose else x d

namespace patch

variable (e : I ↪ D) (x : Spins D) (y : Spins I)

@[simp] theorem inside (i : I) : patch e x y (e i) = y i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [patch, dite_eq_left h, e.injective h.choose_spec]

theorem outside {d : D} (h : ∀ i, e i ≠ d) : patch e x y d = x d := by
  rw [patch, dite_eq_right (not_exists.mpr h)]

theorem cont {A : Type} [TopologicalSpace A] {x : A → Spins D} {y : A → Spins I}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun a => patch e (x a) (y a) := by
  apply continuous_pi
  intro d
  by_cases h : ∃ i, e i = d
  · obtain ⟨i,rfl⟩ := h
    simp only [inside]
    exact (continuous_apply i).comp hy
  · simp only [outside e _ _ (not_exists.mp h)]
    exact (continuous_apply d).comp hx

@[simp] theorem overwrite (z : Spins I) : patch e (patch e x y) z = patch e x z := by
  funext d
  by_cases h : ∃ i, e i = d
  · obtain ⟨i,rfl⟩ := h
    simp
  · simp only [outside e _ _ (not_exists.mp h)]

@[simp] theorem same : patch e x (x ∘ e) = x := by
  funext d
  by_cases h : ∃ i, e i = d
  · obtain ⟨i,rfl⟩ := h
    simp
  · exact outside e _ _ (not_exists.mp h)

def act (e : I ↪ D) (r : Spins I) (x : Spins D) := patch e x (r * (x ∘ e))

theorem act_cont {A : Type} [TopologicalSpace A] {r : A → Spins I} {x : A → Spins D}
    (hr : Continuous r) (hx : Continuous x) : Continuous fun a => act e (r a) (x a) :=
  cont e hx (hr.mul (continuous_pi fun i => (continuous_apply (e i)).comp hx))

theorem act_one : act e 1 x = x := by rw [act, one_mul, same]

theorem act_insert [DecidableEq D] [DecidableEq I] (i : I) :
    act e y x = act e (Function.update y i 1) (turn (e i) (y i) x) := by
  funext d
  unfold act
  by_cases h : ∃ j, e j = d
  · obtain ⟨j,rfl⟩ := h
    by_cases hj : j = i
    · subst j
      simp [turn]
    · simp [turn, Function.update_of_ne hj, Function.update_of_ne (e.injective.ne hj)]
  · have hi := not_exists.mp h
    rw [outside e _ _ hi, outside e _ _ hi, turn, Function.update_of_ne (Ne.symm (hi i))]

end patch

/-- Removing the indicated log weight makes a left link rotation invisible. -/
def Balanced [DecidableEq D] (μ : Measure (Spins D)) (A : Spins D → ℝ) (d : D) : Prop :=
  ∀ r (F : Spins D → ℝ), Continuous F →
    (∫ x, Real.exp (-A x) * F (turn d r x) ∂μ) = ∫ x, Real.exp (-A x) * F x ∂μ

namespace Balanced

variable [DecidableEq D] {μ : Measure (Spins D)} {A B : Spins D → ℝ}

theorem replace {d : D} (h : Balanced μ A d) (ha : Continuous A) (hb : Continuous B)
    (he : ∀ r x, A (turn d r x) - B (turn d r x) = A x - B x) : Balanced μ B d := by
  intro r F hf
  have hh := h r (fun x => Real.exp (A x - B x) * F x)
    ((Real.continuous_exp.comp (ha.sub hb)).mul hf)
  simpa only [he, ← mul_assoc, ← Real.exp_add, ← add_sub_assoc, neg_add_cancel, zero_sub] using hh

variable [Fintype I] (e : I ↪ D)

theorem many (h : ∀ i, Balanced μ A (e i)) (F : Spins D → ℝ) (hf : Continuous F)
    (r : Spins I) :
    (∫ x, Real.exp (-A x) * F (patch.act e r x) ∂μ) = ∫ x, Real.exp (-A x) * F x ∂μ := by
  classical
  suffices ∀ s : Finset I, ∀ y : Spins I, (∀ i ∉ s, y i = 1) →
      (∫ x, Real.exp (-A x) * F (patch.act e y x) ∂μ) =
        ∫ x, Real.exp (-A x) * F x ∂μ from this .univ r (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    have he : y = 1 := funext fun i => hy i (by simp)
    simp only [he, patch.act_one]
  | @insert i s hi ih =>
    intro y hy
    have hz (j : I) (hj : j ∉ s) : Function.update y i 1 j = 1 := by
      by_cases he : j = i
      · subst j
        simp
      · rw [Function.update_of_ne he, hy j (by simp [he,hj])]
    have hc : Continuous fun x => F (patch.act e (Function.update y i 1) x) :=
      hf.comp (patch.act_cont e continuous_const continuous_id)
    simp_rw [patch.act_insert e _ y i]
    exact (h i (y i) _ hc).trans (ih _ hz)

variable [Countable D] [IsProbabilityMeasure μ]

/-- Expose an entire finite set at once, keeping the exterior inside the
outer integral. The measure in the inner integral is product Haar. -/
theorem resample (h : ∀ i, Balanced μ A (e i)) (ha : Continuous A)
    (F : Spins D → ℝ) (hf : Continuous F) :
    (∫ x, F x ∂μ) =
      ∫ x, Real.exp (-A x) * (∫ y, Real.exp (A (patch e x y)) * F (patch e x y) ∂spinLaw I) ∂μ := by
  let G (x : Spins D) := Real.exp (A x) * F x
  have hg : Continuous G := (Real.continuous_exp.comp ha).mul hf
  have hi : Integrable (Function.uncurry fun x r => Real.exp (-A x) * G (patch.act e r x))
      (μ.prod (spinLaw I)) :=
    int_of_cont ((Real.continuous_exp.comp (ha.comp continuous_fst).neg).mul
      (hg.comp (patch.act_cont e continuous_snd continuous_fst)))
  have hz (x : Spins D) : (∫ y, G (patch e x y) ∂spinLaw I) =
      ∫ r, G (patch.act e r x) ∂spinLaw I :=
    (integral_mul_right_eq_self (fun y => G (patch e x y)) (x ∘ e)).symm
  change (∫ x, F x ∂μ) = ∫ x, Real.exp (-A x) * (∫ y, G (patch e x y) ∂spinLaw I) ∂μ
  simp_rw [hz, ← integral_const_mul]
  rw [integral_integral_swap hi]
  simp_rw [many e h G hg]
  simp only [integral_const, probReal_univ, one_smul, G, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

end Balanced

end TruthMines.PlaquetteInfrared
