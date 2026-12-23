module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction

/-!
# Center-sheet insertions in Wilson expectations

We compute the Radon–Nikodym insertion pointwise. Reflection moves its support
with the geometric plaquette involution. Disjoint insertions multiply by symmetric
difference, whereas a single insertion squared need not equal one pointwise.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Local formula: twisting costs exactly one fundamental trace per twisted plaquette. -/
theorem insertion_eq_exp (β : ℝ) (t : Plaquette4D L → Bool) (U : GaugeConfig 2 L) :
    insertion β t U = Real.exp (-β * ∑ p : Plaquette4D L,
      if t p then (plaquetteHolonomy U p).1.trace.re else 0) := by
  unfold insertion twistedWeight boltzmannWeight wilsonAction
  rw [← Real.exp_sub]
  congr 1
  push_cast
  rw [show -(β * ∑ p : Plaquette4D L, (1 - (flip (t p) (plaquetteHolonomy U p)).1.trace.re / 2))
      - -(β * ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / 2)) =
      -β * ((∑ p : Plaquette4D L, (1 - (flip (t p) (plaquetteHolonomy U p)).1.trace.re / 2))
       - ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / 2)) by ring,
      ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  cases t p <;> simp; ring

theorem insertion_disjoint_mul (β : ℝ) (s t : Plaquette4D L → Bool)
    (hd : ∀ p, s p = true → t p = false) (U : GaugeConfig 2 L) :
    insertion β s U * insertion β t U = insertion β (fun p => s p ^^ t p) U := by
  simp only [insertion_eq_exp, ← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  cases hs : s p <;> cases ht : t p <;> simp_all

/-- A reflected insertion is the insertion on the reflected stack. -/
theorem insertion_siteReflect (β : ℝ) (t : Plaquette4D L → Bool) (U : GaugeConfig 2 L) :
    insertion β t (siteReflectConfig U) = insertion β (fun p => t (reflectPlaquette p)) U := by
  simp only [insertion_eq_exp, plaquetteHolonomy_siteReflectConfig_re_trace]
  congr 2
  let e : Plaquette4D L ≃ Plaquette4D L :=
    ⟨reflectPlaquette, reflectPlaquette, reflectPlaquette_involutive, reflectPlaquette_involutive⟩
  exact Fintype.sum_equiv e _ _ (fun p => by
    change (if t p then _ else _) = (if t (reflectPlaquette (reflectPlaquette p)) then _ else _)
    rw [reflectPlaquette_involutive]; rfl)

/-- Inserted expectations transport any observable, including ones odd under a sheet change. -/
theorem expectation_insertion_change (β : ℝ) (t : Plaquette4D L → Bool) (s : Link4D L → Bool)
    (F : GaugeConfig 2 L → ℝ) :
    wilsonExpectation 2 L β (fun U => insertion β t U * F U) =
    wilsonExpectation 2 L β (fun U => insertion β (fun p => t p ^^ boundarySign s p) U *
      F (flipConfig s U)) := by
  let c : GaugeConfig 2 L := fun e => signElement (s e)
  have cancel (u : Plaquette4D L → Bool) (U : GaugeConfig 2 L) (f : ℝ) :
      insertion β u U * f * boltzmannWeight β U = twistedWeight β u U * f := by
    unfold insertion
    field_simp [(boltzmannWeight_pos β U).ne']
  simp only [wilsonExpectation, cancel]
  congr 1
  simp_rw [← twistedWeight_flipConfig β t s]
  exact (integral_mul_left_eq_self (μ := configHaar 2 L)
    (fun U => twistedWeight β t U * F U) c).symm

/-- Without normalizing by the twisted partition, reflection preserves the inserted integral. -/
theorem expectation_siteReflect (β : ℝ) (F : GaugeConfig 2 L → ℝ) :
    wilsonExpectation 2 L β (fun U => F (siteReflectConfig U)) =
    wilsonExpectation 2 L β F := by
  unfold wilsonExpectation
  congr 1
  have h := (measurePreserving_siteReflectConfig 2 L).integral_comp'
    (fun U => F U * boltzmannWeight β U)
  change (∫ U, F (siteReflectConfig U) * boltzmannWeight β (siteReflectConfig U) ∂configHaar 2 L) = _ at h
  simpa only [boltzmannWeight, wilsonAction_siteReflectConfig] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
