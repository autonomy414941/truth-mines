module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourChanges

/-!
# The four-link Haar resampling identity

The conditional inequality will be used only at fixed exterior fields.
No measurable global choice of staple poles is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open _root_.MeasureTheory WilsonGradient WilsonCorner

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

abbrev G := SUN 2
abbrev Config (L : Fin 4 → ℕ) := GaugeConfig 2 L

variable (p : Plaquette4D L)

def fill (U : Config L) (a b c d : G) :=
  Function.update
    (Function.update
      (Function.update
        (Function.update U (plaquetteEdge p 0) a) (plaquetteEdge p 1) b)
      (plaquetteEdge p 2) c)
    (plaquetteEdge p 3) d

omit [∀ i, NeZero (L i)] in
theorem fill_outside (U : Config L) (a b c d : G) : Outside p U (fill p U a b c d) := by
  intro e he
  have hn (i : Fin 4) : e ≠ plaquetteEdge p i := fun h => he ⟨i,h.symm⟩
  simp only [fill,Function.update_of_ne (hn _)]

theorem fill_read (hL : ∀ d, 2 ≤ L d) (U : Config L) (a b c d : G) (i : Fin 4) :
    fill p U a b c d (plaquetteEdge p i) = ![a,b,c,d] i := by
  have h := edges_inj hL p
  have hh (i j : Fin 4) (he : i ≠ j) := h.ne he
  fin_cases i <;>
    simp [fill,Function.update_of_ne (hh 0 1 (by decide)),
      Function.update_of_ne (hh 0 2 (by decide)),Function.update_of_ne (hh 0 3 (by decide)),
      Function.update_of_ne (hh 1 2 (by decide)),Function.update_of_ne (hh 1 3 (by decide)),
      Function.update_of_ne (hh 2 3 (by decide))]

theorem fill_face (hL : ∀ d, 2 ≤ L d) (U : Config L) (a b c d : G) :
    plaquetteHolonomy (fill p U a b c d) p = a * b * c⁻¹ * d⁻¹ := by
  let V := fill p U a b c d
  change V (plaquetteEdge p 0) * V (plaquetteEdge p 1) *
    (V (plaquetteEdge p 2))⁻¹ * (V (plaquetteEdge p 3))⁻¹ = _
  simp only [V,fill_read p hL]
  rfl

def avg (e : Link4D L) (F : C(Config L, ℝ)) : C(Config L, ℝ) where
  toFun U := ∫ a, F (Function.update U e a) ∂sunHaar 2
  continuous_toFun := by
    have h := continuous_parametric_integral_of_continuous (μ := sunHaar 2)
      (f := fun (U : Config L) a => F (Function.update U e a))
      (F.continuous.comp (continuous_update (A := fun _ : Link4D L => G) e)) isCompact_univ
    simp only [setIntegral_univ] at h
    exact h

theorem avg_integral (e : Link4D L) (F : C(Config L, ℝ)) :
    (∫ U, avg e F U ∂configHaar 2 L) = ∫ U, F U ∂configHaar 2 L := by
  have hu (U : Config L) (a : G) : Function.update U e (a * U e) = turn e a * U := by
    funext j
    by_cases hj : j = e
    · subst j; rw [turn_self,Function.update_self]
    · rw [turn_other hj,Function.update_of_ne hj]
  have he (U : Config L) : avg e F U = ∫ a, F (turn e a * U) ∂sunHaar 2 := by
    change (∫ a, F (Function.update U e a) ∂sunHaar 2) = _
    rw [← integral_mul_right_eq_self (μ := sunHaar 2)
      (fun a => F (Function.update U e a)) (U e)]
    simp_rw [hu]
  have h : Continuous (fun z : Config L × G => F (turn e z.2 * z.1)) :=
    F.continuous.comp (((continuous_turn e).comp continuous_snd).mul continuous_fst)
  have hi := h.integrable_of_hasCompactSupport (μ := (configHaar 2 L).prod (sunHaar 2))
    (HasCompactSupport.of_compactSpace _)
  have hw (a : G) : (∫ U, F (turn e a * U) ∂configHaar 2 L) = ∫ U, F U ∂configHaar 2 L :=
    integral_mul_left_eq_self F (turn e a)
  simp_rw [he]
  rw [integral_integral_swap hi]
  simp [hw]

def four (F : C(Config L, ℝ)) :=
  avg (plaquetteEdge p 0) (avg (plaquetteEdge p 1)
    (avg (plaquetteEdge p 2) (avg (plaquetteEdge p 3) F)))

theorem four_apply (F : C(Config L, ℝ)) (U : Config L) :
    four p F U = ∫ a, ∫ b, ∫ c, ∫ d, F (fill p U a b c d)
      ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2 := rfl

theorem four_integral (F : C(Config L, ℝ)) :
    (∫ U, four p F U ∂configHaar 2 L) = ∫ U, F U ∂configHaar 2 L := by
  simp only [four, avg_integral]

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
