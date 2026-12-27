module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Projecting a plaquette by integrating one of its two corner links

All variables below use the actual four-dimensional Haar product.
The link can be chosen separately for each test against the projection.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner

open _root_.MeasureTheory SU2WilsonBessel WilsonGradient WilsonPolymer

theorem mean_zero : (∫ g, halfTrace g ∂sunHaar 2) = 0 := by
  have h := integral_spinCharacter_mul 1 0
  simp [spinCharacter_one,spinCharacter_zero] at h
  unfold halfTrace
  rw [integral_div, h, zero_div]

theorem mean_sq : (∫ g, halfTrace g ^ 2 ∂sunHaar 2) = 1/4 := by
  have h := integral_spinCharacter_mul 1 1
  simp only [spinCharacter_one, ite_true, ← sq] at h
  simp only [halfTrace, div_pow]
  rw [integral_div, h]
  norm_num

variable {L : Fin 4 → ℕ}

def u (p : Plaquette4D L) (U : GaugeConfig 2 L) := halfTrace (plaquetteHolonomy U p)

theorem continuous_u (p : Plaquette4D L) : Continuous (u p) :=
  continuous_halfTrace.comp (continuous_plaquetteHolonomy p)

def turn (e : Link4D L) (a : SUN 2) : GaugeConfig 2 L :=
  fun j => if j=e then a else 1

theorem turn_self (e : Link4D L) (a : SUN 2) (U : GaugeConfig 2 L) :
    (turn e a * U) e = a * U e := by simp [turn]

theorem turn_other {e j : Link4D L} (h : j ≠ e) (a : SUN 2) (U : GaugeConfig 2 L) :
    (turn e a * U) j = U j := by simp [turn,h]

theorem continuous_turn (e : Link4D L) : Continuous (turn e) := by
  apply continuous_pi
  intro j
  by_cases he : j = e <;> simp [turn,he] <;> fun_prop

/-- Invariance under left rotation of a specified link. -/
def Fixed (e : Link4D L) (f : GaugeConfig 2 L → ℝ) : Prop :=
  ∀ a U, f (turn e a * U) = f U

theorem Fixed.mul {e : Link4D L} {f g : GaugeConfig 2 L → ℝ}
    (hf : Fixed e f) (hg : Fixed e g) : Fixed e (fun U => f U * g U) :=
  fun a U => by simp only [hf a U, hg a U]

variable [∀ i, NeZero (L i)]

theorem fixed_u {p : Plaquette4D L} {e : Link4D L} (h : ∀ i, plaquetteEdge p i ≠ e) :
    Fixed e (u p) := by
  intro a U
  exact congrArg halfTrace
    (plaquetteHolonomy_eq_of_edge_agreement p (fun i => turn_other (h i) a U))

theorem turn_mean (hL : ∀ i, 2 ≤ L i) {p : Plaquette4D L} {e : Link4D L}
    (he : e ∈ tips p) (F : ℝ → ℝ) (U : GaugeConfig 2 L) :
    (∫ g : SUN 2, F (u p (turn e g * U)) ∂sunHaar 2) =
      ∫ g : SUN 2, F (halfTrace g) ∂sunHaar 2 := by
  obtain ⟨⟨x,a,b⟩,hab⟩ := p
  have ha := shift_ne hL x a
  have hb := shift_ne hL x b
  have hn := ne_of_lt hab
  rcases Finset.mem_insert.mp he with h|h
  · subst e
    have hu (g : SUN 2) :
        u (L:=L) ⟨(x,a,b),hab⟩ (turn (x,a) g * U) =
          halfTrace (g * plaquetteHolonomy U ⟨(x,a,b),hab⟩) := by
      simp [u,plaquetteHolonomy,turn,ha,hb,hn.symm,mul_assoc]
    simp only [left, hu]
    exact integral_mul_right_eq_self (fun g => F (halfTrace g)) _
  · have hh := Finset.mem_singleton.mp h
    subst e
    have hu (g : SUN 2) :
        u (L:=L) ⟨(x,a,b),hab⟩ (turn (x,b) g * U) =
          halfTrace (plaquetteHolonomy U ⟨(x,a,b),hab⟩ * g⁻¹) := by
      simp [u,plaquetteHolonomy,turn,ha,hb,hn,mul_assoc]
    simp only [right, hu]
    rw [integral_inv_eq_self
      (fun g => F (halfTrace (plaquetteHolonomy U ⟨(x,a,b),hab⟩ * g))) (sunHaar 2)]
    exact integral_mul_left_eq_self (fun g => F (halfTrace g)) _

theorem project (hL : ∀ i, 2 ≤ L i) {p : Plaquette4D L} {e : Link4D L}
    (he : e ∈ tips p) {f : GaugeConfig 2 L → ℝ} (hf : Continuous f) (hg : Fixed e f)
    (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ U, f U * F (u p U) ∂configHaar 2 L) =
      (∫ U, f U ∂configHaar 2 L) * ∫ a, F (halfTrace a) ∂sunHaar 2 := by
  let t := fun (a : SUN 2) U => turn e a * U
  let k := fun (a : SUN 2) U => f (t a U) * F (u p (t a U))
  have ht : Continuous (Function.uncurry t) :=
    ((continuous_turn e).comp continuous_fst).mul continuous_snd
  have hk : Continuous (Function.uncurry k) :=
    (hf.comp ht).mul (hF.comp ((continuous_u p).comp ht))
  have hi : Integrable (Function.uncurry k) ((sunHaar 2).prod (configHaar 2 L)) :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (a : SUN 2) : (∫ U, k a U ∂configHaar 2 L) =
      (∫ U, f U * F (u p U) ∂configHaar 2 L) :=
    integral_mul_left_eq_self (fun U => f U * F (u p U)) (turn e a)
  have hw (U : GaugeConfig 2 L) : (∫ a, k a U ∂sunHaar 2) =
      f U * ∫ a, F (halfTrace a) ∂sunHaar 2 := by
    simp only [k,t,hg _ U]
    rw [integral_const_mul, turn_mean hL he F U]
  have hw' := integral_integral_swap hi
  simp only [hb, hw, integral_mul_const, integral_const, probReal_univ, one_smul] at hw'
  exact hw'

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner
