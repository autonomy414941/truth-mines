module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Infinite hypercubic lattice geometry for any gauge group

The site and link types and the two elementary site operations are promoted from the
existing Wilson plaquette formalization. Translation, site reflection, and gauge change
are independent of the choice of gauge group and of any probability law or coupling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory


/-- Infinite 4D hypercubic lattice sites `ℤ⁴ := Fin 4 → ℤ`. -/
abbrev SiteZ4 := Fin 4 → ℤ

/-- Directed links `(x, μ)` on `ℤ⁴`. -/
abbrev LinkZ4 := SiteZ4 × Fin 4

/-- Link fields, independent of the structure group or any measure. -/
abbrev LinkField (G : Type*) := LinkZ4 → G

/-- Forward unit lattice shift `x + e_μ` on `ℤ⁴`. -/
def shiftSiteZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  Function.update x μ (x μ + 1)

/-- Euclidean time-axis site `(r, 0, 0, 0) ∈ ℤ⁴` for `r : ℕ`. -/
def timeAxisSiteZ4 (r : ℕ) : SiteZ4 :=
  fun μ => if μ = 0 then (r : ℤ) else 0

def timeSite (j : ℤ) (x : SiteZ4) : SiteZ4 := Function.update x 0 (x 0+j)

def reflectSite (x : SiteZ4) : SiteZ4 := Function.update x 0 (-(x 0))

theorem timeSite_zero (x : SiteZ4) : timeSite 0 x = x := by simp [timeSite]

theorem timeSite_add (j k : ℤ) (x : SiteZ4) : timeSite j (timeSite k x) = timeSite (j+k) x := by
  ext i
  by_cases h : i = 0
  · subst h; simp [timeSite, add_assoc, add_comm]
  · simp [timeSite, Function.update_of_ne h]

theorem reflectSite_reflectSite (x : SiteZ4) : reflectSite (reflectSite x) = x := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite]
  · simp [reflectSite, Function.update_of_ne h]

theorem reflectSite_timeSite (j : ℤ) (x : SiteZ4) :
    reflectSite (timeSite j x) = timeSite (-j) (reflectSite x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite, timeSite]; ring
  · simp [reflectSite, timeSite, Function.update_of_ne h]

variable {G : Type*}

/-- Actual translation of configurations; positive observation times move further forward. -/
def translate (j : ℤ) (ω : LinkField G) : LinkField G :=
  fun e => ω (timeSite j e.1, e.2)

theorem continuous_translate [TopologicalSpace G] (j : ℤ) : Continuous (translate (G := G) j) :=
  continuous_pi fun e => continuous_apply (timeSite j e.1, e.2)

@[simp] theorem translate_zero (ω : LinkField G) : translate 0 ω = ω := by
  funext e; rcases e with ⟨x,i⟩; simp [translate, timeSite_zero]

theorem translate_add (j k : ℤ) (ω : LinkField G) :
    translate j (translate k ω) = translate (j+k) ω := by
  funext e; simp [translate, timeSite_add, add_comm]

def translation [MeasurableSpace G] (j : ℤ) : LinkField G ≃ᵐ LinkField G where
  toFun := translate j
  invFun := translate (-j)
  left_inv ω := by rw [translate_add, neg_add_cancel, translate_zero]
  right_inv ω := by rw [translate_add, add_neg_cancel, translate_zero]
  measurable_toFun := Measurable.of_eval (fun e => measurable_pi_apply (timeSite j e.1, e.2))
  measurable_invFun := Measurable.of_eval (fun e => measurable_pi_apply (timeSite (-j) e.1, e.2))

/-- Site reflection, including orientation change and inversion of each temporal link. -/
def reflection [Inv G] (ω : LinkField G) : LinkField G := fun e =>
  if e.2 = 0 then (ω (timeSite (-1) (reflectSite e.1), e.2))⁻¹ else ω (reflectSite e.1, e.2)

theorem continuous_reflection [Inv G] [TopologicalSpace G] [ContinuousInv G] : Continuous (reflection (G := G)) := by
  refine continuous_pi fun e => ?_
  by_cases h : e.2 = 0
  · simp only [reflection, h, ite_true]
    exact (continuous_apply (timeSite (-1) (reflectSite e.1), (0 : Fin 4)) :
      Continuous (fun ω : LinkField G =>
        ω (timeSite (-1) (reflectSite e.1), 0))).inv
  · simp only [reflection, h, ite_false]
    exact continuous_apply (reflectSite e.1, e.2)

theorem reflection_involutive [Group G] : Function.Involutive (reflection (G := G)) := by
  intro ω; funext e; rcases e with ⟨x,i⟩
  by_cases h : i = 0
  · subst i; simp [reflection, reflectSite_timeSite, reflectSite_reflectSite, timeSite_add,
      timeSite_zero]
  · simp [reflection, h, reflectSite_reflectSite]

theorem measurable_reflection [Inv G] [MeasurableSpace G] [MeasurableInv G] : Measurable (reflection (G := G)) := by
  refine Measurable.of_eval fun e => ?_
  by_cases h : e.2 = 0
  · simp only [reflection, h, ite_true]
    exact (measurable_pi_apply (timeSite (-1) (reflectSite e.1), (0 : Fin 4)) :
      Measurable (fun ω : LinkField G => ω (timeSite (-1) (reflectSite e.1), 0))).inv
  · simp only [reflection, h, ite_false]
    exact measurable_pi_apply (reflectSite e.1, e.2)

def reflectedEquiv [Group G] [MeasurableSpace G] [MeasurableInv G] : LinkField G ≃ᵐ LinkField G where
  toFun := reflection
  invFun := reflection
  left_inv := reflection_involutive
  right_inv := reflection_involutive
  measurable_toFun := measurable_reflection
  measurable_invFun := measurable_reflection

theorem translate_reflection [Inv G] (j : ℤ) (ω : LinkField G) :
    translate j (reflection ω) = reflection (translate (-j) ω) := by
  funext e
  by_cases h : e.2 = 0
  · simp [translate, reflection, h, reflectSite_timeSite, timeSite_add, add_comm]
  · simp [translate, reflection, h, reflectSite_timeSite]

/-- Local gauge transformation of a link field by arbitrary site group elements. -/
def gaugeTransformZ4 [Group G] (g : SiteZ4 → G) (ω : LinkField G) : LinkField G :=
  fun e => g e.1 * ω e * (g (shiftSiteZ4 e.1 e.2))⁻¹

theorem timeSite_shiftSiteZ4 (j : ℤ) (x : SiteZ4) (i : Fin 4) :
    timeSite j (shiftSiteZ4 x i) = shiftSiteZ4 (timeSite j x) i := by
  ext k
  by_cases hi : i = 0
  · subst i
    by_cases hk : k = 0
    · subst k; simp [timeSite, shiftSiteZ4]; ring
    · simp [timeSite, shiftSiteZ4, Function.update_of_ne hk]
  · by_cases hk : k = 0
    · subst k; simp [timeSite, shiftSiteZ4, Function.update_of_ne (Ne.symm hi)]
    · by_cases hki : k = i
      · subst k; simp [timeSite, shiftSiteZ4, Function.update_of_ne hi]
      · simp [timeSite, shiftSiteZ4, Function.update_of_ne hk, Function.update_of_ne hki]

theorem translate_gauge [Group G] (j : ℤ) (g : SiteZ4 → G) (u : LinkField G) :
    translate j (gaugeTransformZ4 g u) = gaugeTransformZ4 (g ∘ timeSite j) (translate j u) := by
  funext e
  simp [gaugeTransformZ4, translate, timeSite_shiftSiteZ4]

end TruthMines.Core.MeasureTheory.GaugeTheory
