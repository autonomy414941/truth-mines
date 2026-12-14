module

public import TruthMines.DigitFields.Rescaling
public import TruthMines.LowComplexityNumbers.TailError

/-!
# Parameters of sublinear logarithmic height

Allowing these rational coefficients makes it possible to measure the
error in an algebraic approximation after a change of scale.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

def Light [Sampling] (x : ℕ → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along, height (x n) ≤ ε * n

theorem Light.moderate [Sampling] {x : ℕ → ℚ} (h : Light x) : Moderate x :=
  ⟨1,one_pos,h 1 one_pos⟩

namespace Dilation

variable {σ τ : Sampling} {D : ℝ} (f : Dilation σ τ D) {x : ℕ → ℚ}

theorem moderate (h : @Moderate ℚ _ σ _ x) :
    @Moderate ℚ _ τ _ (x ∘ f.index) := by
  obtain ⟨H,hH,h⟩ := h
  have := f.pos
  refine ⟨D*H+1,by positivity,?_⟩
  filter_upwards [f.tendsto.eventually h,f.change (lt_add_one (D*H))] with n hn hc
  exact hn.trans hc

theorem light (h : @Light σ x) : @Light τ (x ∘ f.index) := by
  intro ε hε
  have hD := f.pos
  have he : D * (ε/2 / D) < ε := by
    rw [mul_div_cancel₀ _ hD.ne']
    linarith
  filter_upwards [f.tendsto.eventually (h (ε/2/D) (by positivity)),f.change he] with n hn hc
  exact hn.trans hc

theorem power {a : ℚ} (h : x ∈ @powers ℚ _ _ σ a) :
    x ∘ f.index ∈ @powers ℚ _ _ τ a := by
  refine ⟨⟨f.moderate h.1.1,fun _ => h.1.2.1 _,?_⟩,fun _ => h.2 _⟩
  filter_upwards [h.1.2.2] with v hv n
  exact hv _

theorem hom_value (h : @Moderate ℚ _ σ _ x) :
    f.hom (@value σ x) = @value τ (x ∘ f.index) := by
  rw [@value_def σ _ h,@value_def τ _ (f.moderate h)]
  rfl

end Dilation

end TruthMines.DigitFields
