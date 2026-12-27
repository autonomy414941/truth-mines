module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettIntegrate
import Mathlib.Tactic

/-!
# Sewing under a measure preserving interchange

Only two of the four unnormalized partition masses are needed. The
integrability of both ordinary products follows from their nonzero
masses. The remaining integrals follow by domination.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

structure Stage {X : Type*} [MeasurableSpace X] (μ : Measure X) (τ : X ≃ᵐ X)
    (a c : X → ℝ) (A B : ℝ) : Prop where
  meas : MeasurePreserving τ μ μ
  swap : Function.Involutive τ
  left : Measurable a
  right : Measurable c
  pos : ∀ x, 0 < a x
  pos' : ∀ x, 0 < c x
  small : 0 < A
  large : 0 < B
  same : (∫ x, a x*c x ∂μ) = A
  other : (∫ x, a x*c (τ x) ∂μ) = B

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a c : X → ℝ} {A B : ℝ} {τ : X ≃ᵐ X}

local notation "b" => (a ∘ τ)
local notation "d" => (c ∘ τ)
local notation "E" => moment μ a b c d
local notation "F" => apply4 a b c d

namespace Stage

private theorem int {f : X → ℝ} {r : ℝ} (h : 0 < r) (he : (∫ x, f x ∂μ) = r) :
    Integrable f μ := by
  by_contra hn
  exact h.ne' (he.symm.trans (integral_undef hn))

theorem fixed (h : Stage μ τ a c A B) : Integrable (fun x => a x*c x) μ :=
  int h.small h.same

theorem moved (h : Stage μ τ a c A B) : Integrable (fun x => a x*d x) μ :=
  int h.large h.other

theorem across (h : Stage μ τ a c A B) : (∫ x, b x*c x ∂μ) = B := by
  have hh := h.meas.integral_comp' (fun x => a x*c (τ x))
  simp only [show ∀ x, τ (τ x) = x from h.swap] at hh
  exact hh.trans h.other

theorem copies (h : Stage μ τ a c A B) : (∫ x, b x*d x ∂μ) = A :=
  (h.meas.integral_comp' (fun x => a x*c x)).trans h.same

theorem pairing (h : Stage μ τ a c A B) : Pairing μ a b c d A B := by
  have ho : (∫ x, a x*d x ∂μ) = B := h.other
  have i₁ := h.fixed
  have i₂ := h.moved
  have i₃ := int h.large h.across
  have i₄ := int h.small h.copies
  have hi : Integrable (fun x => a x*c x+b x*d x) μ := i₁.add i₄
  have hj : Integrable (fun x => a x*d x+b x*c x) μ := i₂.add i₃
  have hv : F volume = fun x => ((a x*c x+b x*d x)+(a x*d x+b x*c x))/2 := by
    ext x
    unfold apply4 volume
    ring
  have hk : Integrable (F volume) μ := by rw [hv];exact (hi.add hj).div_const 2
  have hm := h.left
  have hn := h.right
  have hm' : Measurable b := hm.comp τ.measurable
  have hn' : Measurable d := hn.comp τ.measurable
  have hb (x : X) := bounds (h.pos x) (h.pos (τ x)) (h.pos' x) (h.pos' (τ x))
  refine ⟨h.pos,fun x => h.pos (τ x),h.pos',fun x => h.pos' (τ x),h.large,
    ?_,?_,hj,hk,?_,?_,?_⟩
  · unfold moment
    rw [hv,integral_div,integral_add hi hj,integral_add i₁ i₄,integral_add i₂ i₃,
      h.same,ho,h.across,h.copies]
    ring
  · rw [integral_add i₂ i₃,ho,h.across]
    ring
  · apply hk.mono' (by unfold apply4 first harm; fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      simp only [apply4,Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((hb x).1.1)]
      exact (hb x).1.2
  · apply hk.mono' (by unfold apply4 second harm; fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      simp only [apply4,Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((hb x).2.1.1)]
      exact (hb x).2.1.2
  apply hk.mono' (by unfold apply4 joint harm; fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    simp only [apply4,Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((hb x).2.2.1)]
    exact (hb x).2.2.2.2.1.trans (hb x).1.2

theorem close (h : Stage μ τ a c A B) (hi : Integrable (fun x => (a x-c x)^2) μ)
    (he : (∫ x, (a x-c x)^2 ∂μ) ≤ 5e-9*B) : E gap ≤ 2e-8*B := by
  have hj : Integrable (fun x => (b x-d x)^2) μ := h.meas.integrable_comp_of_integrable hi
  have hh := integral_mono (μ := μ) h.pairing.split.1 ((hi.add hj).const_mul 2)
    (fun x => (gap_bounds (h.pos x) (h.pos (τ x)) (h.pos' x) (h.pos' (τ x))).2)
  have hs : (∫ x, (b x-d x)^2 ∂μ) = ∫ x, (a x-c x)^2 ∂μ :=
    h.meas.integral_comp' (fun x => (a x-c x)^2)
  change E gap ≤ ∫ x, 2*((a x-c x)^2+(b x-d x)^2) ∂μ at hh
  rw [integral_const_mul,integral_add hi hj,hs] at hh
  linarith only [hh,he]

theorem paired_price (h : Stage μ τ a c A B)
    (hc : A ≤ 1.004933^2*B)
    (ha : Integrable (fun x => (a x)^2) μ) (hb : Integrable (fun x => (c x)^2) μ)
    (h₁ : (1-1e-9)^2*(∫ x, (a x)^2 ∂μ) ≤ A)
    (h₂ : (1-1e-9)^2*(∫ x, (c x)^2 ∂μ) ≤ A) :
    Prices (A/B) (E first/B) (E second/B) (E joint/B) := by
  apply h.pairing.result hc
  have he : (fun x => (a x-c x)^2) = fun x => (a x)^2+(c x)^2-2*(a x*c x) := by
    ext
    ring
  have hi : Integrable (fun x => (a x)^2+(c x)^2) μ := ha.add hb
  apply h.close
  · rw [he]
    exact hi.sub (h.fixed.const_mul 2)
  change (∫ x, (fun x => (a x-c x)^2) x ∂μ) ≤ _
  rw [he,integral_sub hi (h.fixed.const_mul 2),integral_add ha hb,integral_const_mul,h.same]
  linarith only [h₁,h₂,hc,h.large]

end Stage

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett
