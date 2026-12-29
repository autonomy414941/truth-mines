module

public import TruthMines.Results.FiveBody.Sample

/-!
# Fixed constants for the isolated-visit envelope
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {N : ℝ}

def EnvelopeCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U N F : ℝ) :=
  let m := labelMasses M hm p
  CoreCap hm p E N ∧ RadiusCap hm p E N F ∧ OuterScale m 1 F ∧ N ≤ F ∧
  U ≤ F ∧ 1+2*m.triple.μ ≤ F ∧ 2 ≤ F

omit [DecidableEq ι] in
lemma envelope_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U : ℝ) :
    ∀ᶠ F in atTop, ∃ N, EnvelopeCap hm p E U N F := by
  obtain ⟨N,hN⟩ := (core_cap_eventually hm p E).exists
  filter_upwards [radius_cap_eventually hm p E N,outer_scale_eventually (labelMasses M hm p) 1,
    eventually_ge_atTop N,eventually_ge_atTop U,eventually_ge_atTop (1+2*(labelMasses M hm p).triple.μ),
    eventually_ge_atTop (2:ℝ)] with F hr ho hn hu ht hf
  exact ⟨N,hN,hr,ho,hn,hu,ht,hf⟩

lemma System.rate_le {X : System} {m : Masses}
    (hs : 1 ≤ X.size m t) (hx : ‖X.x.q t‖ * ‖X.innerMomentum m t‖ ≤ F)
    (hy : ‖(X.y m).q t‖ ≤ F) :
    -X.rate m t ≤ F*messengerSpeed X m t := by
  have hh (x y : Space) : -⟪x,y⟫ ≤ ‖x‖*‖y‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  rw [rate,← neg_div,div_le_iff₀ (zero_lt_one.trans_le hs)]
  have he := (norm_nonneg _).trans hy
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold messengerSpeed; positivity) hs)
  rw [contraction,neg_add,messengerSpeed,mul_add,mul_one]
  exact add_le_add ((hh _ _).trans hx) ((hh _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))

lemma root_twenty {V : ℝ} (h : Large F k) (hv : 1 ≤ V) (hu : V ≤ k^2001)
    (hl : k^800 ≤ F*V) : ∃ r : ℝ, k^39 ≤ r ∧ r ≤ k^101 ∧ r^20 = V := by
  have hk := h.kpos
  have hv' := zero_lt_one.trans_le hv
  let r := V^((20:ℕ):ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r^20 = V := Real.rpow_inv_natCast_pow hv'.le (by decide)
  refine ⟨r,?_,?_,he⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) hr
    rw [he,← pow_mul]
    apply le_of_mul_le_mul_left _ hk
    rw [← pow_succ']
    exact (h.power (by decide)).trans (hl.trans (mul_le_mul_of_nonneg_right h.le hv'.le))
  · apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (by positivity)
    rw [he,← pow_mul]
    exact hu.trans (h.power (by decide))

end TruthMines.FiveBody
