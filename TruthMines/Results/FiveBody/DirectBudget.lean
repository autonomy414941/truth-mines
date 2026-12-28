module

public import TruthMines.Results.FiveBody.DirectScale

/-!
# Power savings and pointwise payments for direct occupation
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

variable {F k D W P : ℝ}

lemma direct_exponents (h : Large F k) (hw : 0 ≤ W) (hp : 0 ≤ P)
    {a b c : ℕ} (hD : 1/k^a ≤ D) (hW : W ≤ F*k^b) (hP : P ≤ F*k^c)
    (hex : 1+(1+3*b+2*c+a) ≤ 12000) :
    2^21 * F^11 * k * W^3 * P^2 ≤ (k^2000)^6 * D := by
  have hf := h.pos
  have hk := h.kpos
  calc
    _ ≤ 2^21 * F^11 * k * (F*k^b)^3 * (F*k^c)^2 := by gcongr
    _ = 2^21 * F^16 * k^(1+3*b+2*c+a) / k^a := by
      simp only [pow_add,pow_mul' k, pow_one]
      field_simp
    _ ≤ k^12000 / k^a := div_le_div_of_nonneg_right
      (h.suppress (by decide) (by decide) hex) (by positivity)
    _ = (k^2000)^6 * (1/k^a) := by rw [← pow_mul,mul_one_div]
    _ ≤ _ := by gcongr

lemma Direct.budget (hd : Direct F k D W P) (h : Large F k) :
    directRate F (k^2000) D * (directShell F (k^2000) D W P).Price F (k^2000) .direct *
      (2^18*k) ≤ 1 := by
  have hk := h.kpos
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd.lower
  have hw : 0 ≤ W := zero_le_one.trans hd.speed
  have hp : 0 ≤ P := zero_le_one.trans hd.distance
  apply (direct_raw h.pos (one_le_pow₀ h.base) hD hw hk).trans
  rw [div_le_one (by positivity)]
  rcases hd.cases with hh|hh|⟨hh,ht⟩
  · have hl := hd.lower
    rw [← pow_mul] at hl
    exact direct_exponents h hw hp hl hd.momentum hh (by decide)
  · exact direct_exponents h hw hp hh hd.momentum hd.length (by decide)
  · exact direct_exponents h hw hp hh ht hd.length (by decide)

lemma double_budget (h : Large F k) (hl : 1 / (k^2000)^2 ≤ D) :
    directRate F (k^2000) D * (directShell F (k^2000) D 1 (F*D)).Price F (k^2000) .double *
      (2^18*k) ≤ 1 := by
  have hk := h.kpos
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  apply (double_raw h.pos (one_le_pow₀ h.base) hD hk).trans
  rw [div_le_one (by positivity)]
  calc
    _ ≤ k^10000 := by
      simpa only [pow_one] using h.suppress
        (by decide : 21 ≤ 30) (by decide : 13 ≤ 100) (by decide : 1+1 ≤ 10000)
    _ = (k^2000)^9 * (1/(k^2000)^2)^2 := by field_simp
    _ ≤ _ := by gcongr

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

variable [DecidableEq ι] {n : ℕ} {a : FullPhase ι}

lemma double_paid (h : Large F (scale n)) (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (ha : a ∈ cell hm p e (directShell F ((scale n)^2000) D 1 (F*D)) F ((scale n)^2000) .double) :
    ENNReal.ofReal (directRate F ((scale n)^2000) D *
      weight hm p e ((scale n)^2000) .double a) ≤ cost hm F ((scale n)^2000) n a := by
  have hk := h.kpos
  have hf := h.pos
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hw := weight_nonneg hm p e (pow_pos hk 2000) .double a
  apply cost_pays hm p e hf (by positivity) (double_range h hl hu) ha trivial
    (mul_nonneg (by unfold directRate; positivity) hw)
  convert mul_le_mul_of_nonneg_left (double_budget h hl) hw using 1 <;> ring

end PhaseChange
end TruthMines.FiveBody
