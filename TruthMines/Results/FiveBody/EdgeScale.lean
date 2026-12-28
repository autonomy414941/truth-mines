module

public import TruthMines.Results.FiveBody.PowerScale

/-!
# Cost of the exterior boundary slab

The small spin cuts down both the momentum of the messenger and
one component of the binary spin. Both cuts matter at low speeds.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def edgeShell (F k V D : ℝ) : Shell :=
  ⟨F*V,F*k^800,F*V,F/V^2,F/V,D,F*V,F/k^1500,F*k^800*(F*V),1⟩

variable {F k V D : ℝ}

lemma edge_range (h : Large F k) (hv : 1 ≤ V) (hu : V ≤ k^2001)
    (hl : 1 / (k^2000)^2 ≤ D) (hd : D ≤ F) :
    (edgeShell F k V D).Bounded k := by
  have hm := h.times (by decide) hv hu
  have hq := h.times (by decide : 800+1 ≤ 10000) (one_le_pow₀ h.base) le_rfl
  have hr := h.ratio (by decide : 4002 ≤ 10000) (one_le_pow₀ hv)
    (show V^2 ≤ k^4002 by
      exact le_trans (pow_le_pow_left₀ (by linarith) hu 2) (pow_mul _ _ _).symm.le)
  rw [← pow_mul] at hl
  have hn := h.between (by decide) (by decide : 1 ≤ 10000) hl (hd.trans (h.at_least le_rfl))
  have hk := h.kpos
  have ht := h.pos
  have hv' : 0 < V := by linarith
  refine ⟨hm,hq,hm,hr,h.ratio (by decide) hv hu,hn,hm,
    h.ratio (by decide : 1500 ≤ 10000) (one_le_pow₀ h.base) le_rfl,?_,h.const_range⟩
  apply h.simple (by decide : (800+1)+(2001+1) ≤ 10000)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.base))
      (one_le_mul_of_one_le_of_one_le h.one hv))
  rw [pow_add]
  exact mul_le_mul h.scaled ((mul_le_mul_of_nonneg_left hu ht.le).trans h.scaled)
    (by positivity) (by positivity)

lemma edge_raw {H : ℝ} (hf : 0 < F) (hk : 0 < k) (hv : 0 < V) (hH : H = k^1500)
    (hh : 1 ≤ H) (hl : 0 < D) (hd : D ≤ F) {A B : ℝ} (ha' : 0 < A) (hb' : 0 < B)
    (ha : F/H+F/V ≤ 2*F/A) (hb : min (F/V) (F/H) ≤ F/B) :
    F*V/k^800 * (edgeShell F k V D).Price F (k^2000) .incoming * (2^18*k) ≤
      2^23 * F^17 * k^801 * V^2 / (A^2*B) := by
  subst H
  have he : F+F/k^1500 ≤ 2*F := by linarith [div_le_self hf.le hh]
  simp only [edgeShell,Shell.Price]
  calc
    _ ≤ F*V/k^800 * ((F*V)^2 * (2*F)^3 * (F*k^800*(F*V)) * (F*k^800) * (F*V) * F *
        (F*V) * (2*F/A)^2 * (F/B) * (F/V^2)^2) * (2^18*k) := by gcongr
    _ = _ := by field_simp

lemma edge_budget (h : Large F k) (hv : 1 ≤ V) (hu : V ≤ k^2001)
    (hl : 1 / (k^2000)^2 ≤ D) (hd : D ≤ F) :
    F*V/k^800 * (edgeShell F k V D).Price F (k^2000) .incoming * (2^18*k) ≤ 1 := by
  have hk := h.kpos
  have hf := h.pos
  have hv' : 0 < V := by linarith
  have hh := one_le_pow₀ (n := 1500) h.base
  have hh' : 0 < k^1500 := by positivity
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hl
  rcases le_total V (k^1500) with hvh|hvh
  · have he := div_le_div_of_nonneg_left hf.le hv' hvh
    apply (edge_raw hf hk hv' rfl hh hd' hd hv' hh'
      (by rw [mul_div_assoc]; linarith) (min_le_right _ _)).trans
    rw [div_le_one (by positivity),mul_comm (V^2)]
    exact mul_le_mul_of_nonneg_right (h.suppress (by decide) (by decide) (by decide)) (sq_nonneg _)
  · have he := div_le_div_of_nonneg_left hf.le hh' hvh
    apply (edge_raw hf hk hv' rfl hh hd' hd hh' hv'
      (by rw [mul_div_assoc]; linarith) (min_le_left _ _)).trans
    rw [div_le_one (by positivity),← pow_mul]
    refine le_trans (b := 2^23 * F^17 * k^(801+2001) * V) ?_ ?_
    · rw [pow_add,← mul_assoc, sq V,← mul_assoc]
      gcongr
    · exact mul_le_mul_of_nonneg_right (h.suppress (by decide) (by decide) (by decide)) hv'.le

end PhaseChange
end TruthMines.FiveBody
