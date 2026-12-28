module

public import TruthMines.Results.FiveBody.Primary

/-!
# Common fixed bounds and the two direct rates

The second rate includes the actual relative speed of the nominated
third particle, which may belong to a second tight pair.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

structure DirectCap (hm : ∀ i, 0 < M i) (E U G N F : ℝ) : Prop where
  fixed : 4 ≤ F
  coefficient : N ≤ F
  velocity : 2*U ≤ F
  triple : U*G^4 ≤ F
  positions : 2*(E+3*(1+E*U)) ≤ F
  labels : ∀ p, let m := labelMasses M hm p
    CenterCap hm p E F ∧ OuterScale m U F ∧ m.outer.μ⁻¹ ≤ F ∧
    m.pair.μ+m.triple.μ ≤ F

lemma direct_cap_eventually [DecidableEq ι] (hm : ∀ i, 0 < M i) (E U G N : ℝ) :
    ∀ᶠ F in atTop, DirectCap hm E U G N F := by
  have hh : ∀ᶠ F : ℝ in atTop, ∀ p, let m := labelMasses M hm p
      CenterCap hm p E F ∧ OuterScale m U F ∧ m.outer.μ⁻¹ ≤ F ∧
      m.pair.μ+m.triple.μ ≤ F := by
    refine eventually_all.mpr fun p => ?_
    exact (center_cap_eventually hm p E).and
      ((outer_scale_eventually _ U).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop N,eventually_ge_atTop (2*U),
    eventually_ge_atTop (U*G^4),eventually_ge_atTop (2*(E+3*(1+E*U))),hh]
    with F hf hn hu hg hr h
  exact ⟨hf,hn,hu,hg,hr,h⟩

def DirectCharge (F v D Y : ℝ) (g : ENNReal) :=
  ENNReal.ofReal (directRate F v D) ≤ g ∧ ENNReal.ofReal (Y/D^4/v^6) ≤ g

lemma direct_charge {W Y : ℝ} {g : ENNReal} (hv : 0 < v) (hd : 0 < D)
    (hf : 0 < F) (hw : 1 ≤ W) (hy : Y ≤ F*v*W)
    (hg : ENNReal.ofReal (directRate F v D * W) ≤ g) :
    DirectCharge F v D Y g := by
  refine ⟨(ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
    (by unfold directRate; positivity) hw)).trans hg,?_⟩
  apply le_trans _ hg
  apply ENNReal.ofReal_le_ofReal
  rw [directRate,show F/(v^5 * D^4) * W = F*v*W/D^4/v^6 by field_simp]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hy (by positivity)) (by positivity)

lemma direct_time (hv : 0 < v) (_hu : 0 < U) (hg : 1 ≤ G) (hf : U*G^4 ≤ F) :
    1/duration U v ≤ directRate F v (G/v^2) := by
  have hg' := zero_lt_one.trans_le hg
  rw [duration,directRate]
  field_simp
  exact hf

variable [DecidableEq ι] {n : ℕ}

lemma Sample.radius (s : Sample hm A B U E v q u t) (hf : DirectCap hm E U G N F) :
    2*‖q t‖ ≤ F*v :=
  s.positions.trans (mul_le_mul_of_nonneg_right hf.positions s.positive.le)

lemma Sample.distance (s : Sample hm A B U E ((scale n)^2000) q u t)
    (hf : DirectCap hm E U G N F) (h : Large F (scale n)) (p : Fin 5 ≃ ι) :
    ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ (scale n)^3000 := by
  have hh (i : Fin 5) := norm_le_pi_norm (q t) (p i)
  apply le_trans _ ((s.radius hf).trans (h.scaled.trans (h.power (by decide))))
  rw [two_mul]
  exact norm_sub_le_of_le (hh 2) ((labelMasses M hm p).pair.center_norm (hh 0) (hh 1))

end TruthMines.FiveBody
