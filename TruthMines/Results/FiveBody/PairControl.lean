module

public import TruthMines.Results.FiveBody.Pairing
public import TruthMines.Results.FiveBody.Tracking
public import TruthMines.Results.FiveBody.CollisionCell

/-!
# Uniform pair bounds at a fixed stopping scale
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma PairMass.relative_energy (p : PairMass) (x y : PairPhase) :
    ‖(p.relative x y).2‖^2 / (2*p.μ) + (p.a*p.b)*newton (p.relative x y).1 =
      p.energy (y.1-x.1) (y.2-x.2) := by
  have hp := p.μ_pos
  rw [relative,energy]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  congr 1
  field_simp

lemma PairMass.relative_bound (p : PairMass) {x y : Space} {D E : ℝ}
    (hx : 0 < ‖x‖) (hd : ‖x‖ ≤ D) (he : |p.energy x y| ≤ E) :
    ‖y‖^2 * ‖x‖ ≤ (E*D+p.a*p.b)/(p.μ/2) := by
  rw [le_div_iff₀' (half_pos p.μ_pos)]
  have he' := mul_le_mul_of_nonneg_right (abs_le.mp he).2 hx.le
  rw [energy,newton,add_mul,mul_assoc _ (-(1/_)),neg_mul,one_div,
    inv_mul_cancel₀ hx.ne',mul_neg,mul_one] at he'
  have hu := mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans he)
  linarith only [he',hu]

def pairedEnergy (ι : Type*) [Fintype ι] (p : PairMass) (d B U : ℝ) :=
  max (allowance ι B) (p.μ/2*(2*U)^2+p.a*p.b/d)

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

variable {U : ℝ}

lemma controlled (h : Guard hm d B q u) (hu : SpeedCap m B U) (hij : i ≠ j)
    (hc : ‖q j-q i‖ ≤ d ∨ (Alone d q i ∧ Alone d q j)) :
    ‖(massesAt hm i j).center (u i) (u j)‖ ≤ U ∧
    |binding hm q u i j| ≤ pairedEnergy ι (massesAt hm i j) d B U := by
  let p := massesAt hm i j
  rcases hc with hne|⟨hi,hj⟩
  · have hn : ‖q j-q i‖ < 42*d := by linarith [h.positive]
    exact ⟨hu.group h i j hij hn,(h.pair_energy hij hn).trans (le_max_left _ _)⟩
  have h₁ := hu.single h i hi
  have h₂ := hu.single h j hj
  refine ⟨p.center_norm h₁ h₂,le_trans ?_ (le_max_right _ _)⟩
  have hp := mul_pos p.ha p.hb
  have hμ := p.μ_pos
  have hs : ‖u j-u i‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith)
  change |p.energy _ _| ≤ p.μ/2*(2*U)^2+p.a*p.b/d
  rw [PairMass.energy,newton,mul_neg,← mul_div_assoc,mul_one]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ p.μ/2*‖u j-u i‖^2),abs_neg,
    abs_of_nonneg (by positivity)]
  have hd := h.positive
  gcongr
  exact hi j hij

end Guard
end TruthMines.FiveBody
