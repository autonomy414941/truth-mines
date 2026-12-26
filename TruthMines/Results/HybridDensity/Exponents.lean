module

public import TruthMines.Results.HybridDensity.Sample

/-!
# Choice of lengths and exponent margins

The lower cutoff has exponent η/16. The correlation uses a left shift
of η and a character loss of η²/32. Their difference leaves η²/32
as a saving before taking a square root. The longer polynomial has
exponent d/2 + η and the reflection saves at least η/2.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

def lengthExp (d : ℕ) (η : ℝ) : ℝ := (d : ℝ) / 2 + η

def saving (η : ℝ) : ℝ := η ^ 2 / 64

def densityExp (d : ℕ) (σ ε : ℝ) := (d : ℝ) * (1 - σ) + ε

def auxiliary (η : ℝ) := 3 / 4 + 2 * η

def momentExp (d : ℕ) (σ η : ℝ) :=
  saving η + lengthExp d η * (σ - auxiliary η)

def residueExp (β η : ℝ) := 2 + η - 2 * β

structure Margins (d : ℕ) (η σ₀ ε : ℝ) : Prop where
  degree : 1 ≤ d
  pos : 0 < η
  small : η ≤ 1 / 16
  gap : auxiliary η ≤ σ₀
  cost : ((d : ℝ) + 5) * η ≤ ε

variable {d : ℕ} {η σ₀ σ ε : ℝ}

theorem choose_margins (hd : 1 ≤ d) (h₀ : 3 / 4 < σ₀) (hε : 0 < ε) :
    ∃ η : ℝ, Margins d η σ₀ ε := by
  let η := min (1 / 16 : ℝ) (min ((σ₀ - 3 / 4) / 2) (ε / ((d : ℝ) + 5)))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hc : η ≤ ε / ((d : ℝ) + 5) := (min_le_right _ _).trans (min_le_right _ _)
  have hg : η ≤ (σ₀ - 3 / 4) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨η, hd, hη, min_le_left _ _, by unfold auxiliary; linarith,
    by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hc⟩

theorem saving_pos (h : 0 < η) : 0 < saving η := by unfold saving; positivity

namespace Margins

variable (h : Margins d η σ₀ ε)
include h

theorem degree_real : (1 : ℝ) ≤ d := by exact_mod_cast h.degree

theorem alpha_lower : 3 / 4 ≤ auxiliary η := by unfold auxiliary; linarith [h.pos]

theorem alpha_upper : auxiliary η ≤ 7 / 8 := by unfold auxiliary; linarith [h.small]

theorem length_lower : 1 / 2 ≤ lengthExp d η := by
  unfold lengthExp
  linarith [h.degree_real, h.pos]

theorem length_upper : lengthExp d η ≤ d := by
  unfold lengthExp
  linarith [h.degree_real, h.small]

theorem saving_le : saving η ≤ η / 64 := by
  unfold saving
  nlinarith [h.pos, h.small]

theorem loss_le_one : 2 * saving η ≤ 1 := by linarith [h.saving_le, h.small]

theorem residue_nonneg {β : ℝ} (hβ : β ≤ 1) : 0 ≤ residueExp β η := by
  unfold residueExp
  linarith [h.pos]

theorem moment_ge (hσ : σ₀ ≤ σ) : saving η ≤ momentExp d σ η := by
  exact le_add_of_nonneg_right (mul_nonneg (by linarith [h.length_lower])
    (sub_nonneg.mpr (h.gap.trans hσ)))

theorem shift_budget : lengthExp d η * residueExp (auxiliary η) η ≤ (2 * d : ℕ) := by
  have hr : residueExp (auxiliary η) η ≤ 2 := by
    unfold residueExp
    linarith [h.alpha_lower, h.small]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2:ℝ)]
  exact mul_le_mul h.length_upper hr (h.residue_nonneg (by linarith [h.alpha_upper]))
    (by positivity)

theorem diagonal_margin (hσ : σ₀ ≤ σ) :
    lengthExp d η * residueExp σ η + η ≤ densityExp d σ ε + 2 * -saving η := by
  have hd := h.degree_real
  have hp : 3 / 4 ≤ σ := h.alpha_lower.trans (h.gap.trans hσ)
  have h1 : (1 + 2 * (1 - σ) + lengthExp d η) ≤ (d : ℝ) + 2 := by
    linarith [h.length_upper]
  have he := mul_le_mul_of_nonneg_right h1 h.pos.le
  have heq : lengthExp d η * residueExp σ η + η =
      (d : ℝ) * (1 - σ) + (1 + 2 * (1 - σ) + lengthExp d η) * η := by
    unfold lengthExp residueExp
    ring
  rw [heq, densityExp]
  linarith [h.cost, h.saving_le, h.pos]

theorem ordinary_margin (hσ : σ₀ ≤ σ) :
    lengthExp d η * residueExp (auxiliary η) η + η ≤
      densityExp d σ ε + 2 * momentExp d σ η := by
  have he : lengthExp d η * residueExp (auxiliary η) η =
      lengthExp d η * residueExp σ η + 2 * lengthExp d η * (σ - auxiliary η) := by
    unfold residueExp
    ring
  rw [he, momentExp]
  linarith [h.diagonal_margin hσ, saving_pos h.pos]

theorem contraction_margin :
    lengthExp d η * (1 - 2 * auxiliary η) + reflectPower d (auxiliary η) ≤ -saving η := by
  have he : lengthExp d η * (1 - 2 * auxiliary η) + reflectPower d (auxiliary η) =
      η * (1 - 2 * auxiliary η) := by unfold lengthExp reflectPower; ring
  rw [he]
  nlinarith [h.alpha_lower, h.saving_le, h.pos]

theorem detector_margin (σ : ℝ) :
    lengthExp d η * (1 - auxiliary η - σ) + reflectPower d (auxiliary η) +
      momentExp d σ η + η / 16 * 2 ≤ -saving η := by
  have he : lengthExp d η * (1 - auxiliary η - σ) + reflectPower d (auxiliary η) +
      momentExp d σ η + η / 16 * 2 = η * (1 - 2 * auxiliary η) + saving η + η / 8 := by
    unfold momentExp lengthExp reflectPower
    ring
  rw [he]
  nlinarith [h.alpha_lower, h.saving_le, h.pos]

end Margins

end TruthMines.Results.HybridDensity

