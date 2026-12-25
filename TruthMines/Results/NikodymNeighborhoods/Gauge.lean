module

public import TruthMines.Results.NikodymNeighborhoods.Gaps
public import TruthMines.Results.NikodymNeighborhoods.Selection

/-!
# Area and reach prescribed by two monotone functions

For X = log(1/δ) let U(X) be the reciprocal inner cutoff and
F(X) the target bound on X times area. A block k can be used up to
X = 64·4ᵏ, so we use U at that upper endpoint.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def speed (U : ℝ → ℝ) (k : ℕ) := U (64 * size k)

def target (F : ℝ → ℝ) (k : ℕ) := F (size k)

lemma one_le_size (k : ℕ) : 1 ≤ (size k:ℝ) := by exact_mod_cast size_pos k

lemma one_le_range (k : ℕ) : 1 ≤ 64 * (size k:ℝ) := by linarith [one_le_size k]

variable {U F : ℝ → ℝ}

lemma select (hu : ∀ x ≥ 1, 1 ≤ U x) (hf : ∀ x ≥ 1, 0 < F x)
    (hm : MonotoneOn F (Ici 1))
    (hs : Summable (fun k => speed U k / target F k))
    (ht : Summable (fun k => speed U k / size k)) :
    ∃ s : Schedule, Tendsto (fun k => speed U k / s.v k) atTop (𝓝 0) ∧
      Tendsto (fun k => (s.count k:ℝ) / size k) atTop (𝓝 0) ∧
      Tendsto (fun k => (s.count k:ℝ) / target F k) atTop (𝓝 0) := by
  let w := fun k => 1 / target F k + 1 / (size k:ℝ)
  have ht' (k : ℕ) : 0 < target F k := hf _ (one_le_size k)
  have hn (k : ℕ) : 0 < (size k:ℝ) := Nat.cast_pos.mpr (size_pos k)
  have hp (k : ℕ) : 0 < w k := add_pos (one_div_pos.mpr (ht' k)) (one_div_pos.mpr (hn k))
  have hw : Antitone w := by
    intro i j h
    have H : (size i:ℝ) ≤ size j := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 4) h
    exact add_le_add (one_div_le_one_div_of_le (ht' i)
      (hm (one_le_size i) (one_le_size j) H)) (one_div_le_one_div_of_le (hn i) H)
  have hsum : Summable (fun k => speed U k * w k) := by
    simpa [w,mul_add,div_eq_mul_inv] using hs.add ht
  obtain ⟨s,h₁,h₂⟩ := schedule hp (fun k => hu _ (one_le_range k))
    hsum hw ht.tendsto_atTop_zero
  have he (k : ℕ) : (s.count k:ℝ) * w k = (s.count k:ℝ) / target F k +
      (s.count k:ℝ) / size k := by simp [w,mul_add,div_eq_mul_inv]
  simp_rw [he] at h₂
  refine ⟨s,h₁,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ => by positivity) (fun k => le_add_of_nonneg_left
        (div_nonneg (Nat.cast_nonneg _) (ht' k).le))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun k => div_nonneg (Nat.cast_nonneg _) (ht' k).le)
    (fun _ => le_add_of_nonneg_right (by positivity))

namespace Schedule

variable (s : Schedule)

lemma reach (hu : ∀ x ≥ 1, 1 ≤ U x) (hm : MonotoneOn U (Ici 1))
    {X ε : ℝ} {k : ℕ} (hX : 1 ≤ X) (hX' : X ≤ 64 * size k)
    (hh : speed U k / s.v k ≤ ε/2) : s.Visible (ε / U X) k := by
  have hh' : U X / s.v k ≤ ε/2 := (div_le_div_of_nonneg_right
    (hm hX (one_le_range k) hX') (s.v_pos k).le).trans hh
  have h := zero_lt_one.trans_le (hu X hX)
  rw [Visible,div_le_div_iff₀ (s.v_pos k) h]
  rw [div_le_div_iff₀ (s.v_pos k) (by norm_num)] at hh'
  linarith

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
