import TruthMines.DihedralPoints.Radical
import TruthMines.Core.NumberTheory.AbcCounting.RatioCount

/-!
# Large coefficients from the uniform abc ratio estimate
-/

open Finset TruthMines.Core.NumberTheory.Campana
open TruthMines.Core.NumberTheory.ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {X D η : ℝ} {t : RawTriple}

def gain (k : ℕ) := (index k : ℝ)⁻¹

lemma gain_pos (hk : 0 < k) : 0 < gain k :=
  inv_pos.mpr (Nat.cast_pos.mpr (index_pos hk))

lemma gain_le (hk : 0 < k) : gain k ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast index_pos hk)

lemma radical_ratio (hk : 2 ≤ k) (ht : Good k t) (hX : (t.2.2 : ℝ) ≤ X^(2*k))
    (hD : 0 < D) (hw : D ≤ (label k t).weight) :
    (rad t : ℝ) ≤ X^2 / D^gain k * t.2.2 := by
  have hn := index_pos (show 0 < k by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [mul_pow,mul_pow,gain,Real.rpow_inv_natCast_pow hD.le hn.ne',mul_comm _ D]
  calc
    _ ≤ ((label k t).weight : ℝ) * (rad t : ℝ)^index k := by gcongr
    _ ≤ (t.2.2 : ℝ)^index k * (t.2.2 : ℝ)^(k+1) := by exact_mod_cast radical_weight hk ht
    _ ≤ (t.2.2 : ℝ)^index k * (X^(2*k))^(k+1) := by gcongr
    _ = _ := by rw [index,← pow_mul X,← pow_mul X]; ring

/-- At parameter T the radius in the count is T to this power. -/
def radiusPower (k : ℕ) := 2 * (degree k + 4)

def heightPower (k : ℕ) := radiusPower k * (2*k)

lemma radiusPower_pos (k : ℕ) : 0 < radiusPower k := by unfold radiusPower; omega

lemma heightPower_pos (hk : 0 < k) : 0 < heightPower k :=
  Nat.mul_pos (radiusPower_pos k) (Nat.mul_pos (by decide) hk)

def normalized (k : ℕ) (T : ℝ) (f : Form) :=
  (#(slice k (T^heightPower k) f) : ℝ) / (T^radiusPower k)^2

lemma normalized_nonneg (k : ℕ) (T : ℝ) (f : Form) : 0 ≤ normalized k T f := by
  unfold normalized
  positivity

lemma normalized_sum (k : ℕ) (T : ℝ) (S : Finset Form) :
    ∑ f ∈ S, normalized k T f =
      (#((triples k (T^heightPower k)).filter (fun t => label k t ∈ S)) : ℝ) /
        (T^radiusPower k)^2 := by
  simp only [normalized,slice,← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

theorem tail (hk : 2 ≤ k) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T D : ℝ, 1 ≤ T → 1 ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, D ≤ f.weight) → ∑ f ∈ S, normalized k T f ≤ C * T^η / D^gain k := by
  have hp := heightPower_pos (show 0 < k by omega)
  obtain ⟨C,hC,h⟩ := ratio_count (show 0 < η / heightPower k by positivity)
  refine ⟨C,hC,?_⟩
  intro T D hT hD S hS
  have ht := zero_lt_one.trans_le hT
  have hd := zero_lt_one.trans_le hD
  let s := (triples k (T^heightPower k)).filter (fun t => label k t ∈ S)
  have he : (#s : ℝ) ≤ C * (T^heightPower k)^(η/heightPower k) *
      ((T^radiusPower k)^2 / D^gain k) := by
    refine h _ _ (one_le_pow₀ hT) (by positivity) s ?_
    intro t ht'
    obtain ⟨hm,hw⟩ := mem_filter.mp ht'
    obtain ⟨hg,hh⟩ := mem_triples.mp hm
    exact ⟨hg.1,hh,radical_ratio hk hg (by rwa [← pow_mul]) hd (hS _ hw)⟩
  rw [← Real.rpow_natCast_mul ht.le,mul_div_cancel₀ _ (by positivity)] at he
  rw [normalized_sum,div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

end DihedralPoints
