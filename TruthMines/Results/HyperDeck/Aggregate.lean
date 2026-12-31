module

public import TruthMines.Results.HyperDeck.Accuracy

/-!
# Using approximate marks at an arbitrary position
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real

variable {n K r i : ℕ} {L δ : ℝ} {z : ℂ}
open AverageTrace
variable {ι : Type} {P Q : MarkOn ι} {x : List ι}

def Tracks (n : ℕ) (L : ℝ) (r : ℕ) (P Q : MarkOn ι) :=
  ∀ c x, x.length ≤ n → Near L r (base n^r) (P c x) (Q c x)

lemma Guide.nonnegative (h : Guide n K L δ) : 0 ≤ L := by
  linarith [h.accuracy,log_nonneg (by linarith [h.length] : 1 ≤ (n:ℝ))]

lemma Weight.near {p : ℕ → ℂ} (h : Weight n K L z p) (hz : ‖z‖ ≤ 1) (hl : 0 ≤ L)
    (hi : i ≤ n) : Near L 1 2 (z^i) (p i) := by
  have he : ‖z^i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hd := h.1 i hi
  refine ⟨he.trans (by norm_num),?_,hd.trans ?_⟩
  · have hh := norm_le_norm_sub_add (p i) (z^i)
    rw [norm_sub_rev] at hh
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  rw [Nat.cast_one,one_mul]
  linarith [exp_pos (-L)]

variable [Inhabited ι]

lemma aggregate_near (h : Tracks n L r P Q) {p : ℕ → ℂ} (hp : Weight n K L z p)
    (hz : ‖z‖ ≤ 1) (hl : 0 ≤ L) (g : ℕ → ℕ → ℕ) (hg : ∀ i j, i < j → g i j ≤ j)
    (hx : x.length ≤ n) :
    Near L (r+1) (base n^(r+1)) (aggregate (fun i j => z^(g i j)) P x)
      (aggregate (fun i j => p (g i j)) Q x) := by
  have hh (i : ℕ) (hi : i < x.length) : Near L (r+1) (2*base n^r)
      (z^(g i x.length)*readAt P x i) (p (g i x.length)*readAt Q x i) := by
    rw [Nat.add_comm r 1]
    exact (hp.near hz hl ((hg i x.length hi).trans hx)).mul
      (h _ _ (by rw [List.length_take]; omega))
  refine (Near.sum hh).widen le_rfl ?_
  rw [pow_succ',← mul_assoc]
  have hb := base_pos n
  have hn : (x.length:ℝ) ≤ n := by exact_mod_cast hx
  exact mul_le_mul_of_nonneg_right (by unfold base; linarith) (by positivity)

lemma past_near (h : Tracks n L r P Q) {p : ℕ → ℂ} (hp : Weight n K L z p)
    (hz : ‖z‖ ≤ 1) (hl : 0 ≤ L) (hx : x.length ≤ n) :
    Near L (r+1) (base n^(r+1)) (past P z x) (aggregate (fun i j => p (j-i)) Q x) :=
  aggregate_near h hp hz hl (fun i j => j-i) (fun _ _ _ => Nat.sub_le _ _) hx

lemma total_near (h : Tracks n L r P Q) {p : ℕ → ℂ} (hp : Weight n K L z p)
    (hz : ‖z‖ ≤ 1) (hl : 0 ≤ L) (hx : x.length ≤ n) :
    Near L (r+1) (base n^(r+1)) (totalMark z P x) (aggregate (fun i _ => p i) Q x) :=
  aggregate_near h hp hz hl (fun i _ => i) (fun _ _ hi => hi.le) hx

end

end TruthMines.Results.HyperDeck
