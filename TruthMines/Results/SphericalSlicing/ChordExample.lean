module

public import TruthMines.Results.SphericalSlicing.Clipping
public import TruthMines.Results.SphericalSlicing.Reconstruction

/-!
# A linear lower bound before slicing
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

private lemma first_step {f : ℝ → ℝ} {d b ε : ℝ} (he : 0 < ε) (hz : f 0 = 0)
    (hf : ∀ t, ε ≤ t → |f t - d| ≤ b) {k : ℕ} (hk : 0 < k) :
    |delta k ε f 0 + d| ≤ 2^k * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hf _ le_rfl)
  have aux (j : ℕ) (hj : 0 < j) : |delta j ε f 0 + d| ≤ 2^j * b ∧
      ∀ t, ε ≤ t → |delta j ε f t| ≤ 2^j * b := by
    induction j, hj using Nat.le_induction with
    | base =>
      constructor
      · simp only [delta, hz, zero_add, zero_sub, pow_one]
        rw [show -f ε+d = -(f ε-d) by ring, abs_neg]
        linarith [hf ε le_rfl]
      · intro t ht
        simp only [delta, pow_one]
        rw [show f t - f (t+ε) = (f t-d) - (f (t+ε)-d) by ring]
        exact (abs_sub ..).trans ((add_le_add (hf _ ht) (hf _ (by linarith))).trans (by ring_nf; rfl))
    | succ j _ ih =>
      constructor
      · simp only [delta, zero_add]
        rw [show delta j ε f 0 - delta j ε f ε + d =
          (delta j ε f 0+d)-delta j ε f ε by ring]
        exact (abs_sub ..).trans ((add_le_add ih.1 (ih.2 _ le_rfl)).trans
          (by rw [pow_succ]; linarith))
      · intro t ht
        simp only [delta]
        exact (abs_sub ..).trans ((add_le_add (ih.2 _ ht) (ih.2 _ (by linarith))).trans
          (by rw [pow_succ]; linarith))
  exact (aux k hk).1

def heightCost (n k : ℕ) := (2:ℝ)^(k+1) * (1+meanRadius n)

def lowerRate (n k : ℕ) := (heightCost n k * (2:ℝ)^(k+1))⁻¹

lemma heightCost_pos (n k : ℕ) : 0 < heightCost n k := by
  have := meanRadius_pos n
  unfold heightCost
  positivity

lemma lowerRate_pos (n k : ℕ) : 0 < lowerRate n k := by
  have := heightCost_pos n k
  unfold lowerRate
  positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem chord_example {n : ℕ} (hd : Module.finrank ℝ E = n+1)
    (a : S) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {k : ℕ} (hk : 0 < k) :
    lowerRate n k * ε ≤ chord (mix a ε k 0 true) (mix a ε k 0 false) := by
  let K := heightCost n k
  have hK : 0 < K := heightCost_pos ..
  let d := ε/K
  have hd' : 0 < d := div_pos he hK
  let f (x : S) := clip a d x
  have hf : Measurable f := (clip_lip a d).continuous.measurable.comp measurable_subtype_coe
  have hb (x : S) : |f x| ≤ d := clip_bound a hd'.le x
  let P := mix a ε k 0 true
  let Q := mix a ε k 0 false
  let T (t : ℝ) := gap (layer a t) (layer a (-t)) f
  have h1 : |delta k ε T 0 + d| ≤ 2^k * (d/K * (1+meanRadius n)) :=
    first_step he (by simp [gap]) (fun _ => clip_layer hd a hK he he') hk
  have h2 : (2:ℝ)^k * (d/K * (1+meanRadius n)) = d/2 := by
    unfold K heightCost
    have := meanRadius_pos n
    rw [pow_succ]
    field_simp
  have heq : (2:ℝ)^k * gap P Q f = delta k ε T 0 := mix_gap a ε k 0 hf hb
  rw [h2, ← heq] at h1
  have hg : |gap P Q f| ≤ chord P Q := by
    let g : Tests E := ⟨⟨_, (clip_lip a d).continuous⟩, by simp [clip, hd'.le], clip_lip a d⟩
    exact le_transport P Q (X := fun x => (x:E)) (by simp) g
  refine le_trans ?_ hg
  rw [lowerRate, inv_mul_eq_div, div_le_iff₀ (by positivity), pow_succ]
  have h3 : d/2 ≤ 2^k * |gap P Q f| := by
    linarith only [(abs_le.mp h1).2,
      mul_le_mul_of_nonneg_left (neg_le_abs (gap P Q f)) (by positivity : 0 ≤ (2:ℝ)^k)]
  have he' : d*K = ε := div_mul_cancel₀ _ hK.ne'
  change ε ≤ |gap P Q f| * (K * (2^k * 2))
  linarith only [mul_le_mul_of_nonneg_left h3 hK.le, he']

end TruthMines.SphericalSlicing.Sharp
