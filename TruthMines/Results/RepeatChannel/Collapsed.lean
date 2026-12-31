module

public import TruthMines.Results.RepeatChannel.Split

/-!
# The conditional information cost of a collapsed trace

The boundary letter carries half the usual credit. Advancing by a retained
letter releases enough credit for two front-match tests.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q n : ℕ} {d : ℝ}

def reserve (d : ℝ) : ℝ := (2 * factor d + |noise d|) / (1-d)

lemma reserve_nn (hd' : d < 1) : 0 ≤ reserve d := by
  have := factor_pos d
  have := sub_pos.mpr hd'
  unfold reserve
  positivity

def provision (d : ℝ) (b : Option (Fin q)) (x : Word q) :=
  x.length * (noise d + (q:ℝ)⁻¹) +
    reserve d * (2 * avg d x (pairs (1/2)) + close d b x)

lemma provision_step (hd' : d < 1) (a : Fin q) (b : Option (Fin q)) (x : Word q) :
    provision d b (a::x) =
      d*provision d b x + (1-d)*provision d (some a) x + noise d + (q:ℝ)⁻¹ +
      (2*factor d + |noise d|) * (close d (some a) x +
        (if b = some a then 1 else 0) + close d b x / 2) := by
  have hc : reserve d * (1-d) = 2*factor d + |noise d| :=
    div_mul_cancel₀ _ (sub_pos.mpr hd').ne'
  rw [← hc]
  simp only [provision, List.length_cons, Nat.cast_add, Nat.cast_one, close, avg_cons,
    pairs, near, avg_add, avg_const, avg_mul]
  ring

lemma provision_same (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    provision d (some a) x ≤ provision d (some a) (a::x) := by
  rw [provision_step hd', ite_eq_left rfl]
  have hf := factor_pos d
  have ht := close_nn hd hd' (some a) x
  have h : 0 ≤ (2*factor d + |noise d|) *
      (close d (some a) x + close d (some a) x / 2) := by positivity
  linarith only [hf,h,neg_le_abs (noise d),show 0 ≤ (q:ℝ)⁻¹ by positivity]

lemma provision_split (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (a : Fin q) (b : Option (Fin q)) (x : Word q) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      d * provision d b x + (1-d) * provision d (some a) x + noise d -
      (d * (first d (some a) x + first d b x) * log u + (1-d)*log (1-u)) ≤
      provision d b (a::x) := by
  obtain ⟨u,hu,hu',h⟩ := split_cost hq hd hd' a b x
  refine ⟨u,hu,hu',?_⟩
  rw [provision_step hd']
  have hf := factor_pos d
  have ht := close_nn hd hd' (some a) x
  have he := close_nn hd hd' b x
  let i : ℝ := if b = some a then 1 else 0
  have hi : 0 ≤ i := ite_nonneg zero_le_one le_rfl
  have hz : 0 ≤ |noise d| * (close d (some a) x + i + close d b x / 2) := by positivity
  have hx : 0 ≤ factor d * (close d (some a) x + 2*i) := by positivity
  unfold i at hz hx
  linarith only [hz,hx,h]

lemma collapsed_row (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (x : Word q) (b : Option (Fin q)) (f : Word q → ℝ) :
    avg d x (fun y => f (collapse b y)) ≤
      provision d b x + totalWeight x.length f - 1 := by
  induction x generalizing b f with
  | nil =>
    simp [provision, close, pairs, near, collapse, totalWeight, traces]
    linarith only [add_one_le_exp (f [])]
  | cons a x ih =>
    rw [avg_cons, List.length_cons]
    by_cases h : b = some a
    · subst b
      simp only [collapse, ite_true]
      linarith only [ih (some a) f, provision_same hd hd' a x, weight_step x.length f]
    simp only [collapse, h, ite_false]
    obtain ⟨u,hu,hu',hc⟩ := provision_split hq hd hd' a b x
    have hg := (deletion_surcharge hd hd' hu hu' a b x f).trans (ih b (deleted a d u f))
    have ht := ih (some a) (retained a d u f)
    simp only [retained, avg_sub, avg_add, avg_const] at ht
    have hw := split_weight hd hd' hu hu' a f x.length
    unfold noise phi at hc
    linarith only [mul_le_mul_of_nonneg_left hg hd.le,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hd'.le), hc, hw]

theorem collapsed_test (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (x : Word q) (f : Word q → ℝ) :
    avg d x (fun y => f (collapse none y)) ≤
      x.length * (noise d + (q:ℝ)⁻¹) +
        2*reserve d*avg d x (pairs (1/2)) + totalWeight x.length f - 1 := by
  have h := collapsed_row hq hd hd' x none f
  simp only [provision,close,avg_none] at h
  linarith only [h]

end

end TruthMines.Results.RepeatChannel
