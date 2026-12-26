module

public import TruthMines.Results.RepeatChannel.Channel

/-!
# A common distribution for all durations of a run

One and two survivors have overlapping support. A decoder cannot obtain
log q nats of evidence from the length at every merged pair. The surrogate
duration law is shared across all inputs and all surviving traces.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open Finset Real LargeAlphabetDeletion

namespace Experiment

def blend {α : Type} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (A B : Experiment α) :
    Experiment α where
  E f := (1-p)*A.E f + p*B.E f
  const c := by simp; ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (A.mono h) (by linarith))
    (mul_le_mul_of_nonneg_left (B.mono h) hp)
  add _ _ := by rw [A.add, B.add]; ring
  mul _ _ := by rw [A.mul, B.mul]; ring
  finite := by
    classical
    obtain ⟨s,hs⟩ := A.finite
    obtain ⟨t,ht⟩ := B.finite
    refine ⟨s ∪ t, fun f g h => ?_⟩
    rw [hs f g (fun a ha => h a (mem_union_left _ ha)),
        ht f g (fun a ha => h a (mem_union_right _ ha))]

lemma blend_eval {α : Type} {p : ℝ} {hp : 0 ≤ p} {hp' : p ≤ 1}
    (A B : Experiment α) (f : α → ℝ) :
    (blend p hp hp' A B).E f = (1-p)*A.E f + p*B.E f := rfl

lemma mass_le_one {α : Type} (P : Experiment α) (a : α) : P.mass a ≤ 1 := by
  apply P.upper
  intro b
  split <;> norm_num

end Experiment

variable (R : Durations) {q n k : ℕ}

def trial (i : ℕ) : ℕ → Experiment ℕ
  | 0 => R i
  | n+1 => .blend (1/2) (by norm_num) (by norm_num) (R i) (trial (i+1) n)

lemma trial_lower (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) (i : ℕ) (hk : k ≤ n) :
    (R (i+k)).E f ≤ 2^(k+1) * (trial R i n).E f := by
  induction n generalizing k i with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [trial, Nat.add_zero]
    norm_num
    linarith [(R i).nonneg hn]
  | succ n ih =>
    rw [trial, Experiment.blend_eval]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      linarith [(trial R (i+1) n).nonneg hn]
    | succ k =>
      rw [show i+(k+1) = i+1+k by omega, pow_succ _ (k+1)]
      apply (ih (i+1) (by omega : k ≤ n)).trans
      nlinarith only [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(k+1))
        ((R i).nonneg hn)]

def surrogate (hq : 2 ≤ q) (n : ℕ) : Experiment ℕ :=
  .blend (q:ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ q by omega)))
    (R 0) (trial R 0 n)

lemma sur_pos (hq : 2 ≤ q) (n : ℕ) (f : ℕ → ℝ) :
    0 < (surrogate R hq n).E (fun j => exp (f j)) :=
  (surrogate R hq n).pos fun _ => exp_pos _

lemma base_cost (hq : 2 ≤ q) (n : ℕ) (f : ℕ → ℝ) :
    (R 0).E f ≤ log ((surrogate R hq n).E (fun j => exp (f j))) + 2/q := by
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hl : (q:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hqr
  have hv : 0 < 1-(q:ℝ)⁻¹ := by linarith
  have hb : (1-(q:ℝ)⁻¹) * (R 0).E (fun j => exp (f j)) ≤
      (surrogate R hq n).E (fun j => exp (f j)) := by
    rw [surrogate, Experiment.blend_eval]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      ((trial R 0 n).nonneg (fun _ => (exp_pos _).le)))
  have ht := log_le_log (mul_pos hv ((R 0).pos (fun j => exp_pos (f j)))) hb
  rw [log_mul hv.ne' ((R 0).pos (fun _ => exp_pos _)).ne'] at ht
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at hu
  have hu' : (1-(q:ℝ)⁻¹)⁻¹ ≤ 2/q + 1 := by
    rw [inv_le_iff_one_le_mul₀ hv]
    field_simp
    linarith
  linarith only [ht, hu, hu', (R 0).log_bound f]

lemma full_cost (hq : 2 ≤ q) (hk : k ≤ n) (f : ℕ → ℝ) :
    (R k).E f ≤ log ((surrogate R hq n).E (fun j => exp (f j))) +
      log q + ((k:ℝ)+1)*log 2 := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hc : (0:ℝ) ≤ 1-(q:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ q by omega)))
  let e (i : ℕ) := exp (f i)
  have he (i : ℕ) : 0 ≤ e i := (exp_pos _).le
  have hl : (trial R 0 n).E e ≤ (q:ℝ) * (surrogate R hq n).E e := by
    rw [surrogate, Experiment.blend_eval, mul_add, mul_inv_cancel_left₀ hq0.ne']
    exact le_add_of_nonneg_left (mul_nonneg hq0.le
      (mul_nonneg hc ((R 0).nonneg he)))
  have h := trial_lower R e he 0 hk
  rw [zero_add] at h
  have hn := (R k).pos (f := e) (fun _ => exp_pos _)
  have ht := log_le_log hn (h.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
  have hu : 0 < (surrogate R hq n).E e := sur_pos R hq n f
  rw [log_mul (by positivity) (mul_pos hq0 hu).ne', log_mul hq0.ne' hu.ne',
    log_pow, Nat.cast_add, Nat.cast_one] at ht
  apply ((R k).log_bound f).trans
  unfold e at *
  linarith only [ht]

end

end TruthMines.Results.RepeatChannel
