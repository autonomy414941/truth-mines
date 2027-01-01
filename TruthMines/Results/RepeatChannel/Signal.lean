module

public import TruthMines.Results.RepeatChannel.Branches

/-!
# Rate of the decoder on each input word in the source support
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ} {d ε : ℝ} {a : Fin q} {b : Option (Fin q)}
  {w : Counters q} {x : Word q}

def repeated (d : ℝ) (b : Option (Fin q)) (x : Word q) :=
  avg d x (fun y => dups y + near 0 b y)

lemma repeated_step (d : ℝ) (a : Fin q) (b : Option (Fin q)) (x : Word q) :
    repeated d b (a::x) =
      d * repeated d b x + (1-d)*(same b a + repeated d (some a) x) := by
  unfold repeated
  rw [avg_cons]
  have he (y : Word q) : dups (a::y) + near 0 b (a::y) =
      same b a + (dups y + near 0 (some a) y) := by
    rw [dups, near_zero, near]
    unfold same
    ring
  simp_rw [he]
  rw [avg_add _ (fun _ => same b a), avg_const]

lemma repeated_none (d : ℝ) (x : Word q) :
    repeated d none x = (1-d)^2 * pairs d x := by
  simpa only [repeated,near_none,add_zero] using thin_dups (d := d) x

def baseRate (q K : ℕ) (d : ℝ) :=
  benchmark q d - (1-d)*(K/((q:ℝ)-K)-d*K/q+2/q)

def value (K : ℕ) (d : ℝ) (b : Option (Fin q)) (w : Counters q) (x : Word q) :=
  x.length * baseRate q K d + d * bank K w x/q -
    K * crosses K x/q - log q * repeated d b x

lemma window_fee (hk : K < q) (_hd : 0 < d) (hd' : d < 1) (x : Word q) :
    log q - (K/((q:ℝ)-K) - d*K/q) ≤ log (choices K x) + d*(min K x.length : ℕ)/q := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : (0:ℝ) < q-K := sub_pos.mpr (by exact_mod_cast hk)
  have hc : d / (q:ℝ) ≤ 1 / ((q:ℝ)-K) :=
    (div_le_div_of_nonneg_right hd'.le hqr.le).trans (one_div_le_one_div_of_le he
      (sub_le_self _ (Nat.cast_nonneg K)))
  have ht : ((min K x.length : ℕ):ℝ) ≤ K := by exact_mod_cast min_le_left K x.length
  have hu := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht)
  have hv := log_choices hk x
  simp only [div_eq_mul_inv] at *
  linarith only [hu,hv]

lemma value_step (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d) (hd' : d < 1)
    (b : Option (Fin q)) (h : allowed w (a::x)) :
    value K d b w (a::x) ≤
      noise d + d*(credit K w x/q + value K d b (tick w) x) +
      (1-d)*(log (choices K x) + log (odds b a) +
        value K d (some a) (setFor (tick w) a K) x) := by
  have hp := sub_pos.mpr hd'
  have ht : tick w a = 0 := by simp [tick,allowed_head h]
  have hg := mul_le_mul_of_nonneg_left (bank_gain K a x ht)
    (show 0 ≤ (1-d)*d/q by positivity)
  have hh := mul_le_mul_of_nonneg_left (window_fee hk hd hd' x) hp.le
  have ho := mul_le_mul_of_nonneg_left (log_odds hq b a) hp.le
  have hm := mul_le_of_le_one_left hd.le (by linarith : 1-d ≤ 1)
  have hc := mul_le_mul_of_nonneg_right (hm.trans hd'.le)
    (show 0 ≤ (K:ℝ) * clash (2*K) a x/q from
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (clash_nn ..)) (Nat.cast_nonneg _))
  simp only [value,baseRate,benchmark,noise,phi,bank,crosses,repeated_step,
    List.length_cons,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at *
  linarith only [hg,hh,ho,hc]

theorem signal_bound (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d) (hd' : d < 1)
    (he : 0 < ε) (b : Option (Fin q)) (h : allowed w x) (hx : 0 < sourceWeight K x) :
    value K d b w x ≤ avg d x (signal K d ε b w x) := by
  induction x generalizing ε b w with
  | nil =>
    simp [value, bank, crosses,repeated,dups,near,signal,guess]
    exact log_nonneg (by linarith)
  | cons a x ih =>
    obtain ⟨ha,hx'⟩ := source_free hx
    obtain ⟨η,ξ,hη,hξ,hs⟩ := step_signal hq hk hd hd' he b h
    apply (value_step hq hk hd hd' b h).trans
    apply le_trans _ hs
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (ih hη b (allowed_tick h) hx')) hd.le))
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (ih hξ (some a) (allowed_set h ha) hx')) (sub_nonneg.mpr hd'.le))

lemma signal_start (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d) (hd' : d < 1)
    (he : 0 < ε) (hx : 0 < sourceWeight K x) :
    x.length * baseRate q K d - K * crosses K x/q - log q * ((1-d)^2 * pairs d x) ≤
      avg d x (signal K d ε none (fun _ => 0) x) := by
  simpa only [value,repeated_none,bank_empty,mul_zero,zero_div,add_zero] using
    signal_bound hq hk hd hd' he none (allowed_empty x) hx

end

end TruthMines.Results.RepeatChannel
