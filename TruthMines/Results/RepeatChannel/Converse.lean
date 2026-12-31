module

public import TruthMines.Results.RepeatChannel.Compare

/-!
# Uniform upper bound over all input laws for the iid repeat channel
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q J n : ℕ} {r t d δ B : ℝ} {R : Durations}

def transfer (R : Durations) (hq : 2 ≤ q) (n J : ℕ) (B r t : ℝ)
    (f : Runs q → ℝ) (y : Word q) :=
  log ((simulate R hq n y).E fun z => exp (f z)) + pattern J B r t y -
    log (2*((n:ℝ)+1))

lemma exchange (Q : Experiment (Runs q)) (P : Law q n) (f : Word q → Runs q → ℝ)
    (h : ∀ z, (input P).E (fun x => exp (f x z)) ≤ 2) :
    (input P).E (fun x => Q.E (fun z => exp (f x z))) ≤ 2 := by
  have he := Q.upper (f := fun z => ∑ x ∈ words q n, P.p x * exp (f x z)) h
  rw [Q.sum] at he
  simp only [Q.mul] at he
  exact he

lemma total_transfer (R : Durations) (H : Prices q J d δ B r t)
    (P : Law q n) (f : Word q → Runs q → ℝ)
    (h : ∀ z, (input P).E (fun x => exp (f x z)) ≤ 2) :
    (input P).E (fun x => totalWeight n (transfer R H.alphabet n J B r t (f x))) ≤ 1 := by
  let M := 2*((n:ℝ)+1)
  have hm : 0 < M := by unfold M; positivity
  have he (y : Word q) :
      (input P).E (fun x => exp (transfer R H.alphabet n J B r t (f x) y)) ≤
        (2/M) * exp (pattern J B r t y) := by
    let Q := simulate R H.alphabet n y
    have hv (x : Word q) :
        exp (transfer R H.alphabet n J B r t (f x) y) =
        (exp (pattern J B r t y) / M) * Q.E (fun z => exp (f x z)) := by
      unfold transfer
      rw [exp_sub, exp_add, exp_log hm, exp_log (Q.pos fun z => exp_pos (f x z))]
      unfold Q
      ring
    simp_rw [hv]
    rw [Experiment.mul]
    apply (mul_le_mul_of_nonneg_left (exchange Q P f h) (by positivity)).trans
    exact le_of_eq (by ring)
  unfold totalWeight
  rw [Experiment.sum]
  apply (sum_le_sum (s := traces q n) fun y _ => he y).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (pattern_kraft H.alphabet H.width H.r_pos H.short H.t_pos.le H.long H.positive n)
    (by positivity : 0 ≤ 2/M)).trans
  unfold M
  exact le_of_eq (by field_simp)

def ceilingRate (q J : ℕ) (d B t : ℝ) :=
  noise d + (1-d)*fee q J B t + 3/q

def edge (q J : ℕ) (B : ℝ) := saving B/q * debt J ([] : Word q) + log 2

lemma row_transfer (hd : 0 < d) (hd' : d < 1)
    (H : Prices q J d δ B r t) (hc : Discount R H.alphabet δ)
    {x : Word q} (hx : x.length = n) (f : Runs q → ℝ) :
    (medium R hd hd' x).E f ≤ n * ceilingRate q J d B t + log ((n:ℝ)+1) + edge q J B +
      (totalWeight n (transfer R H.alphabet n J B r t f) - 1) := by
  have hu := labels_cost hd hd' hc hx f
  let g := transfer R H.alphabet n J B r t f
  have hl := collapsed_test H.alphabet hd hd' x g
  have ht : avg d x (fun y => g (collapse none y)) =
      avg d x (fun y => log ((simulate R H.alphabet n (collapse none y)).E
        (fun z => exp (f z)))) +
        avg d x (fun y => pattern J B r t (collapse none y)) -
        (log 2 + log ((n:ℝ)+1)) := by
    unfold g transfer
    rw [avg_sub, avg_add, avg_const, log_mul (by norm_num) (by positivity)]
  have he := H.charge hd hd' x
  rw [ht, hx] at hl
  rw [hx] at hu he
  unfold ceilingRate edge
  have hv : 0 ≤ d * n * (2/q) := by positivity
  unfold g at hl
  simp only [div_eq_mul_inv] at *
  linarith only [hu, he, hl, hv]

theorem converse {V : Family} (hd : 0 < d) (hd' : d < 1)
    (H : Prices q J d δ B r t) (hc : ∀ m, Discount (V m) H.alphabet δ) :
    repeatCapacity q V hd hd' ≤ ceilingRate q J d B t := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) H.alphabet
  apply cap_le _ hq (C := edge q J B)
  intro n m P
  let R := V m
  obtain ⟨f,hf,hi⟩ := posterior (medium R hd hd') P
  apply hi.trans
  apply (input_mono P (fun x hx _ => row_transfer hd hd' H (hc m)
    ((mem_words x n).mp hx) (f x))).trans
  rw [Experiment.add, Experiment.sub, Experiment.const, Experiment.const]
  linarith only [total_transfer R H P f hf]

end

end TruthMines.Results.RepeatChannel
