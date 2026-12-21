module

public import TruthMines.RepeatChannel.Expectation
public import TruthMines.LargeAlphabetDeletion.Uniform

/-!
# Mutual information and posterior tests
-/

@[expose] public section

namespace TruthMines.RepeatChannel

noncomputable section

open Finset Real LargeAlphabetDeletion

variable {q n : ℕ} {β : Type}

def input (P : Law q n) : Experiment (Word q) where
  E f := ∑ x ∈ words q n, P.p x * f x
  const c := by rw [← sum_mul, P.total, one_mul]
  mono h := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (P.nonneg _ hx)
  add _ _ := by simp [mul_add, sum_add_distrib]
  mul c _ := by simp only [mul_sum, mul_left_comm]
  finite := ⟨words q n, fun _ _ h => sum_congr rfl fun x hx => by rw [h x hx]⟩

lemma input_mono (P : Law q n) {f g : Word q → ℝ}
    (h : ∀ x ∈ words q n, 0 < P.p x → f x ≤ g x) :
    (input P).E f ≤ (input P).E g := by
  apply sum_le_sum
  intro x hx
  rcases (P.nonneg x hx).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h x hx hp) hp.le

variable (W : Word q → Experiment β) (P : Law q n)

/-- Expected log likelihood ratio between the channel and output marginal. -/
def info : ℝ := (input P).E fun x => (W x).E fun y =>
  log ((W x).mass y / ((input P).bind W).mass y)

/-- Per-letter supremum over input laws and finite observation resolutions. -/
def rate (V : ℕ → Word q → Experiment β) (n : ℕ) : ℝ :=
  sSup (Set.range fun t : ℕ × Law q n => info (V t.1) t.2 / n)

def cap (V : ℕ → Word q → Experiment β) : ℝ :=
  sInf (Set.range fun n : ℕ => rate V (n+1))

lemma output_eq (y : β) : ((input P).bind W).mass y =
    ∑ x ∈ words q n, P.p x * (W x).mass y := rfl

lemma output_pos {x : Word q} (hx : x ∈ words q n) (hp : 0 < P.p x)
    {y : β} (hy : 0 < (W x).mass y) : 0 < ((input P).bind W).mass y := by
  rw [output_eq]
  exact (mul_pos hp hy).trans_le (single_le_sum
    (f := fun z => P.p z * (W z).mass y)
    (fun z hz => mul_nonneg (P.nonneg _ hz) ((W z).mass_nonneg _)) hx)

def test (f : Word q → β → ℝ) : ℝ := (input P).E fun x => (W x).E (f x)

/-- A posterior test whose gain dominates the true information.
The extra unit of budget avoids logarithms of zero off the joint support. -/
theorem posterior :
    ∃ f : Word q → β → ℝ, (∀ y, (input P).E (fun x => exp (f x y)) ≤ 2) ∧
      info W P ≤ test W P f := by
  let Q := (input P).bind W
  let f (x : Word q) (y : β) := log (1 + (W x).mass y / Q.mass y)
  refine ⟨f, fun y => ?_, input_mono P fun x hx hp => (W x).mono_mass fun y hy => ?_⟩
  · have he (x : Word q) : exp (f x y) = 1 + (Q.mass y)⁻¹ * (W x).mass y := by
      have h := div_nonneg ((W x).mass_nonneg y) (Q.mass_nonneg y)
      unfold f
      rw [exp_log (by linarith : 0 < 1 + (W x).mass y / Q.mass y),
        div_eq_inv_mul]
    simp_rw [he]
    rw [Experiment.add, Experiment.const, Experiment.mul]
    change 1 + (Q.mass y)⁻¹ * Q.mass y ≤ 2
    by_cases h : Q.mass y = 0
    · simp [h]
    rw [inv_mul_cancel₀ h]
    norm_num
  · have hm := output_pos W P hx hp hy
    exact log_le_log (div_pos hy hm) (le_add_of_nonneg_left zero_le_one)

lemma row_test (f : Word q → β → ℝ) {x : Word q} (hx : x ∈ words q n) (hp : 0 < P.p x) :
    (W x).E (f x) ≤ (W x).E (fun y =>
      log ((W x).mass y / ((input P).bind W).mass y)) +
      (((input P).bind W).E (fun y => exp (f x y)) - 1) := by
  classical
  let Q := (input P).bind W
  obtain ⟨s,hs⟩ := (W x).expand
  obtain ⟨t,ht⟩ := Q.expand
  let u := s ∪ t
  have hw := (W x).expand_on hs (show s ⊆ u from subset_union_left)
  have hq := Q.expand_on ht (show t ⊆ u from subset_union_right)
  have h1 := hw (fun _ => 1)
  simp only [Experiment.point_const, mul_one] at h1
  change _ ≤ (W x).E _ + (Q.E _ - 1)
  rw [hw, hw, hq, h1, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rcases ((W x).mass_nonneg y).eq_or_lt with he|hy
  · simpa only [← he, zero_mul, sub_zero, zero_add] using
      mul_nonneg (Q.mass_nonneg y) (exp_pos (f x y)).le
  have hm : 0 < Q.mass y := output_pos W P hx hp hy
  have hl := log_loss hy.le (mul_pos hm (exp_pos (f x y)))
  rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at hl
  change _ ≤ (W x).mass y * log ((W x).mass y / Q.mass y) + _
  rw [log_div hy.ne' hm.ne']
  linarith only [hl]

lemma test_le (f : Word q → β → ℝ) (c : ℝ)
    (h : ∀ y, (input P).E (fun x => exp (f x y)) ≤ 1+c) :
    test W P f ≤ info W P + c := by
  let Q := (input P).bind W
  apply (input_mono P (fun _ hx hp => row_test W P f hx hp)).trans
  rw [Experiment.add]
  refine add_le_add le_rfl ?_
  rw [Experiment.sub, Experiment.const]
  have hb : Q.E (fun y => ∑ x ∈ words q n, P.p x * exp (f x y)) ≤ 1+c := Q.upper h
  rw [Q.sum] at hb
  simp only [Q.mul] at hb
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact hb)

lemma trivial_info : info W P ≤ (q : ℝ)^n := by
  have ht (x : Word q) (hx : x ∈ words q n) (hp : 0 < P.p x) :
      (W x).E (fun y => log ((W x).mass y / ((input P).bind W).mass y)) ≤ (P.p x)⁻¹ := by
    rw [← (W x).const (P.p x)⁻¹]
    apply (W x).mono_mass
    intro y hy
    have hm := output_pos W P hx hp hy
    have h := log_le_sub_one_of_pos (div_pos hy hm)
    apply h.trans
    apply (sub_le_self _ zero_le_one).trans
    rw [div_le_iff₀ hm, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm, output_eq]
    exact single_le_sum (f := fun z => P.p z * (W z).mass y)
      (fun z hz => mul_nonneg (P.nonneg _ hz) ((W z).mass_nonneg _)) hx
  have ht' : (q:ℝ)^n = ∑ _x ∈ words q n, (1:ℝ) := by simp
  rw [ht']
  apply sum_le_sum
  intro x hx
  rcases (P.nonneg _ hx).eq_or_lt with he|hp
  · simp [← he]
  exact (mul_le_mul_of_nonneg_left (ht x hx hp) hp.le).trans (mul_inv_cancel₀ hp.ne').le

variable (V : ℕ → Word q → Experiment β)

lemma rate_lower {R : ℝ} (h : R * n ≤ info (V 0) P) (hn : 0 < n) :
    R ≤ rate V n := by
  have hB : BddAbove (Set.range fun t : ℕ × Law q n => info (V t.1) t.2 / n) := by
    refine ⟨(q:ℝ)^n / n, ?_⟩
    rintro _ ⟨⟨m,Q⟩,rfl⟩
    exact div_le_div_of_nonneg_right (trivial_info (V m) Q) (by positivity)
  exact ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr h).trans (le_csSup hB
    (Set.mem_range_self (f := fun t : ℕ × Law q n => info (V t.1) t.2 / n) (0,P)))

lemma rate_nonneg (hq : 0 < q) (hn : 0 < n) : 0 ≤ rate V n := by
  let Q := uniformLaw hq n
  apply rate_lower Q V _ hn
  have h := test_le (V 0) Q (fun _ _ => 0) 0 (by simp)
  simpa [test] using h

open Filter Topology

lemma cap_le (hq : 0 < q) {U C : ℝ}
    (h : ∀ (n m : ℕ) (Q : Law q n), info (V m) Q ≤ n * U + log ((n:ℝ)+1) + C) :
    cap V ≤ U := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have small : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have endpt : Tendsto (fun n : ℕ => U + (log 2 + C + log ((n:ℝ)+1))/((n:ℝ)+1))
      atTop (𝓝 U) := by
    simpa only [Function.comp_def, add_div, add_zero] using
      (tendsto_const_nhds (x := U)).add
        (((lim.const_div_atTop (log 2)).add (lim.const_div_atTop C)).add (small.comp lim))
  apply ge_of_tendsto endpt
  apply Eventually.of_forall
  intro n
  have h0 : BddBelow (Set.range fun n : ℕ => rate V (n+1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m,rfl⟩
    exact rate_nonneg V hq (by omega)
  apply (csInf_le h0 (Set.mem_range_self n)).trans
  apply csSup_le
  · exact ⟨_, (0,uniformLaw hq (n+1)), rfl⟩
  rintro _ ⟨⟨m,Q⟩, rfl⟩
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hl := log_le_log (by positivity : 0 < (n:ℝ)+1+1)
    (show (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) by linarith)
  rw [log_mul (by norm_num) hn.ne'] at hl
  have hu := h (n+1) m Q
  rw [Nat.cast_add, Nat.cast_one] at hu
  rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith only [hu, hl]

end

end TruthMines.RepeatChannel
