module

public import TruthMines.Results.RepeatChannel.Duration

/-!
# A strict discount for the first hidden repeat
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable (R : Durations) {q n k : ℕ}

open scoped Classical in
lemma atom_lower (P : Experiment ℕ) (j : ℕ) (f : ℕ → ℝ) :
    P.mass j * exp (f j) ≤ P.E (fun i => exp (f i)) := by
  rw [mul_comm, Experiment.mass, ← P.mul]
  apply P.mono
  intro i
  split
  · subst i
    simp
  simpa using (exp_pos (f i)).le

lemma pair_cost (hq : 2 ≤ q) (hn : 1 ≤ n) {j : ℕ} (hj : 0 < (R 0).mass j)
    (f : ℕ → ℝ) :
    (R 1).E f ≤ log ((surrogate R hq n).E (fun i => exp (f i))) +
      log q + 2 * log 2 - (R 1).mass j * (log q + log ((R 0).mass j)) := by
  let e (i : ℕ) := exp (f i)
  let a := (R 0).mass j
  have ha : 0 < a := hj
  let b := log q + log a
  let c := log q + 2 * log 2
  let u (i : ℕ) := f i + b * (if j = i then 1 else 0) - c
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have he (i : ℕ) : 0 ≤ e i := (exp_pos _).le
  have ec : exp c = q * (2:ℝ)^2 := by
    unfold c
    rw [exp_add, exp_log hq0, show (2:ℝ)*log 2 = log ((2:ℝ)^2) by
      rw [log_pow]; norm_num, exp_log (by norm_num)]
  have he' (i : ℕ) :
      exp (u i) ≤ ((q:ℝ)⁻¹/4) * e i + a * e j / 4 := by
    unfold u
    rw [exp_sub, ec]
    by_cases h : j = i
    · subst i
      rw [ite_eq_left rfl, mul_one, exp_add, show exp b = (q:ℝ) * a by
        rw [show b = log q + log a by rfl, exp_add, exp_log hq0, exp_log ha]]
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (he _))
      unfold e
      exact le_of_eq (by field_simp; ring)
    rw [ite_eq_right h, mul_zero, add_zero]
    apply le_add_of_le_of_nonneg _ (by have := he j; positivity)
    unfold e
    exact le_of_eq (by field_simp; ring)
  have he₁ := (R 1).mono he'
  rw [Experiment.add, Experiment.mul, Experiment.const] at he₁
  have he₂ := trial_lower R e he 0 hn
  norm_num at he₂
  have hu : (R 1).E (fun i => exp (u i)) ≤ (surrogate R hq n).E e := by
    rw [surrogate, Experiment.blend_eval]
    apply he₁.trans
    have hu₁ : a * e j / 4 ≤ (1-(q:ℝ)⁻¹)*(R 0).E e := by
      have hh : (q:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hqr
      have hm : a * e j ≤ (R 0).E e := atom_lower (R 0) j f
      nlinarith only [hm, mul_le_mul_of_nonneg_right hh ((R 0).nonneg he),
        (R 0).nonneg he]
    linarith only [hu₁, mul_le_mul_of_nonneg_left he₂ (by positivity : 0 ≤ (q:ℝ)⁻¹)]
  have hl := ((R 1).log_bound u).trans
    (log_le_log ((R 1).pos fun _ => exp_pos _) hu)
  unfold u at hl
  rw [Experiment.sub, Experiment.add, Experiment.mul, Experiment.const] at hl
  have hc : (R 1).E (fun i => if j = i then 1 else 0) = (R 1).mass j := by
    unfold Experiment.mass
    congr 1
    funext i
    by_cases h : j = i <;> simp [h]
  rw [hc] at hl
  unfold c b a e at hl
  linarith only [hl]

open Filter

/-- All sufficiently large alphabets have a common fixed fractional discount. -/
theorem discounted_cost {V : Family} (h : Overlap V) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ᶠ q : ℕ in atTop, ∀ hq : 2 ≤ q, ∀ m n k : ℕ, k ≤ n →
      ∀ f : ℕ → ℝ, (V m k).E f ≤
        log ((surrogate (V m) hq n).E (fun i => exp (f i))) + 2/q +
          (1-δ)*log q*k := by
  obtain ⟨a,p,ha,hp0,hm⟩ := h
  obtain ⟨i,_,hi⟩ := hm 0
  have hp1 : p ≤ 1 := hi.trans ((V 0 1).mass_le_one _)
  refine ⟨p/4, by positivity, by linarith, ?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (6 * log 2)),
    ht.eventually (eventually_ge_atTop
      ((2*log 2 - p*log a)/(3*p/4))), ht.eventually (eventually_ge_atTop (-log a))]
      with q hq₁ hq₂ hq₄
  change 6*log 2 ≤ log q at hq₁
  change _ ≤ log q at hq₂
  have hq₃ := (div_le_iff₀ (by positivity : 0 < 3*p/4)).mp hq₂
  change -log a ≤ log q at hq₄
  intro hq m n k hk f
  let R := V m
  obtain ⟨j,hj,hp⟩ := hm m
  have hz : 0 ≤ (2:ℝ)/q := by positivity
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hL : 0 ≤ log q := by linarith
  by_cases hk0 : k = 0
  · subst k
    simpa using base_cost R hq n f
  by_cases hk1 : k = 1
  · subst k
    have hc := pair_cost R hq hk (ha.trans_le hj) f
    have hh := mul_le_mul hp (add_le_add (le_refl (log q)) (log_le_log ha hj))
      (show 0 ≤ log q + log a by linarith) ((V m 1).mass_nonneg j)
    push_cast
    unfold R at hc
    linarith only [hq₃,hc,hz,hh]
  have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hc := full_cost R hq hk f
  have he : log q + ((k:ℝ)+1)*log 2 ≤ (1-p/4)*log q*k := by
    nlinarith only [mul_le_mul_of_nonneg_right hp1 (mul_nonneg hL (Nat.cast_nonneg k)),
      mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ (k:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hk2 hL]
  unfold R at hc
  linarith only [hc,he,hz]

end

end TruthMines.Results.RepeatChannel
