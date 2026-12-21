module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt

/-!
# Odd-prime exponent-word collisions and logarithmic radical savings

Shared arithmetic reduction from close pairs of natural-number exponent words modulo `2^m` to
primitive `abc` triples with large logarithmic radical savings, together with the scale-growth
and AM–GM height-versus-radical comparison lemmas shared across `ExceptionalAbc`,
`CrossPolytopePacking`, and `AbcSpectrum`:
* `wordDist`, `wordDist_comm_of_sum_eq`, `wordDist_add` — one-sided exponent-word discrepancy and
  its equal-sum symmetry and `ℓ¹` sum decomposition;
* `choose_power` — dyadic modulus selection `u + log 2 ≤ m * log 2` with `2^m ≤ 4 * exp u`;
* `value`, `value_pos`, `triple_with_ratio`, `triple_of_collision` — odd prime-power evaluation
  `∏ i, p i ^ x i` and common-factor cancellation of a `MOD 2^m` collision to a primitive triple
  `a + b = c` (retaining the reduced word ratio in `triple_with_ratio`);
* `eventually_log_cube`, `eventually_log_log`, `compare_saving_with_factor` — asymptotic
  logarithmic slack bounds and AM–GM optimization of `κ * √H / log H < G + K`.
-/

@[expose] public noncomputable section

open Filter Finset Real UniqueFactorizationMonoid

namespace TruthMines.Core.NumberTheory.AbcCounting.PrimeWords

variable {ι : Type*} [Fintype ι] {p : ι → ℕ} {m : ℕ} {κ ε X H B G K n : ℝ}

/-- The one-sided discrepancy `∑ i, max(x i - y i, 0)` of two natural-number exponent vectors. -/
def wordDist (x y : ι → ℕ) : ℝ := ∑ i, ((x i - y i : ℕ) : ℝ)

lemma wordDist_comm_of_sum_eq {x y : ι → ℕ} (h : ∑ i, x i = ∑ i, y i) :
    wordDist x y = wordDist y x := by
  have e : ∑ i, (x i - y i) + ∑ i, y i = ∑ i, (y i - x i) + ∑ i, x i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    omega
  rw [h] at e
  unfold wordDist
  exact_mod_cast Nat.add_right_cancel e

lemma wordDist_add (x y : ι → ℕ) :
    wordDist x y + wordDist y x = ∑ i, |(x i : ℝ) - y i| := by
  rw [wordDist, wordDist, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (y i) (x i) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma choose_power {u : ℝ} (hu : 0 ≤ u) :
    ∃ m : ℕ, 1 ≤ m ∧ u + log 2 ≤ m * log 2 ∧ ((2 : ℝ) ^ m) ≤ 4 * exp u := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨⌈u / log 2⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · push_cast
    linarith [(div_le_iff₀ hp).mp (Nat.le_ceil (u / log 2))]
  · have h := (lt_div_iff₀ hp).mp (show (⌈u / log 2⌉₊ : ℝ) - 1 < u / log 2 by
      linarith [Nat.ceil_lt_add_one (div_nonneg hu hp.le)])
    calc
      _ = exp (((⌈u / log 2⌉₊ + 1 : ℕ) : ℝ) * log 2) := by
        rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ exp (log 2 + log 2 + u) := by
        rw [exp_le_exp]
        push_cast
        linarith
      _ = _ := by
        rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
        ring

/-- Product of prime powers `∏ i, p i ^ x i` attached to an exponent word `x`. -/
def value (p x : ι → ℕ) : ℕ := ∏ i, p i ^ x i

lemma value_pos (hp : ∀ i, (p i).Prime) (x : ι → ℕ) : 0 < value p x :=
  prod_pos fun i _ => pow_pos (hp i).pos _

private lemma value_mul (p x y : ι → ℕ) :
    value p x * value p y = value p (fun i => x i + y i) := by
  simp [value, pow_add, prod_mul_distrib]

private lemma radical_value (p x : ι → ℕ) :
    radical (value p x) ∣ ∏ i, p i :=
  radical_prod_dvd.trans (prod_dvd_prod_of_dvd _ _ fun _ _ =>
    radical_pow_dvd.trans radical_dvd_self)

private lemma coprime_sub (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x y : ι → ℕ) : Nat.Coprime (value p (x - y)) (value p (y - x)) := by
  apply Nat.Coprime.prod_left
  intro i _
  apply Nat.Coprime.prod_right
  intro j _
  by_cases e : i = j
  · subst j
    rcases le_total (x i) (y i) with h | h <;> simp [Nat.sub_eq_zero_of_le h]
  · exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne e)).pow _ _

private lemma le_of_value_sub_eq_one (hp : ∀ i, (p i).Prime) {x y : ι → ℕ}
    (h : value p (x - y) = 1) : x ≤ y := by
  intro i
  have hd : p i ^ (x i - y i) ∣ value p (x - y) := dvd_prod_of_mem _ (mem_univ i)
  rw [h, Nat.dvd_one, Nat.pow_eq_one] at hd
  exact Nat.sub_eq_zero_iff_le.mp (hd.resolve_left (hp i).ne_one)

private lemma value_ne (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {x y : ι → ℕ} (h : x ≠ y) : value p (x - y) ≠ value p (y - x) := by
  intro e
  have hc := coprime_sub hp hinj x y
  rw [e, Nat.coprime_self] at hc
  exact h (le_antisymm (le_of_value_sub_eq_one hp (e.trans hc)) (le_of_value_sub_eq_one hp hc))

private lemma cancel (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    {x y : ι → ℕ} (h : value p x ≡ value p y [MOD 2 ^ m]) :
    value p (x - y) ≡ value p (y - x) [MOD 2 ^ m] := by
  let z := fun i => min (x i) (y i)
  have hc : Nat.Coprime (2 ^ m) (value p z) :=
    Nat.Coprime.prod_right fun i _ =>
      ((Nat.coprime_primes Nat.prime_two (hp i)).mpr (hodd i).ne).pow _ _
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [value_mul, value_mul]
  have hx : (fun i => z i + (x - y) i) = x := by
    funext i
    simp [z, add_comm, Nat.sub_add_min_cancel]
  have hy : (fun i => z i + (y - x) i) = y := by
    funext i
    simp only [z, Pi.sub_apply]
    rw [add_comm, min_comm, Nat.sub_add_min_cancel]
  rwa [hx, hy]

private lemma log_value (hp : ∀ i, (p i).Prime) (hX : ∀ i, (p i : ℝ) ≤ X)
    (x y : ι → ℕ) : log (value p (x - y)) ≤ wordDist x y * log X := by
  have hpos (i : ι) : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
  rw [value, Nat.cast_prod, log_prod (by
    intro i _
    exact_mod_cast (pow_pos (hp i).pos _).ne'), wordDist, sum_mul]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_pow, log_pow, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (log_le_log (hpos i) (hX i)) (by positivity)

private lemma radical_saving {a b c P : ℕ} (ha : 0 < a) (hab : a + b = c)
    (hP : 0 < P) (hbc : radical (b * c) ∣ P) (ha' : 2 ^ m ∣ a) :
    2 ^ m * radical (a * b * c) ≤ c * 2 * P := by
  obtain ⟨k, rfl⟩ := ha'
  have hk : 0 < k := Nat.pos_of_mul_pos_left ha
  have hdiv : radical (2 ^ m * k * b * c) ∣ (2 * k) * P := by
    rw [mul_assoc (2 ^ m * k)]
    exact radical_mul_dvd.trans (Nat.mul_dvd_mul
      (radical_mul_dvd.trans (Nat.mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
        radical_dvd_self)) hbc)
  calc
    _ ≤ 2 ^ m * (2 * k * P) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hdiv)
    _ = (2 ^ m * k) * 2 * P := by ring
    _ ≤ _ := by
      have h : 2 ^ m * k ≤ c := by omega
      gcongr

private lemma make_triple (hp : ∀ i, (p i).Prime) {b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hcop : Nat.Coprime b c) (hmod : b ≡ c [MOD 2 ^ m])
    (hrad : radical (b * c) ∣ ∏ i, p i) (hheight : log c ≤ B) :
    ∃ a : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      m * log 2 ≤ log c ∧ log c ≤ B ∧
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) := by
  have ha : 0 < c - b := Nat.sub_pos_of_lt hbc
  have hsum : c - b + b = c := Nat.sub_add_cancel hbc.le
  have hc : 0 < c := by omega
  have hP : 0 < ∏ i, p i := prod_pos fun i _ => (hp i).pos
  refine ⟨c - b, ha, hb, hsum, (Nat.coprime_sub_self_left hbc.le).mpr hcop.symm,
    ?_, hheight, ?_⟩
  · have h : 2 ^ m ≤ c := (Nat.le_of_dvd ha hmod.dvd').trans (Nat.sub_le _ _)
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  · have h := radical_saving ha hsum hP hrad hmod.dvd'
    have h' := log_le_log (x := ((2 ^ m * radical ((c - b) * b * c) : ℕ) : ℝ))
      (y := ((c * 2 * ∏ i, p i : ℕ) : ℝ))
      (by exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < 2) m) (Nat.radical_pos _))
      (by exact_mod_cast h)
    have h₁ : (0 : ℝ) < radical ((c - b) * b * c) := by exact_mod_cast Nat.radical_pos _
    have h₂ : (0 : ℝ) < ∏ i, (p i : ℝ) := by exact_mod_cast hP
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_prod, log_mul (by positivity) h₁.ne',
      log_pow, log_mul (by positivity) h₂.ne', log_mul (by positivity) (by norm_num),
      log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero)] at h'
    exact h'

/-- Common-factor cancellation from a `MOD 2^m` collision of distinct exponent words to a primitive
`abc` triple, retaining the reduced word ratio for multiplicity coloring. -/
theorem triple_with_ratio (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hodd : ∀ i, 2 < p i) (hX : ∀ i, (p i : ℝ) ≤ X) (hx : 1 ≤ X) {x y : ι → ℕ}
    (hne : x ≠ y) (h : value p x ≡ value p y [MOD 2 ^ m])
    (hd : wordDist x y ≤ B) (hd' : wordDist y x ≤ B) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      m * log 2 ≤ log c ∧ log c ≤ B * log X ∧
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) ∧
      (value p x * c = value p y * b ∨ value p x * b = value p y * c) := by
  have hcop := coprime_sub hp hinj x y
  have hmod := cancel hp hodd h
  have hrad : radical (value p (x - y) * value p (y - x)) ∣ ∏ i, p i := by
    rw [value_mul]
    exact radical_value _ _
  have eq : value p x * value p (y - x) = value p y * value p (x - y) := by
    rw [value_mul, value_mul]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    omega
  rcases (value_ne hp hinj hne).lt_or_gt with hlt | hlt
  · obtain ⟨a, ha, hb, hab, hc, hl, hu, hs⟩ :=
      make_triple hp (value_pos hp _) hlt hcop hmod hrad
        ((log_value hp hX y x).trans (mul_le_mul_of_nonneg_right hd' (log_nonneg hx)))
    exact ⟨a, _, _, ha, hb, hab, hc, hl, hu, hs, .inl eq⟩
  · rw [mul_comm] at hrad
    obtain ⟨a, ha, hb, hab, hc, hl, hu, hs⟩ :=
      make_triple hp (value_pos hp _) hlt hcop.symm hmod.symm hrad
        ((log_value hp hX x y).trans (mul_le_mul_of_nonneg_right hd (log_nonneg hx)))
    exact ⟨a, _, _, ha, hb, hab, hc, hl, hu, hs, .inr eq⟩

/-- Common-factor cancellation from a `MOD 2^m` collision of distinct exponent words to a primitive
`abc` triple. -/
theorem triple_of_collision (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hodd : ∀ i, 2 < p i) (hX : ∀ i, (p i : ℝ) ≤ X) (hx : 1 ≤ X) {x y : ι → ℕ}
    (hne : x ≠ y) (h : value p x ≡ value p y [MOD 2 ^ m])
    (hd : wordDist x y ≤ B) (hd' : wordDist y x ≤ B) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      m * log 2 ≤ log c ∧ log c ≤ B * log X ∧
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) := by
  obtain ⟨a, b, c, ha, hb, hab, hc, hl, hu, hs, _⟩ :=
    triple_with_ratio hp hinj hodd hX hx hne h hd hd'
  exact ⟨a, b, c, ha, hb, hab, hc, hl, hu, hs⟩

lemma eventually_log_cube (hε : 0 < ε) (he : ε < 1 / 4) :
    ∀ᶠ X : ℝ in atTop, 5 * (log X) ^ 3 < ε * (1 - ε) * X := by
  have h : Tendsto (fun X : ℝ => log X ^ 3 / X) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h₁ : 0 < 1 - ε := by linarith
  filter_upwards [h.eventually_lt_const (by positivity : 0 < ε * (1 - ε) / 5),
    eventually_gt_atTop (0 : ℝ)] with X hX hpos
  linarith only [(div_lt_iff₀ hpos).mp hX]

lemma eventually_log_log (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, log (log X) - c ≤ ε * log X := by
  have h : Tendsto (fun X : ℝ => log X / X) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  apply tendsto_log_atTop.eventually (p := fun y => log y - c ≤ ε * y)
  filter_upwards [h.eventually_lt_const (by positivity : 0 < ε / 2),
    eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-2 * c / ε)] with y h₁ h₂ h₃
  linarith only [(div_lt_iff₀ h₂).mp h₁, (div_lt_iff₀ hε).mp h₃]

private lemma correction_mono (hH : 0 < H) (hlog : 2 ≤ log H) (hle : H ≤ B) :
    √H / log H ≤ √B / log B := by
  have hB := hH.trans_le hle
  have hs := sqrt_pos.mpr hH
  have ht := sqrt_pos.mpr hB
  have hu : 1 ≤ √B / √H := (one_le_div hs).mpr (sqrt_le_sqrt hle)
  have hv := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne', log_sqrt hB.le, log_sqrt hH.le] at hv
  have hw : log B ≤ (√B / √H) * log H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hlog)]
  rw [div_le_div_iff₀ (by linarith : 0 < log H) (by linarith [log_le_log hH hle] : 0 < log B)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hs] at hw
  linarith

private lemma height_log_lower {F : ℝ} (hf : 0 < F) (hε : 0 < ε) (he : ε < 1 / 4) (hx : 0 < X)
    (hl : 0 < log X) (hn : (1 - ε) * X ≤ n * (log X) ^ 2)
    (hk : ε * n ≤ K) (hB : 0 < B) (e : B = F * X * K * log X)
    (hj : log (log X) - log (F * ε * (1 - ε)) ≤ ε * log X) :
    (2 - ε) * log X ≤ log B := by
  have hθ : 0 < 1 - ε := by linarith
  have hq : 0 < F * ε * (1 - ε) := by positivity
  have h : F * ε * (1 - ε) * X ^ 2 ≤ B * log X := by
    rw [e]
    calc
      _ = F * X * ε * ((1 - ε) * X) := by ring
      _ ≤ F * X * ε * (n * (log X) ^ 2) := by gcongr
      _ = F * X * (ε * n) * (log X) ^ 2 := by ring
      _ ≤ F * X * K * (log X) ^ 2 := by gcongr
      _ = _ := by ring
  have h' := log_le_log (by positivity) h
  rw [log_mul hq.ne' (by positivity), log_pow, log_mul hB.ne' hl.ne'] at h'
  push_cast at h'
  linarith only [h', hj]

private lemma compare_squares {F : ℝ} (hf : 0 < F) (he : ε < 1 / 4)
    (hc : κ ^ 2 * F < 4 * (2 - ε) ^ 2 * (1 - ε))
    (hx : 0 < X) (hl : 0 < log X) (hG : (1 - ε) * X < G * log X)
    (hk : 0 < K) (e : B = F * X * K * log X)
    (hlog : (2 - ε) * log X ≤ log B) :
    (κ * √B) ^ 2 < ((G + K) * log B) ^ 2 := by
  have hb : 0 < B := by rw [e]; positivity
  have he' : 0 < 2 - ε := by linarith
  have hg : 0 < G := pos_of_mul_pos_left
    (lt_trans (mul_pos (by linarith : 0 < 1 - ε) hx) hG) hl.le
  rw [mul_pow, sq_sqrt hb.le, mul_pow]
  calc
    _ = (κ ^ 2 * F) * (X * K * log X) := by rw [e]; ring
    _ < (4 * (2 - ε) ^ 2 * (1 - ε)) * (X * K * log X) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    _ = 4 * (2 - ε) ^ 2 * ((1 - ε) * X) * (K * log X) := by ring
    _ ≤ 4 * (2 - ε) ^ 2 * (G * log X) * (K * log X) := by gcongr
    _ = (4 * G * K) * ((2 - ε) * log X) ^ 2 := by ring
    _ ≤ (G + K) ^ 2 * (log B) ^ 2 := by
      have hm : 4 * G * K ≤ (G + K) ^ 2 := by nlinarith [sq_nonneg (G - K)]
      gcongr

/-- AM–GM comparison converting prime-deficit and word-cost bounds into `κ * √H / log H < G + K`
for any positive logarithmic-height prefactor `F`. -/
theorem compare_saving_with_factor {F : ℝ} (hf : 0 < F) (hκ : 0 < κ) (hε : 0 < ε)
    (he : ε < 1 / 4) (hc : κ ^ 2 * F < 4 * (2 - ε) ^ 2 * (1 - ε))
    (hx : 0 < X) (hl : 0 < log X) (hG : (1 - ε) * X < G * log X)
    (hn : (1 - ε) * X ≤ n * (log X) ^ 2) (hk : ε * n ≤ K) (hK : 0 < K)
    (hj : log (log X) - log (F * ε * (1 - ε)) ≤ ε * log X)
    (hH : 0 < H) (hlog : 2 ≤ log H) (hB : H ≤ F * X * K * log X) :
    κ * √H / log H < G + K := by
  let B := F * X * K * log X
  have hb := hH.trans_le hB
  have hlB : 0 < log B := by linarith [log_le_log hH hB]
  have hg : 0 < G := pos_of_mul_pos_left
    (lt_trans (mul_pos (by linarith : 0 < 1 - ε) hx) hG) hl.le
  have he₁ := height_log_lower hf hε he hx hl hn hk hb rfl hj
  have hs := compare_squares hf he hc hx hl hG hK rfl he₁
  rw [mul_div_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (correction_mono hH hlog hB) hκ.le) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hlB]
  by_contra! h
  exact (not_le_of_gt hs) (pow_le_pow_left₀ (by positivity) h _)

end TruthMines.Core.NumberTheory.AbcCounting.PrimeWords
