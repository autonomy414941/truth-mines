module

public import TruthMines.Core.NumberTheory.PowerFree.PeriodicCRT
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Finite inclusion-exclusion sieve, Euler product density, and univariate prefix comparison

Inclusion-exclusion over finite prime subsets, convergence and positivity criterion for the Euler
product of local densities, cutoff removal for `k`-th-power-free polynomial values, and two-scale
squarefree prefix cancellation on a single 1D fibre, consumed by `PolynomialPowerFree`,
`SquarefreeBoxes`, `UniformSquarefree`, `IntegralTwists`, and `RationalTwists`:

* **Finite prime-subset sieve**: `localProduct`, `survives`, `sifted`, `local_expansion`,
  `sifted_expansion`, and `finite_sieve`.
* **Euler product and local positivity criterion**: `density`, `summable_frequency`,
  `product_limit`, `factor_positive`, and `density_pos_iff`.
* **Cutoff removal and `k`-free counts**: `Free`, `free_two`, `count`, `survives_eventually`,
  `sifted_limit`, `error_le_total`, and `count_of_distribution`.
* **Two-scale squarefree prefix cancellation**: `prefix_monotone`, `prefix_short`, `prefix_error`,
  `prefix_sum`, `prefix_sieve`, and `prefix_means` comparing `(count F 2 N : ℝ) / N` against
  `(count F 2 H : ℝ) / H` for `N ≤ H ≤ 2 * N`.
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset
open scoped Topology Classical

namespace TruthMines.Core.NumberTheory.PowerFree

private lemma congruence_prod (F : ℤ[X]) (k n : ℕ) (s : Finset Nat.Primes) :
    congruence F (modulus s ^ k) n = ∏ p ∈ s, congruence F (p.val ^ k) n := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, congruence]
  | @insert p s hp ih =>
    rw [prod_insert hp, ← ih, modulus_insert hp, mul_pow]
    have hc := (modulus_coprime hp).pow k k
    have hd : p.val^k * modulus s^k ∣ value F n ↔
        p.val^k ∣ value F n ∧ modulus s^k ∣ value F n :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [congruence, hd]
    split_ifs <;> simp_all

private lemma expand (w : Nat.Primes → ℝ) (s : Finset Nat.Primes) :
    ∏ p ∈ s, (1-w p) = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * ∏ p ∈ t, w p := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg]

def localProduct (F : ℤ[X]) (k : ℕ) (s : Finset Nat.Primes) :=
  ∏ p ∈ s, (1 - frequency F k p.val)

def survives (F : ℤ[X]) (k n : ℕ) (s : Finset Nat.Primes) : ℝ :=
  if value F n = 0 then 0 else ∏ p ∈ s, (1 - congruence F (p.val ^ k) n)

def sifted (F : ℤ[X]) (k N : ℕ) (s : Finset Nat.Primes) :=
  ∑ n ∈ range N, survives F k n s

lemma local_expansion (F : ℤ[X]) (k : ℕ) (s : Finset Nat.Primes) :
    localProduct F k s = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * frequency F k (modulus t) := by
  simp only [localProduct, frequency_prod]
  exact expand _ _

lemma sifted_expansion (F : ℤ[X]) (k N : ℕ) (s : Finset Nat.Primes) :
    sifted F k N s = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * actual F k N (modulus t) := by
  simp only [sifted, actual, mul_sum]
  rw [sum_comm (s := s.powerset)]
  apply sum_congr rfl
  intro n _
  by_cases hn : value F n = 0
  · simp [hn, survives, hit]
  have he (m : ℕ) : hit F k m n = congruence F (m^k) n := by simp [hit, hn, congruence]
  simp only [survives, hn, ite_false, he, congruence_prod]
  exact expand _ _

theorem finite_sieve (F : ℤ[X]) (k N : ℕ) (s : Finset Nat.Primes)
    (hs : Summable (discrepancy F k N)) :
    |sifted F k N s - N * localProduct F k s| ≤ ∑' m, discrepancy F k N m := by
  rw [local_expansion, sifted_expansion, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (hs.sum_le_tsum (s.powerset.image modulus) (fun _ _ => abs_nonneg _))
  rw [sum_image modulus_injective.injOn]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm (N : ℝ), ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
  exact le_rfl

def density (F : ℤ[X]) (k : ℕ) := ∏' p : Nat.Primes, (1 - frequency F k p.val)

theorem summable_frequency {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) : Summable (frequency F (l+1)) := by
  have hs := summable_residues hn hw hl (Nat.cast_pos (α := ℝ) |>.mpr hl)
  have he : (1:ℝ) + l = ((l+1 : ℕ) : ℝ) := by push_cast; ring
  unfold frequency
  simpa only [he, rpow_neg (Nat.cast_nonneg _), rpow_natCast, div_eq_mul_inv] using hs

lemma prime_frequency {F : ℤ[X]} {k : ℕ} (h : Summable (frequency F k)) :
    Summable fun p : Nat.Primes => frequency F k p.val :=
  h.comp_injective (show Function.Injective (fun p : Nat.Primes => p.val) from
    fun _ _ he => Subtype.ext he)

theorem product_limit {F : ℤ[X]} {k : ℕ} (h : Summable (frequency F k)) :
    Tendsto (localProduct F k) atTop (𝓝 (density F k)) := by
  have hm : Multipliable (fun p : Nat.Primes => 1 - frequency F k p.val) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable (prime_frequency h).neg
  exact hm.hasProd

lemma factor_positive {F : ℤ[X]} {k : ℕ} {p : Nat.Primes} {n : ℕ}
    (hn : ¬ p.val^k ∣ value F n) : 0 < 1 - frequency F k p.val := by
  have hp := pow_pos p.property.pos k
  have hlt : rho F (p.val^k) < (p.val : ℝ)^k := by
    rw [rho_eq_card, ← Nat.cast_pow]
    apply Nat.cast_lt.mpr
    apply lt_of_lt_of_eq _ (card_range _)
    apply card_lt_card
    exact filter_ssubset.mpr ⟨n % (p.val^k), mem_range.mpr (Nat.mod_lt n hp),
      fun h => hn ((same_residue F (Nat.mod_modEq n _)).mp h)⟩
  have hh : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  exact sub_pos.mpr ((div_lt_one (pow_pos hh k)).mpr hlt)

theorem density_pos_iff {F : ℤ[X]} {k : ℕ} (h : Summable (frequency F k)) :
    0 < density F k ↔ ∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val^k ∣ value F n := by
  constructor
  · intro hp p
    by_contra! hfix
    have hh : frequency F k p.val = 1 := by
      have hn : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
      rw [frequency, rho_eq_card, filter_true_of_mem (fun n _ => hfix n), card_range,
        Nat.cast_pow, div_self (pow_pos hn _).ne']
    obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop ({p} : Finset Nat.Primes)).and
      ((product_limit h).eventually (lt_mem_nhds hp))).exists
    have hz : localProduct F k s = 0 := prod_eq_zero (singleton_subset_iff.mp hs) (by rw [hh, sub_self])
    exact (ne_of_gt hs') hz
  · intro hloc
    have hf (p : Nat.Primes) : 0 < 1 - frequency F k p.val := by
      obtain ⟨n,hn⟩ := hloc p
      exact factor_positive hn
    have hl : Summable fun p : Nat.Primes => log (1 - frequency F k p.val) := by
      simpa only [sub_eq_add_neg] using summable_log_one_add_of_summable (prime_frequency h).neg
    rw [density, ← rexp_tsum_eq_tprod hf hl]
    exact exp_pos _

def Free (k y : ℕ) : Prop := ∀ p : Nat.Primes, ¬p.val^k ∣ y

lemma free_two (y : ℕ) : Free 2 y ↔ Squarefree y := by
  rw [Nat.squarefree_iff_prime_squarefree]
  exact ⟨fun h p hp => by simpa [sq] using h ⟨p,hp⟩,
    fun h p => by simpa [sq] using h p.val p.property⟩

/-- Count on the half-open interval [0,N). -/
def count (F : ℤ[X]) (k N : ℕ) :=
  #((range N).filter (fun n => Free k (value F n)))

lemma survives_eventually (F : ℤ[X]) (k n : ℕ) :
    ∀ᶠ s in atTop, survives F k n s = if Free k (value F n) then 1 else 0 := by
  by_cases hn : Free k (value F n)
  · have hne : value F n ≠ 0 := by
      intro he
      exact hn ⟨2,Nat.prime_two⟩ (by rw [he]; exact dvd_zero _)
    apply Eventually.of_forall
    intro s
    rw [ite_eq_left hn, survives, ite_eq_right hne]
    exact prod_eq_one (fun p _ => by rw [congruence, ite_eq_right (hn p), sub_zero])
  · rw [ite_eq_right hn]
    unfold Free at hn
    push Not at hn
    obtain ⟨p,hp⟩ := hn
    filter_upwards [eventually_ge_atTop ({p} : Finset Nat.Primes)] with s hs
    rw [survives]
    split
    · rfl
    · exact prod_eq_zero (singleton_subset_iff.mp hs) (by rw [congruence, ite_eq_left hp, sub_self])

lemma sifted_limit (F : ℤ[X]) (k N : ℕ) :
    Tendsto (sifted F k N) atTop (𝓝 (count F k N : ℝ)) := by
  apply tendsto_const_nhds.congr'
  have hu : ∀ᶠ s in atTop, ∀ n ∈ range N,
      survives F k n s = if Free k (value F n) then 1 else 0 :=
    (eventually_all_finset _).mpr (fun i _ => survives_eventually F k i)
  filter_upwards [hu] with s h
  exact ((sum_congr rfl h).trans (sum_boole _ _)).symm

theorem error_le_total {F : ℤ[X]} {k N : ℕ} (h : Summable (frequency F k))
    (hs : Summable (discrepancy F k N)) :
    |(count F k N : ℝ) - N * density F k| ≤ ∑' m, discrepancy F k N m :=
  le_of_tendsto ((sifted_limit F k N).sub ((product_limit h).const_mul (N : ℝ))).abs
    (Eventually.of_forall (fun s => finite_sieve F k N s hs))

theorem count_of_distribution {F : ℤ[X]} {k : ℕ} {ε : ℝ} (h : Summable (frequency F k))
    (hu : Distribution F k 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(count F k N : ℝ) - N * density F k| ≤ C * (N : ℝ)^(1/(k : ℝ)+ε) := by
  obtain ⟨C,hC,hb⟩ := hu.unweighted
  exact ⟨C,hC,fun N hN => (error_le_total h (hb N hN).1).trans (hb N hN).2⟩

section PrefixComparison

variable {F : ℤ[X]} {N H m : ℕ}

lemma prefix_monotone (F : ℤ[X]) (h : N ≤ H) (m : ℕ) :
    actual F 2 N m ≤ actual F 2 H m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hit_nonneg ..

lemma prefix_short (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H) (hm : 0 < m)
    (h : (m : ℝ) ≤ √H) :
    √H * |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m| ≤
      4 * (m : ℝ) * actual F 2 H m + 6 * √H * F.natDegree := by
  have hh' : (0 : ℝ) < H := by exact_mod_cast hh
  have hq : m ^ 2 ≤ H := by
    have := (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (sq_sqrt hh'.le)
    exact_mod_cast this
  have hr : (N : ℝ) / H ≤ 1 := (div_le_one hh').mpr (by exact_mod_cast hn)
  have he : |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m| ≤
      2 * (rho F (m^2) + F.natDegree) := by
    refine (abs_sub_le _ (N * frequency F 2 m) _).trans ?_
    have heq : (N : ℝ) * frequency F 2 m - (N / (H : ℝ)) * actual F 2 H m =
        (N / (H : ℝ)) * ((H : ℝ) * frequency F 2 m - actual F 2 H m) := by field_simp
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)/H), abs_sub_comm
      ((H : ℝ) * frequency F 2 m), two_mul]
    exact add_le_add (small_error hf 2 N hm) ((mul_le_of_le_one_left
      (abs_nonneg _) hr).trans (small_error hf 2 H hm))
  have hs : √H * rho F (m^2) ≤ 2 * (m : ℝ) * (actual F 2 H m + F.natDegree) := by
    apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos hh')
    rw [← mul_assoc, mul_self_sqrt hh'.le]
    apply (relative F (pow_pos hm 2) hq).trans
    rw [Nat.cast_pow]
    calc
      _ ≤ 2 * (m : ℝ)^2 * (actual F 2 H m + F.natDegree) :=
        mul_le_mul_of_nonneg_left (raw_compare hf 2 H m).2 (by positivity)
      _ = (m : ℝ) * (2 * m * (actual F 2 H m + F.natDegree)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by have := actual_nonneg F 2 H m; positivity)
  linarith only [mul_le_mul_of_nonneg_left he (sqrt_nonneg (H : ℝ)), hs,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) F.natDegree)]

theorem prefix_error (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H) (hm : 0 < m) :
    √H * |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m| ≤
      4 * (min (m : ℝ) (H : ℝ) * actual F 2 H m) +
        if (m : ℝ) ≤ √H then 6 * √H * F.natDegree else 0 := by
  have hB : √H ≤ (H : ℝ) := sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hh))
  by_cases h : (m : ℝ) ≤ √H
  · rw [ite_eq_left h, min_eq_left (h.trans hB), ← mul_assoc]
    exact prefix_short hf hn hh hm h
  rw [ite_eq_right h, add_zero]
  have hr : (N : ℝ) / H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  have ha := actual_nonneg F 2 H m
  have he := abs_sub_le_of_le_of_le (actual_nonneg F 2 N m) (prefix_monotone F hn m)
    (show 0 ≤ (N / (H : ℝ)) * actual F 2 H m by positivity)
    (mul_le_of_le_one_left ha hr)
  rw [sub_zero] at he
  refine (mul_le_mul (le_min (le_of_not_ge h) hB) he (abs_nonneg _) (by positivity)).trans ?_
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma prefix_sum (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H)
    (s : Finset ℕ) (hs : ∀ m ∈ s, Squarefree m) :
    √H * (∑ m ∈ s, |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m|) ≤
      4 * (∑ m ∈ s, min (m : ℝ) (H : ℝ) * actual F 2 H m) + 6 * H * F.natDegree := by
  let t := s.filter (fun m : ℕ => (m : ℝ) ≤ √H)
  have hc : (#t : ℝ) ≤ √H := by
    have ht : t ⊆ Icc 1 ⌊√(H : ℝ)⌋₊ := by
      intro m hm
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hs m h₁).ne_zero,Nat.le_floor h₂⟩
    refine le_trans (b := (⌊√(H : ℝ)⌋₊ : ℝ)) ?_ (Nat.floor_le (by positivity))
    exact Nat.cast_le.mpr ((card_le_card ht).trans (by simp))
  rw [mul_sum]
  apply (sum_le_sum (s := s) (fun m hm => prefix_error hf hn hh
    (Nat.pos_of_ne_zero (hs m hm).ne_zero))).trans
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ √H * (6 * √H * (F.natDegree : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      linarith only [congrArg (fun x : ℝ => x * F.natDegree) (sq_sqrt (Nat.cast_nonneg (α := ℝ) H))]

lemma prefix_sieve (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H) {A : ℝ}
    (h : ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
      ∑ m ∈ s, min (m : ℝ) (H : ℝ) * actual F 2 H m ≤ A) :
    √H * |(count F 2 N : ℝ) - (N / (H : ℝ)) * count F 2 H| ≤
      4 * A + 6 * H * F.natDegree := by
  refine le_of_tendsto (((sifted_limit F 2 N).sub
    ((sifted_limit F 2 H).const_mul (N / (H : ℝ)))).abs.const_mul (√H)) ?_
  refine Eventually.of_forall fun s => ?_
  let t := s.powerset.image modulus
  have ht (m) (hm : m ∈ t) : Squarefree m := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hm
    exact modulus_squarefree u
  apply le_trans _ ((prefix_sum hf hn hh t ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h t ht) (by norm_num)) le_rfl))
  rw [sifted_expansion, sifted_expansion, mul_sum, ← sum_sub_distrib,
    show t = s.powerset.image modulus from rfl, sum_image modulus_injective.injOn]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro u _
  rw [mul_left_comm (N / (H : ℝ)), ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]

theorem prefix_means (hf : F ≠ 0) (hn : N ≤ H) (hl : H ≤ 2*N) (hh : 0 < H)
    {A ε : ℝ} (ha : 0 < A) (he : 0 < ε)
    (h : ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
      ∑ m ∈ s, min (m : ℝ) (H : ℝ) * actual F 2 H m ≤ A * (H : ℝ)^(1+ε)) :
    |(count F 2 N : ℝ)/N - (count F 2 H : ℝ)/H| ≤
      (8*A + 12*F.natDegree) * (H : ℝ)^(ε-1/2) := by
  have hN : 0 < N := by omega
  have hH : (0 : ℝ) < H := by positivity
  have heq : √H * (H : ℝ) * (H : ℝ)^(ε-1/2) = (H : ℝ)^(1+ε) := by
    rw [sqrt_eq_rpow, mul_comm _ (H : ℝ), mul_assoc, ← rpow_add hH,
      show 1/(2:ℝ) + (ε-1/2) = ε by ring, rpow_add hH 1, rpow_one]
  have hl' : (H : ℝ) ≤ 2*N := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < √H * N by positivity)
  have he' : (N : ℝ) * ((count F 2 N : ℝ)/N - (count F 2 H : ℝ)/H) =
      (count F 2 N : ℝ) - N / (H : ℝ) * count F 2 H := by field_simp
  rw [mul_assoc]
  have hb := prefix_sieve hf hn hh h
  have hp : (H : ℝ) ≤ (H : ℝ)^(1+ε) := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ H by exact_mod_cast hh) (show (1 : ℝ) ≤ 1 + ε by linarith)
  calc
    _ = √H * |(count F 2 N : ℝ) - N / (H : ℝ) * count F 2 H| := by
      rw [← he', abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ (4*A+6*F.natDegree) * (H : ℝ)^(1+ε) := by
      linarith only [hb,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) F.natDegree)]
    _ = √H * (H : ℝ) * ((4*A+6*F.natDegree) * (H : ℝ)^(ε-1/2)) := by rw [← heq]; ring
    _ ≤ √H * (2 * N : ℝ) * ((4*A+6*F.natDegree) * (H : ℝ)^(ε-1/2)) := by gcongr
    _ = _ := by ring

end PrefixComparison

end TruthMines.Core.NumberTheory.PowerFree
