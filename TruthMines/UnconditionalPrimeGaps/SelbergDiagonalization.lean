import TruthMines.UnconditionalPrimeGaps.SimplexLatticeAsymptotics

/-!
# Multidimensional Selberg Sieve Diagonalization and Cross-Coprimality Bounds

Exact multidimensional Möbius inversions and `O_k(1 / w₀)` cross-gcd diagonalization for the
Maynard–Tao–Polymath Selberg sieve weights `selbergWeight W Z y` on `coupledSimplex`.

## Main Results

1. **`sum_selbergWeight_div_id`**:
   Exact `S₁` Möbius inversion
   `∑_{r ∣ d} selbergWeight W Z y d / ∏ d_i = (∏ μ(r_i)) y(r) / ∏ φ(r_i)` on `coupledSimplex`.
2. **`abs_selbergWeight_le`**:
   Uniform sup-norm bound `|selbergWeight W Z y d| ≤ M_F * S_{1d}^{n + 1}` via `Nat.sum_totient`.
3. **`etaWeight_approx` & `abs_etaWeight_le`**:
   Exact `S₂^{(m)}` totient-weighted Möbius inversion and `O(1 / w₀)` fiber approximation.
4. **`coupled_offDiag_bilinear_eq`**:
   Unified off-diagonal cross-coprimality Möbius expansion handling both `S₁` and `S₂^{(m)}`.
5. **`selberg_S1_quadratic_approx` & `selberg_S2_quadratic_lower_bound`**:
   Quadratic form diagonalization for `S₁` (with `1 / lcm`) and `S₂^{(m)}` (with `1 / φ(lcm)`).
-/

set_option autoImplicit false

open scoped BigOperators
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Elementary Multiplicative & Squarefree GCD/LCM Helpers -/

private lemma finset_prod_le_prod' {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    exact mul_le_mul hag
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans ha0 hag)

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {m : ℕ}
    (hpw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ m) :
    (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    have hcop_a : Nat.Coprime (f a) (∏ j ∈ t, f j) :=
      Nat.Coprime.prod_right (fun j hj =>
        hpw a (Finset.mem_cons_self a t) j (Finset.mem_cons_of_mem hj)
          (fun h => hat (h ▸ hj)))
    refine hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_cons_self a t)) ?_
    exact ih (fun i hi j hj hij =>
        hpw i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)
      (fun i hi => hdvd i (Finset.mem_cons_of_mem hi))

private lemma totient_prod_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hpw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hcop_a : Nat.Coprime (f a) (∏ j ∈ t, f j) :=
      Nat.Coprime.prod_right (fun j hj =>
        hpw a (Finset.mem_cons_self a t) j (Finset.mem_cons_of_mem hj)
          (fun h => hat (h ▸ hj)))
    rw [Nat.totient_mul hcop_a,
      ih (fun i hi j hj hij =>
        hpw i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)]

private lemma squarefree_prod_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hsq : ∀ i ∈ s, Squarefree (f i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    Squarefree (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    have hcop_a : Nat.Coprime (f a) (∏ j ∈ t, f j) :=
      Nat.Coprime.prod_right (fun j hj =>
        hpw a (Finset.mem_cons_self a t) j (Finset.mem_cons_of_mem hj)
          (fun h => hat (h ▸ hj)))
    rw [Nat.squarefree_mul_iff]
    exact ⟨hcop_a, hsq a (Finset.mem_cons_self a t),
      ih (fun i hi => hsq i (Finset.mem_cons_of_mem hi))
        (fun i hi j hj hij =>
          hpw i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)⟩

private lemma moebius_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) =
      ((ArithmeticFunction.moebius a : ℤ) : ℝ) * ((ArithmeticFunction.moebius b : ℤ) : ℝ) := by
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  exact_mod_cast hm

private lemma succAbove_ne_of_ne {k : ℕ} (m : Fin (k + 1)) {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂) :
    m.succAbove j₁ ≠ m.succAbove j₂ := by
  intro h
  apply hj
  have := congrArg (m.insertNth j₁ id) h
  simpa only [Fin.insertNth_apply_succAbove, id_eq] using this

private lemma moebius_sq_of_squarefree {a : ℕ} (hsq : Squarefree a) :
    ((ArithmeticFunction.moebius a : ℤ) : ℝ) ^ 2 = 1 := by
  have ha_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  rw [← ha_eq]
  suffices ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ) ^ 2 = 1 from
    this a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro S hS
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (Finset.mem_cons_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ T, r) :=
      Nat.Coprime.prod_right (fun r hr =>
        hp.coprime_iff_not_dvd.mpr (fun hd =>
          hpT (((hT r hr).dvd_iff_eq hp.ne_one).mp hd ▸ hr)))
    rw [Finset.prod_cons, moebius_mul_of_coprime hcop, mul_pow,
      ArithmeticFunction.moebius_apply_prime hp, ih hT]
    norm_num

private lemma abs_moebius_le_one (a : ℕ) :
    |((ArithmeticFunction.moebius a : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree a
  · have hsq1 : |((ArithmeticFunction.moebius a : ℤ) : ℝ)| ^ 2 = 1 := by
      rw [sq_abs]; exact moebius_sq_of_squarefree hsq
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius a : ℤ) : ℝ)]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

private lemma sum_divisors_moebius_real (m : ℕ) (_hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if m = 1 then 1 else 0 := by
  have hz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using
    congrArg (Int.cast (R := ℝ)) hz

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have ha_not : ¬ (p * p ∣ a) := by
    intro h; rcases ha p h with ⟨u, rfl⟩
    exact hp.not_dvd_one ⟨↑u⁻¹, by exact_mod_cast u.mul_inv.symm⟩
  have hb_not : ¬ (p * p ∣ b) := by
    intro h; rcases hb p h with ⟨u, rfl⟩
    exact hp.not_dvd_one ⟨↑u⁻¹, by exact_mod_cast u.mul_inv.symm⟩
  let m : ℕ := (a / Nat.gcd a p) * (b / Nat.gcd b p) * p
  have ha_dvd_m : a ∣ m := by
    by_cases hpa : p ∣ a
    · have hg : Nat.gcd a p = p := Nat.gcd_eq_right hpa
      refine ⟨b / Nat.gcd b p, ?_⟩
      dsimp [m]; rw [hg]
      calc (a / p) * (b / Nat.gcd b p) * p = ((a / p) * p) * (b / Nat.gcd b p) := by ring
        _ = a * (b / Nat.gcd b p) := by rw [Nat.div_mul_cancel hpa]
    · have hg : Nat.gcd a p = 1 := (hp.coprime_iff_not_dvd.mpr hpa).symm.gcd_eq_one
      refine ⟨(b / Nat.gcd b p) * p, ?_⟩
      dsimp [m]; rw [hg, Nat.div_one, mul_assoc]
  have hb_dvd_m : b ∣ m := by
    by_cases hpb : p ∣ b
    · have hg : Nat.gcd b p = p := Nat.gcd_eq_right hpb
      refine ⟨a / Nat.gcd a p, ?_⟩
      dsimp [m]; rw [hg]
      calc (a / Nat.gcd a p) * (b / p) * p = ((b / p) * p) * (a / Nat.gcd a p) := by ring
        _ = b * (a / Nat.gcd a p) := by rw [Nat.div_mul_cancel hpb]
    · have hg : Nat.gcd b p = 1 := (hp.coprime_iff_not_dvd.mpr hpb).symm.gcd_eq_one
      refine ⟨(a / Nat.gcd a p) * p, ?_⟩
      dsimp [m]; rw [hg, Nat.div_one]; ring
  have hm_pp : p * p ∣ m := dvd_trans hpp (Nat.lcm_dvd ha_dvd_m hb_dvd_m)
  have hp_ab : p ∣ (a / Nat.gcd a p) * (b / Nat.gcd b p) :=
    (mul_dvd_mul_iff_right hp.ne_zero).mp hm_pp
  rcases hp.dvd_mul.mp hp_ab with h1 | h2
  · by_cases hpa : p ∣ a
    · have hg : Nat.gcd a p = p := Nat.gcd_eq_right hpa
      rw [hg] at h1
      rcases h1 with ⟨k, hk⟩
      apply ha_not ⟨k, ?_⟩
      calc a = (a / p) * p := (Nat.div_mul_cancel hpa).symm
        _ = (p * k) * p := by rw [hk]
        _ = (p * p) * k := by ring
    · have hg : Nat.gcd a p = 1 := (hp.coprime_iff_not_dvd.mpr hpa).symm.gcd_eq_one
      rw [hg, Nat.div_one] at h1
      exact hpa h1
  · by_cases hpb : p ∣ b
    · have hg : Nat.gcd b p = p := Nat.gcd_eq_right hpb
      rw [hg] at h2
      rcases h2 with ⟨k, hk⟩
      apply hb_not ⟨k, ?_⟩
      calc b = (b / p) * p := (Nat.div_mul_cancel hpb).symm
        _ = (p * k) * p := by rw [hk]
        _ = (p * p) * k := by ring
    · have hg : Nat.gcd b p = 1 := (hp.coprime_iff_not_dvd.mpr hpb).symm.gcd_eq_one
      rw [hg, Nat.div_one] at h2
      exact hpb h2

private lemma totient_eq_prod_primeFactors_of_squarefree {m : ℕ} (hsq : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, p.totient := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  refine totient_prod_of_pairwise_coprime (fun p hp q hq hpq => ?_)
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hq_pr := Nat.prime_of_mem_primeFactors hq
  exact hp_pr.coprime_iff_not_dvd.mpr (fun hd =>
    hpq ((hq_pr.dvd_iff_eq hp_pr.ne_one).mp hd).symm)

lemma totient_gcd_mul_totient_lcm_of_squarefree {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) :
    (Nat.gcd a b).totient * (Nat.lcm a b).totient = a.totient * b.totient := by
  classical
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hgcd0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha0
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hsq_g : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  have hsq_l : Squarefree (Nat.lcm a b) := squarefree_lcm ha hb
  have hpf_g : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff, ha0, hb0, hgcd0,
      ne_eq, not_false_eq_true, and_true]
    tauto
  have hpf_l : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, hlcm0, ha0, hb0, ne_eq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hdvd_ab : p ∣ a * b :=
        dvd_trans hdvd (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
      rcases hp.dvd_mul.mp hdvd_ab with hpa | hpb
      · exact Or.inl ⟨hp, hpa⟩
      · exact Or.inr ⟨hp, hpb⟩
    · rintro (⟨hp, hpa⟩ | ⟨hp, hpb⟩)
      · exact ⟨hp, dvd_trans hpa (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, dvd_trans hpb (Nat.dvd_lcm_right a b)⟩
  rw [totient_eq_prod_primeFactors_of_squarefree hsq_g,
    totient_eq_prod_primeFactors_of_squarefree hsq_l,
    totient_eq_prod_primeFactors_of_squarefree ha,
    totient_eq_prod_primeFactors_of_squarefree hb, hpf_g, hpf_l, mul_comm]
  exact Finset.prod_union_inter

/-- The `S₂` totient-diagonalization arithmetic weight `φ₂(r) = ∏_{p ∈ r.primeFactors} (p - 2)`. -/
def phi2 (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, ((p : ℝ) - 2)

lemma sum_divisors_phi2_of_squarefree {g : ℕ} (hsq : Squarefree g) :
    (∑ r ∈ g.divisors, phi2 r) = (g.totient : ℝ) := by
  classical
  have hg0 : g ≠ 0 := hsq.ne_zero
  rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
  have htot_p : ∀ p ∈ g.primeFactors, (p.totient : ℝ) = 1 + ((p : ℝ) - 2) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    ring
  rw [Finset.prod_congr rfl htot_p, Finset.prod_one_add g.primeFactors]
  refine Finset.sum_bij (fun (r : ℕ) _ => r.primeFactors) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr) hg0
  · intro r₁ hr₁ r₂ hr₂ heq
    have hsq1 : Squarefree r₁ := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr₁)
    have hsq2 : Squarefree r₂ := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr₂)
    rw [← Nat.prod_primeFactors_of_squarefree hsq1,
      ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨∏ p ∈ T, p, ?_, ?_⟩
    · refine Nat.mem_divisors.mpr ⟨?_, hg0⟩
      conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hT
    · ext q
      have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
      have hprod_ne0 : (∏ p ∈ T, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p hp => (hT_pr p hp).ne_zero)
      simp only [Nat.mem_primeFactors, hprod_ne0, ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hq_pr, hqdvd⟩
        obtain ⟨p, hpT, hqp⟩ := hq_pr.prime.exists_mem_finset_dvd hqdvd
        have heq : p = q := (hT_pr p hpT).dvd_iff_eq hq_pr.ne_one |>.mp hqp
        exact heq ▸ hpT
      · intro hqT
        exact ⟨hT_pr q hqT, Finset.dvd_prod_of_mem _ hqT⟩
  · intro _ _; rfl

lemma inv_lcm_eq_sum_divisors_gcd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 : ℝ) / (Nat.lcm a b : ℝ) =
      (1 / ((a : ℝ) * (b : ℝ))) *
        ∑ r ∈ (Nat.gcd a b).divisors, (r.totient : ℝ) := by
  have haR : (a : ℝ) ≠ 0 := by positivity
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hlR : (Nat.lcm a b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
  have hmul : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hsum : (∑ r ∈ (Nat.gcd a b).divisors, (r.totient : ℝ)) = (Nat.gcd a b : ℝ) := by
    exact_mod_cast Nat.sum_totient (Nat.gcd a b)
  rw [hsum]
  field_simp [haR, hbR, hlR]
  linarith

lemma inv_totient_lcm_eq_sum_divisors_gcd_phi2 {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) :
    (1 : ℝ) / ((Nat.lcm a b).totient : ℝ) =
      (1 / ((a.totient : ℝ) * (b.totient : ℝ))) *
        ∑ r ∈ (Nat.gcd a b).divisors, phi2 r := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hl0 : 0 < Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)
  have haR : (a.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr ha0).ne'
  have hbR : (b.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hb0).ne'
  have hlR : ((Nat.lcm a b).totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hl0).ne'
  have hsq_g : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  rw [sum_divisors_phi2_of_squarefree hsq_g]
  have hmul : ((Nat.gcd a b).totient : ℝ) * ((Nat.lcm a b).totient : ℝ) =
      (a.totient : ℝ) * (b.totient : ℝ) := by
    exact_mod_cast totient_gcd_mul_totient_lcm_of_squarefree ha hb
  field_simp [haR, hbR, hlR]
  linarith

/-! ## Section 2: Downward Closure, `selbergWeight`, Sup-Norm, and `S₁` Möbius Inversion -/

lemma mem_coupledSimplex_of_dvd {n W : ℕ} {Z : ℝ} (hZ0 : 0 ≤ Z)
    {u d : Fin n → ℕ} (hu : u ∈ coupledSimplex n W Z) (hd : ∀ i : Fin n, d i ∣ u i) :
    d ∈ coupledSimplex n W Z := by
  rw [mem_coupledSimplex hZ0] at hu ⊢
  rcases hu with ⟨hu_coord, hu_prod, hu_pw⟩
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · exact ⟨Nat.pos_of_dvd_of_pos (hd i) (hu_coord i).1,
      (hu_coord i).2.1.squarefree_of_dvd (hd i),
      (hu_coord i).2.2.coprime_dvd_left (hd i)⟩
  · have hle : ∏ i : Fin n, d i ≤ ∏ i : Fin n, u i :=
      Finset.prod_le_prod (fun i _ => Nat.le_of_dvd (hu_coord i).1 (hd i))
    exact le_trans (by exact_mod_cast hle) hu_prod
  · exact ((hu_pw hij).coprime_dvd_left (hd i)).coprime_dvd_right (hd j)

/-- Multidimensional Selberg sieve weights `λ_d` diagonalizing `S₁` on `coupledSimplex n W Z`. -/
noncomputable def selbergWeight {n : ℕ} (W : ℕ) (Z : ℝ) (y : (Fin n → ℕ) → ℝ)
    (d : Fin n → ℕ) : ℝ :=
  open Classical in
  if d ∈ coupledSimplex n W Z then
    (∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)) *
      ∑ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i),
        (y u / ∏ i : Fin n, ((u i).totient : ℝ))
  else 0

lemma selbergWeight_eq_zero_of_not_mem {n W : ℕ} {Z : ℝ} {y : (Fin n → ℕ) → ℝ}
    {d : Fin n → ℕ} (hd : d ∉ coupledSimplex n W Z) :
    selbergWeight W Z y d = 0 := by
  classical
  unfold selbergWeight
  simp [hd]

/-- Uniform sup-norm bound `|selbergWeight W Z y d| ≤ M_F * S_{1d}^{n + 1}` via `Nat.sum_totient`. -/
theorem abs_selbergWeight_le {n W : ℕ} {Z : ℝ} (hZ : 1 ≤ Z)
    {y : (Fin n → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex n W Z, |y u| ≤ M_F) (d : Fin n → ℕ) :
    |selbergWeight W Z y d| ≤
      M_F * (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (n + 1) := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  let S_1d : ℝ := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  unfold selbergWeight
  split_ifs with hd_mem
  · rw [mem_coupledSimplex hZ0] at hd_mem
    rcases hd_mem with ⟨hd_coord, hd_prod, hd_pw⟩
    rw [abs_mul]
    have hmu_prod : |∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)| ≤
        ∏ i : Fin n, (d i : ℝ) := by
      rw [Finset.abs_prod]
      refine finset_prod_le_prod' (fun _ _ => abs_nonneg _) (fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (a := (d i : ℝ)) (Nat.cast_nonneg (d i))]
      exact mul_le_of_le_one_left (Nat.cast_nonneg (d i)) (abs_moebius_le_one (d i))
    -- Bound `(∏ d_i) / (∏ φ(d_i)) ≤ S_1d` using `sum_divisors_totient_inv_eq_div_totient`.
    let m_d : ℕ := ∏ i : Fin n, d i
    have hmd1 : 1 ≤ m_d := Finset.one_le_prod (fun i _ => (hd_coord i).1)
    have hmd_sq : Squarefree m_d :=
      squarefree_prod_of_pairwise_coprime (fun i _ => (hd_coord i).2.1)
        (fun i _ j _ hij => hd_pw hij)
    have hmd_cop : Nat.Coprime m_d W :=
      Nat.Coprime.prod_left (fun i _ => (hd_coord i).2.2)
    have hmd_tot : (m_d.totient : ℝ) = ∏ i : Fin n, ((d i).totient : ℝ) := by
      rw [totient_prod_of_pairwise_coprime (fun i _ j _ hij => hd_pw hij), Nat.cast_prod]
    have hratio_le_S : ((∏ i : Fin n, (d i : ℝ)) / ∏ i : Fin n, ((d i).totient : ℝ)) ≤ S_1d := by
      have hcast_m : (m_d : ℝ) = ∏ i : Fin n, (d i : ℝ) := Nat.cast_prod _ _
      rw [← hcast_m, ← hmd_tot, ← sum_divisors_totient_inv_eq_div_totient hmd1 hmd_sq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro a ha
      have had : a ∣ m_d := Nat.dvd_of_mem_divisors ha
      rw [mem_sqFreeCoprimeIcc]
      refine ⟨Nat.pos_of_dvd_of_pos had hmd1, ?_, hmd_sq.squarefree_of_dvd had,
        hmd_cop.coprime_dvd_left had⟩
      exact (Nat.le_floor_iff hZ0).mpr
        (le_trans (by exact_mod_cast Nat.le_of_dvd hmd1 had) hd_prod)
    -- Map `u ↦ fun i => u i / d i` into `Fintype.piFinset (sqFreeCoprimeIcc W ⌊Z⌋₊)`.
    have hsum_u :
        (∏ i : Fin n, (d i : ℝ)) *
          |∑ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i),
            (y u / ∏ i : Fin n, ((u i).totient : ℝ))| ≤
        M_F * S_1d * S_1d ^ n := by
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))).trans ?_
      rw [Finset.mul_sum]
      have hterm_u :
          ∀ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i),
            (∏ i : Fin n, (d i : ℝ)) * |y u / ∏ i : Fin n, ((u i).totient : ℝ)| ≤
            (M_F * ((∏ i : Fin n, (d i : ℝ)) / ∏ i : Fin n, ((d i).totient : ℝ))) *
              ∏ i : Fin n, ((1 : ℝ) / (((u i / d i).totient : ℝ))) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, hdvd⟩
        rcases (mem_coupledSimplex hZ0).mp hu_mem with ⟨hu_coord, _, _⟩
        have hden_pos : (0 : ℝ) < ∏ i : Fin n, ((u i).totient : ℝ) :=
          Finset.prod_pos (fun i _ => by exact_mod_cast Nat.totient_pos.mpr (hu_coord i).1)
        rw [abs_div, abs_of_pos hden_pos]
        have htot_split : (∏ i : Fin n, ((u i).totient : ℝ)) =
            (∏ i : Fin n, ((d i).totient : ℝ)) *
              ∏ i : Fin n, (((u i / d i).totient : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          have hmul : d i * (u i / d i) = u i := Nat.mul_div_cancel' (hdvd i)
          have hcop : Nat.Coprime (d i) (u i / d i) :=
            (Nat.squarefree_mul_iff.mp (hmul.symm ▸ (hu_coord i).2.1)).1
          have ht : (u i).totient = (d i).totient * (u i / d i).totient := by
            conv_lhs => rw [← hmul]
            exact Nat.totient_mul hcop
          rw [ht, Nat.cast_mul]
        rw [htot_split, Finset.prod_div_distrib, Finset.prod_const_one]
        have hy_le : |y u| ≤ M_F := hy u hu_mem
        calc (∏ i : Fin n, (d i : ℝ)) *
                (|y u| / ((∏ i : Fin n, ((d i).totient : ℝ)) *
                  ∏ i : Fin n, (((u i / d i).totient : ℝ))))
            ≤ (∏ i : Fin n, (d i : ℝ)) *
                (M_F / ((∏ i : Fin n, ((d i).totient : ℝ)) *
                  ∏ i : Fin n, (((u i / d i).totient : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hy_le (by linarith [hden_pos, htot_split]))
                (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
          _ = (M_F * ((∏ i : Fin n, (d i : ℝ)) / ∏ i : Fin n, ((d i).totient : ℝ))) *
                (1 / ∏ i : Fin n, (((u i / d i).totient : ℝ))) := by ring
      refine (Finset.sum_le_sum hterm_u).trans ?_
      rw [← Finset.mul_sum]
      have hinj_b : Set.InjOn (fun (u : Fin n → ℕ) (i : Fin n) => u i / d i)
          ↑((coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
        have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
        ext i
        have hi := congrFun heq i
        dsimp only at hi
        rw [← Nat.mul_div_cancel' (hd1 i), ← Nat.mul_div_cancel' (hd2 i), hi]
      have hb_sum :
          (∑ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i),
            ∏ i : Fin n, ((1 : ℝ) / (((u i / d i).totient : ℝ)))) ≤ S_1d ^ n := by
        rw [← Finset.sum_image
          (f := fun b : Fin n → ℕ => ∏ i : Fin n, ((1 : ℝ) / (((b i).totient : ℝ)))) hinj_b]
        calc (∑ b ∈ ((coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i)).image
                (fun u i => u i / d i),
              ∏ i : Fin n, ((1 : ℝ) / (((b i).totient : ℝ))))
            ≤ ∑ b ∈ Fintype.piFinset (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊),
                ∏ i : Fin n, ((1 : ℝ) / (((b i).totient : ℝ))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
              intro b hb
              rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
              rcases Finset.mem_filter.mp hu with ⟨hu_mem, hdvd⟩
              have hu_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp hu_mem).1).1
              rw [Fintype.mem_piFinset] at hu_pi ⊢
              intro i
              rcases mem_sqFreeCoprimeIcc.mp (hu_pi i) with ⟨hui1, huiZ, hsq_u, hcop_u⟩
              have hmul : d i * (u i / d i) = u i := Nat.mul_div_cancel' (hdvd i)
              have hdiv_dvd : (u i / d i) ∣ u i := ⟨d i, by rw [mul_comm, hmul]⟩
              rw [mem_sqFreeCoprimeIcc]
              exact ⟨Nat.pos_of_dvd_of_pos hdiv_dvd hui1,
                le_trans (Nat.div_le_self _ _) huiZ,
                hsq_u.squarefree_of_dvd hdiv_dvd,
                hcop_u.coprime_dvd_left hdiv_dvd⟩
          _ = S_1d ^ n := by
              rw [← Finset.prod_univ_sum (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)
                (fun _ t => (1 : ℝ) / (t.totient : ℝ))]
              simp [S_1d, Finset.prod_const, Finset.card_univ]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hratio_le_S hMF)
        hb_sum
        (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))
        (mul_nonneg hMF hS_nn)
    calc |∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)| *
            |∑ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i),
              (y u / ∏ i : Fin n, ((u i).totient : ℝ))|
        ≤ (∏ i : Fin n, (d i : ℝ)) *
            |∑ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, d i ∣ u i),
              (y u / ∏ i : Fin n, ((u i).totient : ℝ))| :=
          mul_le_mul_of_nonneg_right hmu_prod (abs_nonneg _)
      _ ≤ M_F * S_1d * S_1d ^ n := hsum_u
      _ = M_F * S_1d ^ (n + 1) := by rw [pow_succ']; ring
  · simp only [abs_zero]
    exact mul_nonneg hMF (pow_nonneg hS_nn (n + 1))

private lemma sum_divisors_dvd_moebius_of_squarefree {u r : ℕ}
    (hu1 : 1 ≤ u) (hsq : Squarefree u) (hru : r ∣ u) :
    (∑ d ∈ u.divisors.filter (r ∣ ·), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if u = r then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0 := by
  have hu0 : u ≠ 0 := by omega
  have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hru hu1
  have hr0 : r ≠ 0 := by omega
  let q : ℕ := u / r
  have hrq : r * q = u := Nat.mul_div_cancel' hru
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hrq; omega)
  have himg : u.divisors.filter (r ∣ ·) = q.divisors.image (r * ·) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdu, _⟩, c, rfl⟩
      refine ⟨c, ⟨(mul_dvd_mul_iff_left hr0).mp (by rwa [hrq]), fun hq0 => hu0 (by rw [hq0, mul_zero] at hrq; exact hrq.symm)⟩, rfl⟩
    · rintro ⟨c, ⟨hcq, _⟩, rfl⟩
      exact ⟨⟨hrq ▸ mul_dvd_mul_left r hcq, hu0⟩, ⟨c, rfl⟩⟩
  rw [himg, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hr0 hxy)]
  have hterm : ∀ c ∈ q.divisors,
      ((ArithmeticFunction.moebius (r * c) : ℤ) : ℝ) =
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ((ArithmeticFunction.moebius c : ℤ) : ℝ) := by
    intro c hc
    have hcq : c ∣ q := Nat.dvd_of_mem_divisors hc
    have hrc_u : r * c ∣ u := hrq ▸ mul_dvd_mul_left r hcq
    have hcop : Nat.Coprime r c :=
      (Nat.squarefree_mul_iff.mp (hsq.squarefree_of_dvd hrc_u)).1
    exact moebius_mul_of_coprime hcop
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_divisors_moebius_real q hq1]
  by_cases hq_eq1 : q = 1
  · have hur : u = r := by rw [← hrq, hq_eq1, mul_one]
    simp [hq_eq1, hur]
  · have hur_ne : u ≠ r := fun heq => hq_eq1 (by
      have : r * q = r * 1 := by rw [hrq, heq, mul_one]
      exact mul_left_cancel₀ hr0 this)
    simp [hq_eq1, hur_ne]

/-- **Exact `S₁` Multidimensional Möbius Inversion**:
`∑_{d ∈ coupledSimplex n W Z, r ∣ d} selbergWeight W Z y d / ∏ d_i` equals
`(∏ μ(r_i)) y(r) / ∏ φ(r_i)` when `r ∈ coupledSimplex n W Z`, and `0` otherwise. -/
theorem sum_selbergWeight_div_id {n W : ℕ} {Z : ℝ} (hZ : 1 ≤ Z)
    (y : (Fin n → ℕ) → ℝ) (r : Fin n → ℕ) :
    (∑ d ∈ (coupledSimplex n W Z).filter (fun d => ∀ i : Fin n, r i ∣ d i),
      selbergWeight W Z y d / ∏ i : Fin n, (d i : ℝ)) =
      open Classical in
      if r ∈ coupledSimplex n W Z then
        ((∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) * y r) /
          ∏ i : Fin n, ((r i).totient : ℝ)
      else 0 := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  by_cases hr_mem : r ∈ coupledSimplex n W Z
  · simp only [hr_mem, ↓reduceIte]
    have hterm_d :
        ∀ d ∈ (coupledSimplex n W Z).filter (fun d => ∀ i : Fin n, r i ∣ d i),
          selbergWeight W Z y d / (∏ i : Fin n, (d i : ℝ)) =
            ∑ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, r i ∣ u i),
              if ∀ i : Fin n, d i ∣ u i then
                (∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) *
                  (y u / ∏ i : Fin n, ((u i).totient : ℝ))
              else 0 := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_mem, hrd⟩
      rcases (mem_coupledSimplex hZ0).mp hd_mem with ⟨hd_coord, _, _⟩
      unfold selbergWeight
      simp only [hd_mem, ↓reduceIte]
      have hd_prod_ne : (∏ i : Fin n, (d i : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (Nat.pos_of_ne_zero (by have := (hd_coord i).1; omega)).ne')
      have hcancel :
          (∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)) /
            (∏ i : Fin n, (d i : ℝ)) =
          ∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) := by
        rw [Finset.prod_mul_distrib, mul_div_cancel_right₀ _ hd_prod_ne]
      rw [mul_div_right_comm, hcancel, Finset.mul_sum, ← Finset.sum_filter]
      have hset : ((coupledSimplex n W Z).filter (fun u => ∀ i, r i ∣ u i)).filter
          (fun u => ∀ i, d i ∣ u i) =
          (coupledSimplex n W Z).filter (fun u => ∀ i, d i ∣ u i) := by
        ext u
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hu, _⟩, hdu⟩ => ⟨hu, hdu⟩,
          fun ⟨hu, hdu⟩ => ⟨⟨hu, fun i => dvd_trans (hrd i) (hdu i)⟩, hdu⟩⟩
      rw [hset]
    rw [Finset.sum_congr rfl hterm_d, Finset.sum_comm]
    have hinner_u :
        ∀ u ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, r i ∣ u i),
          (∑ d ∈ (coupledSimplex n W Z).filter (fun d => ∀ i : Fin n, r i ∣ d i),
            if ∀ i : Fin n, d i ∣ u i then
              (∏ i : Fin n, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) *
                (y u / ∏ i : Fin n, ((u i).totient : ℝ))
            else 0) =
          if u = r then
            ((∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) * y r) /
              ∏ i : Fin n, ((r i).totient : ℝ)
          else 0 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_mem, hru⟩
      rcases (mem_coupledSimplex hZ0).mp hu_mem with ⟨hu_coord, _, _⟩
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have hbox : ((coupledSimplex n W Z).filter (fun d => ∀ i, r i ∣ d i)).filter
          (fun d => ∀ i, d i ∣ u i) =
          Fintype.piFinset (fun i : Fin n => (u i).divisors.filter (r i ∣ ·)) := by
        ext d
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, hrd⟩, hdu⟩
          exact fun i => ⟨⟨hdu i, by have := (hu_coord i).1; omega⟩, hrd i⟩
        · intro hall
          exact ⟨⟨mem_coupledSimplex_of_dvd hZ0 hu_mem (fun i => (hall i).1.1),
            fun i => (hall i).2⟩, fun i => (hall i).1.1⟩
      rw [hbox, ← Finset.prod_univ_sum
        (fun i : Fin n => (u i).divisors.filter (r i ∣ ·))
        (fun _ a => ((ArithmeticFunction.moebius a : ℤ) : ℝ))]
      have hcoord : ∀ i : Fin n,
          (∑ a ∈ (u i).divisors.filter (r i ∣ ·), ((ArithmeticFunction.moebius a : ℤ) : ℝ)) =
            if u i = r i then ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) else 0 :=
        fun i => sum_divisors_dvd_moebius_of_squarefree (hu_coord i).1 (hu_coord i).2.1 (hru i)
      rw [Finset.prod_congr rfl (fun i _ => hcoord i)]
      by_cases hur : u = r
      · subst hur
        simp [mul_div_assoc]
      · have hex : ∃ i : Fin n, u i ≠ r i := by
          by_contra hall; push Not at hall; exact hur (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        have hzero : (∏ i : Fin n,
            (if u i = r i then ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        simp [hur, hzero]
    rw [Finset.sum_congr rfl hinner_u, Finset.sum_ite_eq']
    have hr_in : r ∈ (coupledSimplex n W Z).filter (fun u => ∀ i : Fin n, r i ∣ u i) :=
      Finset.mem_filter.mpr ⟨hr_mem, fun _ => dvd_rfl⟩
    simp [hr_in]
  · simp only [hr_mem, ↓reduceIte]
    have hemp : (coupledSimplex n W Z).filter (fun d => ∀ i : Fin n, r i ∣ d i) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hd_mem, hrd⟩
      exact hr_mem (mem_coupledSimplex_of_dvd hZ0 hd_mem hrd)
    rw [hemp, Finset.sum_empty]

/-! ## Section 3: `S₂^{(m)}` Totient-Weighted Möbius Inversion and `etaWeight` Bounds -/

private lemma sum_divisors_moebius_mul_div_totient_of_squarefree {q : ℕ} (hsq : Squarefree q) :
    (∑ c ∈ q.divisors,
      (((ArithmeticFunction.moebius c : ℤ) : ℝ) * (c : ℝ)) / (c.totient : ℝ)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) := by
  classical
  have hq_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hq_eq]
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∑ c ∈ (∏ p ∈ S, p).divisors,
        (((ArithmeticFunction.moebius c : ℤ) : ℝ) * (c : ℝ)) / (c.totient : ℝ)) =
      ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ) / ((∏ p ∈ S, p).totient : ℝ) from
    this q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro S hS
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (Finset.mem_cons_of_mem hr)
    let m : ℕ := ∏ r ∈ T, r
    have hcop_pm : Nat.Coprime p m :=
      Nat.Coprime.prod_right (fun r hr =>
        hp.coprime_iff_not_dvd.mpr (fun hd =>
          hpT (((hT r hr).dvd_iff_eq hp.ne_one).mp hd ▸ hr)))
    have hm_ne0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).ne_zero)
    rw [Finset.prod_cons]
    change (∑ c ∈ (p * m).divisors, _) =
      ((ArithmeticFunction.moebius (p * m) : ℤ) : ℝ) / ((p * m).totient : ℝ)
    -- Split `(p * m).divisors` via `p.divisors ×ˢ m.divisors`.
    have hdiv_mul : (p * m).divisors =
        (p.divisors ×ˢ m.divisors).image (fun ab : ℕ × ℕ => ab.1 * ab.2) := by
      ext c
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hc_dvd, _⟩
        let a := Nat.gcd c p
        let b := Nat.gcd c m
        have hab_c : a * b = c := by
          have h1 := hcop_pm.gcd_mul c
          dsimp [a, b]; rw [Nat.gcd_eq_left hc_dvd] at h1; exact h1.symm
        exact ⟨(a, b), ⟨⟨Nat.gcd_dvd_right c p, hp.ne_zero⟩,
          ⟨Nat.gcd_dvd_right c m, hm_ne0⟩⟩, hab_c⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨hap, _⟩, ⟨hbm, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hap hbm, mul_ne_zero hp.ne_zero hm_ne0⟩
    have hinj : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) ↑(p.divisors ×ˢ m.divisors) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨ha₂, hb₂⟩
      have hca₁b₂ : Nat.Coprime a₁ b₂ :=
        (hcop_pm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha₁)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hb₂)
      have hca₂b₁ : Nat.Coprime a₂ b₁ :=
        (hcop_pm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha₂)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hb₁)
      have ha12 : a₁ = a₂ := Nat.dvd_antisymm
        (hca₁b₂.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩)
        (hca₂b₁.dvd_of_dvd_mul_right ⟨b₂, heq⟩)
      subst ha12
      have ha_pos : 0 < a₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hp.ne_zero
        (Nat.dvd_of_mem_divisors ha₁))
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos heq)
    rw [hdiv_mul, Finset.sum_image hinj, Finset.sum_product]
    have hfactor : ∀ a ∈ p.divisors,
        (∑ b ∈ m.divisors,
          (((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) * (((a * b : ℕ) : ℝ))) /
            ((a * b).totient : ℝ)) =
        ((((ArithmeticFunction.moebius a : ℤ) : ℝ) * (a : ℝ)) / (a.totient : ℝ)) *
          ∑ b ∈ m.divisors,
            (((ArithmeticFunction.moebius b : ℤ) : ℝ) * (b : ℝ)) / (b.totient : ℝ) := by
      intro a ha
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hcop_ab : Nat.Coprime a b :=
        (hcop_pm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hb)
      rw [moebius_mul_of_coprime hcop_ab, Nat.totient_mul hcop_ab, Nat.cast_mul, Nat.cast_mul]
      ring
    have ih_m : (∑ b ∈ m.divisors,
        (((ArithmeticFunction.moebius b : ℤ) : ℝ) * (b : ℝ)) / (b.totient : ℝ)) =
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (m.totient : ℝ) := ih hT
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, hp.divisors,
      Finset.sum_pair hp.one_lt.ne, ih_m, moebius_mul_of_coprime hcop_pm,
      Nat.totient_mul hcop_pm, Nat.cast_mul]
    simp only [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      Nat.totient_one, Nat.totient_prime hp, Nat.cast_one, Int.cast_one, Int.cast_neg,
      Nat.cast_sub hp.one_le]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have hmtot_ne : (m.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm_ne0)).ne'
    field_simp [hp1_ne, hmtot_ne]
    ring

lemma sum_divisors_dvd_moebius_mul_div_totient {u r : ℕ}
    (hu1 : 1 ≤ u) (hsq : Squarefree u) (hru : r ∣ u) :
    (∑ d ∈ u.divisors.filter (r ∣ ·),
      (((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d : ℝ)) / (d.totient : ℝ)) =
      (((ArithmeticFunction.moebius u : ℤ) : ℝ) * (r : ℝ)) / (u.totient : ℝ) := by
  have hu0 : u ≠ 0 := by omega
  have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hru hu1
  have hr0 : r ≠ 0 := by omega
  let q : ℕ := u / r
  have hrq : r * q = u := Nat.mul_div_cancel' hru
  have hsq_q : Squarefree q := hsq.squarefree_of_dvd ⟨r, by rw [mul_comm, hrq]⟩
  have hcop_rq : Nat.Coprime r q := (Nat.squarefree_mul_iff.mp (hrq.symm ▸ hsq)).1
  have himg : u.divisors.filter (r ∣ ·) = q.divisors.image (r * ·) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdu, _⟩, c, rfl⟩
      refine ⟨c, ⟨(mul_dvd_mul_iff_left hr0).mp (by rwa [hrq]), fun hq0 => hu0 (by rw [hq0, mul_zero] at hrq; exact hrq.symm)⟩, rfl⟩
    · rintro ⟨c, ⟨hcq, _⟩, rfl⟩
      exact ⟨⟨hrq ▸ mul_dvd_mul_left r hcq, hu0⟩, ⟨c, rfl⟩⟩
  rw [himg, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hr0 hxy)]
  have hterm : ∀ c ∈ q.divisors,
      (((ArithmeticFunction.moebius (r * c) : ℤ) : ℝ) * (((r * c : ℕ) : ℝ))) /
        ((r * c).totient : ℝ) =
      ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (r : ℝ)) / (r.totient : ℝ)) *
        ((((ArithmeticFunction.moebius c : ℤ) : ℝ) * (c : ℝ)) / (c.totient : ℝ)) := by
    intro c hc
    have hcop_rc : Nat.Coprime r c :=
      hcop_rq.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)
    rw [moebius_mul_of_coprime hcop_rc, Nat.totient_mul hcop_rc, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_divisors_moebius_mul_div_totient_of_squarefree hsq_q]
  conv_rhs => rw [← hrq, moebius_mul_of_coprime hcop_rq, Nat.totient_mul hcop_rq, Nat.cast_mul]
  ring

/-- The `(k + 1) → k` totient-weighted divisor sum `η_m(v)` appearing in `S₂^{(m)}`. -/
noncomputable def etaWeight {k : ℕ} (W : ℕ) (Z : ℝ) (y : (Fin (k + 1) → ℕ) → ℝ)
    (m : Fin (k + 1)) (v : Fin k → ℕ) : ℝ :=
  ∑ d' ∈ (coupledSimplex k W Z).filter (fun d' => ∀ j : Fin k, v j ∣ d' j),
    (selbergWeight W Z y (m.insertNth 1 d') / ∏ j : Fin k, ((d' j).totient : ℝ))

/-- Coupled 1D marginal fiber sum over `uₘ ∈ sqFreeCoprimeIcc W ⌊Z / ∏ v_j⌋₊` coprime to all `v_j`. -/
noncomputable def coupledFiberSum {k : ℕ} (W : ℕ) (Z : ℝ) (y : (Fin (k + 1) → ℕ) → ℝ)
    (m : Fin (k + 1)) (v : Fin k → ℕ) : ℝ :=
  ∑ uₘ ∈ (sqFreeCoprimeIcc W ⌊Z / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
      (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j)),
    (y (m.insertNth uₘ v) / (uₘ.totient : ℝ))

lemma insertNth_one_mem_coupledSimplex_iff {k W : ℕ} {Z : ℝ} (hZ0 : 0 ≤ Z)
    (m : Fin (k + 1)) (d' : Fin k → ℕ) :
    (m.insertNth 1 d' : Fin (k + 1) → ℕ) ∈ coupledSimplex (k + 1) W Z ↔
      d' ∈ coupledSimplex k W Z := by
  rw [mem_coupledSimplex hZ0, mem_coupledSimplex hZ0]
  have hprod : (∏ l : Fin (k + 1), (m.insertNth 1 d' : Fin (k + 1) → ℕ) l) = ∏ j : Fin k, d' j := by
    rw [Fin.prod_univ_succAbove _ m]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hprod]
  refine ⟨fun ⟨hc, hp, hpw⟩ => ⟨fun j => ?_, hp, fun j₁ j₂ hj => ?_⟩,
    fun ⟨hc, hp, hpw⟩ => ⟨fun l => ?_, hp, fun l₁ l₂ => ?_⟩⟩
  · simpa [Fin.insertNth_apply_succAbove] using hc (m.succAbove j)
  · have := hpw (succAbove_ne_of_ne m hj)
    simpa [Fin.insertNth_apply_succAbove] using this
  · refine m.succAboveCases ?_ ?_ l
    · simp [Fin.insertNth_apply_same]
    · intro j; simpa [Fin.insertNth_apply_succAbove] using hc j
  · refine m.succAboveCases ?_ (fun j₁ => ?_) l₁
    · intro _; simp [Fin.insertNth_apply_same]
    · refine m.succAboveCases ?_ (fun j₂ => ?_) l₂
      · intro _; simp [Fin.insertNth_apply_same]
      · intro hl'
        have hj12 : j₁ ≠ j₂ := fun heq => hl' (heq ▸ rfl)
        simpa [Fin.insertNth_apply_succAbove] using hpw hj12

lemma abs_coupledFiberSum_le {k W : ℕ} {Z : ℝ} (hZ : 1 ≤ Z)
    {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) W Z, |y u| ≤ M_F)
    (m : Fin (k + 1)) {v : Fin k → ℕ} (hv : v ∈ coupledSimplex k W Z) :
    |coupledFiberSum W Z y m v| ≤
      M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ) := by
  have hZ0 : 0 ≤ Z := by linarith
  rcases (mem_coupledSimplex hZ0).mp hv with ⟨hv_coord, hv_prod, hv_pw⟩
  have hP_ge1 : (1 : ℝ) ≤ ((∏ j : Fin k, v j : ℕ) : ℝ) := by
    exact_mod_cast Finset.one_le_prod (fun j _ => (hv_coord j).1)
  have hP_pos : (0 : ℝ) < ((∏ j : Fin k, v j : ℕ) : ℝ) := by linarith
  unfold coupledFiberSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm :
      ∀ uₘ ∈ (sqFreeCoprimeIcc W ⌊Z / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
          (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j)),
        |y (m.insertNth uₘ v) / (uₘ.totient : ℝ)| ≤ M_F * ((1 : ℝ) / (uₘ.totient : ℝ)) := by
    intro uₘ huₘ
    rcases Finset.mem_filter.mp huₘ with ⟨huₘ_sq_icc, huₘ_cop⟩
    rcases mem_sqFreeCoprimeIcc.mp huₘ_sq_icc with ⟨hu1, hu_le, hu_sq, hu_copW⟩
    have hu_mem : (m.insertNth uₘ v : Fin (k + 1) → ℕ) ∈ coupledSimplex (k + 1) W Z := by
      rw [mem_coupledSimplex hZ0]
      refine ⟨fun l => ?_, ?_, fun l₁ l₂ => ?_⟩
      · refine m.succAboveCases ?_ ?_ l
        · simpa [Fin.insertNth_apply_same] using ⟨hu1, hu_sq, hu_copW⟩
        · intro j; simpa [Fin.insertNth_apply_succAbove] using hv_coord j
      · rw [Fin.prod_univ_succAbove _ m, Nat.cast_mul]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hreal : (uₘ : ℝ) ≤ Z / ((∏ j : Fin k, v j : ℕ) : ℝ) :=
          (Nat.le_floor_iff (div_nonneg hZ0 hP_pos.le)).mp hu_le
        exact (le_div_iff₀ hP_pos).mp hreal
      · refine m.succAboveCases ?_ (fun j₁ => ?_) l₁
        · refine m.succAboveCases ?_ (fun j₂ => ?_) l₂
          · intro hl'; exact absurd rfl hl'
          · intro _
            simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using huₘ_cop j₂
        · refine m.succAboveCases ?_ (fun j₂ => ?_) l₂
          · intro _
            simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
              (huₘ_cop j₁).symm
          · intro hl'
            have hj12 : j₁ ≠ j₂ := fun heq => hl' (heq ▸ rfl)
            simpa [Fin.insertNth_apply_succAbove] using hv_pw hj12
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) uₘ.totient), mul_one_div]
    exact div_le_div_of_nonneg_right (hy _ hu_mem) (Nat.cast_nonneg _)
  calc (∑ uₘ ∈ (sqFreeCoprimeIcc W ⌊Z / ((∏ j : Fin k, v j : ℕ) : ℝ)⌋₊).filter
            (fun uₘ => ∀ j : Fin k, Nat.Coprime uₘ (v j)),
          |y (m.insertNth uₘ v) / (uₘ.totient : ℝ)|)
      ≤ ∑ uₘ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (M_F * ((1 : ℝ) / (uₘ.totient : ℝ))) := by
        refine (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => mul_nonneg hMF (by positivity)))
        exact (Finset.filter_subset _ _).trans
          (sqFreeCoprimeIcc_mono (Nat.floor_mono (div_le_self hZ0 hP_ge1)))
    _ = M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ) :=
        (Finset.mul_sum _ _ _).symm

/-- **Exact Formula and `O(1 / w₀)` Approximation for `etaWeight`**:
For `v ∈ coupledSimplex k W Z`, `etaWeight W Z y m v` differs from
`(∏_j μ(v_j) v_j / φ(v_j)^2) * coupledFiberSum W Z y m v` by at most
`(∏_j v_j / φ(v_j)^2) * (4 k / w₀) * M_F * S_{1d}`. -/
theorem etaWeight_approx {k W w₀ : ℕ} (hw₀2 : 2 ≤ w₀) (hw₀_k : 4 * k ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {Z : ℝ} (hZ : 1 ≤ Z) {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) W Z, |y u| ≤ M_F)
    (m : Fin (k + 1)) (v : Fin k → ℕ) :
    (v ∉ coupledSimplex k W Z → etaWeight W Z y m v = 0) ∧
    (v ∈ coupledSimplex k W Z →
      |etaWeight W Z y m v -
          (∏ j : Fin k, (((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
            (((v j).totient : ℝ) ^ 2)) *
            coupledFiberSum W Z y m v| ≤
        (∏ j : Fin k, (v j : ℝ) / (((v j).totient : ℝ) ^ 2)) *
          ((4 * (k : ℝ)) / (w₀ : ℝ)) *
          (M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ))) := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  let S_1d : ℝ := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)
  constructor
  · intro hv_not
    unfold etaWeight
    have hemp : (coupledSimplex k W Z).filter (fun d' => ∀ j, v j ∣ d' j) = ∅ := by
      ext d'
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hd', hvd'⟩
      exact hv_not (mem_coupledSimplex_of_dvd hZ0 hd' hvd')
    rw [hemp, Finset.sum_empty]
  · intro hv_mem
    rcases (mem_coupledSimplex hZ0).mp hv_mem with ⟨hv_coord, _, _⟩
    -- Step 1: Swap `d'` and `u ∈ coupledSimplex (k + 1) W Z` (`∀ j, v j ∣ m.removeNth u j`).
    have heta_u :
        etaWeight W Z y m v =
          ∑ u ∈ (coupledSimplex (k + 1) W Z).filter
              (fun u => ∀ j : Fin k, v j ∣ m.removeNth u j),
            (y u / ((u m).totient : ℝ)) *
              ∏ j : Fin k,
                ((((ArithmeticFunction.moebius (m.removeNth u j) : ℤ) : ℝ) * (v j : ℝ)) /
                  (((m.removeNth u j).totient : ℝ) ^ 2)) := by
      unfold etaWeight
      have hterm_d' :
          ∀ d' ∈ (coupledSimplex k W Z).filter (fun d' => ∀ j, v j ∣ d' j),
            selbergWeight W Z y (m.insertNth 1 d') / (∏ j : Fin k, ((d' j).totient : ℝ)) =
            ∑ u ∈ (coupledSimplex (k + 1) W Z).filter (fun u => ∀ j, v j ∣ m.removeNth u j),
              if ∀ j : Fin k, d' j ∣ m.removeNth u j then
                (∏ j : Fin k,
                  ((((ArithmeticFunction.moebius (d' j) : ℤ) : ℝ) * (d' j : ℝ)) /
                    ((d' j).totient : ℝ))) *
                  (y u / ∏ l : Fin (k + 1), ((u l).totient : ℝ))
              else 0 := by
        intro d' hd'
        rcases Finset.mem_filter.mp hd' with ⟨hd'_mem, hvd'⟩
        have hins_mem : (m.insertNth 1 d' : Fin (k + 1) → ℕ) ∈ coupledSimplex (k + 1) W Z :=
          (insertNth_one_mem_coupledSimplex_iff hZ0 m d').mpr hd'_mem
        unfold selbergWeight
        simp only [hins_mem, ↓reduceIte]
        have hprod_mu :
            (∏ l : Fin (k + 1),
              ((ArithmeticFunction.moebius ((m.insertNth 1 d' : Fin (k + 1) → ℕ) l) : ℤ) : ℝ) *
                (((m.insertNth 1 d' : Fin (k + 1) → ℕ) l : ℕ) : ℝ)) /
              (∏ j : Fin k, ((d' j).totient : ℝ)) =
            ∏ j : Fin k,
              ((((ArithmeticFunction.moebius (d' j) : ℤ) : ℝ) * (d' j : ℝ)) /
                ((d' j).totient : ℝ)) := by
          rw [Fin.prod_univ_succAbove _ m]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
            ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one, one_mul,
            Finset.prod_div_distrib]
        rw [mul_div_right_comm, hprod_mu, Finset.mul_sum, ← Finset.sum_filter]
        have hset :
            ((coupledSimplex (k + 1) W Z).filter (fun u => ∀ j, v j ∣ m.removeNth u j)).filter
              (fun u => ∀ j, d' j ∣ m.removeNth u j) =
            (coupledSimplex (k + 1) W Z).filter
              (fun u => ∀ l : Fin (k + 1), (m.insertNth 1 d' : Fin (k + 1) → ℕ) l ∣ u l) := by
          ext u
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hu, _⟩, hd'u⟩
            refine ⟨hu, fun l => ?_⟩
            refine m.succAboveCases ?_ ?_ l
            · simp [Fin.insertNth_apply_same]
            · intro j; simpa [Fin.insertNth_apply_succAbove, Fin.removeNth] using hd'u j
          · rintro ⟨hu, hall⟩
            have hd'u : ∀ j : Fin k, d' j ∣ m.removeNth u j := fun j => by
              simpa [Fin.insertNth_apply_succAbove, Fin.removeNth] using hall (m.succAbove j)
            exact ⟨⟨hu, fun j => dvd_trans (hvd' j) (hd'u j)⟩, hd'u⟩
        rw [hset]
      rw [Finset.sum_congr rfl hterm_d', Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rcases Finset.mem_filter.mp hu with ⟨hu_mem, hvu⟩
      rcases (mem_coupledSimplex hZ0).mp hu_mem with ⟨hu_coord, hu_prod, hu_pw⟩
      have hu'_mem : m.removeNth u ∈ coupledSimplex k W Z := by
        rw [mem_coupledSimplex hZ0]
        refine ⟨fun j => hu_coord (m.succAbove j), ?_,
          fun j₁ j₂ hj => hu_pw (succAbove_ne_of_ne m hj)⟩
        have hle : ∏ j : Fin k, m.removeNth u j ≤ ∏ l : Fin (k + 1), u l := by
          rw [Fin.prod_univ_succAbove u m]
          exact Nat.le_mul_of_pos_left _ (hu_coord m).1
        exact le_trans (by exact_mod_cast hle) hu_prod
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have hbox :
          ((coupledSimplex k W Z).filter (fun d' => ∀ j, v j ∣ d' j)).filter
            (fun d' => ∀ j, d' j ∣ m.removeNth u j) =
          Fintype.piFinset (fun j : Fin k => (m.removeNth u j).divisors.filter (v j ∣ ·)) := by
        ext d'
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, hvd'⟩, hd'u⟩
          exact fun j => ⟨⟨hd'u j, Nat.ne_of_gt (hu_coord (m.succAbove j)).1⟩, hvd' j⟩
        · intro hall
          exact ⟨⟨mem_coupledSimplex_of_dvd hZ0 hu'_mem (fun j => (hall j).1.1),
            fun j => (hall j).2⟩, fun j => (hall j).1.1⟩
      rw [hbox, ← Finset.prod_univ_sum
        (fun j : Fin k => (m.removeNth u j).divisors.filter (v j ∣ ·))
        (fun _ a => (((ArithmeticFunction.moebius a : ℤ) : ℝ) * (a : ℝ)) / (a.totient : ℝ))]
      have hcoord : ∀ j : Fin k,
          (∑ a ∈ (m.removeNth u j).divisors.filter (v j ∣ ·),
            (((ArithmeticFunction.moebius a : ℤ) : ℝ) * (a : ℝ)) / (a.totient : ℝ)) =
          (((ArithmeticFunction.moebius (m.removeNth u j) : ℤ) : ℝ) * (v j : ℝ)) /
            ((m.removeNth u j).totient : ℝ) := fun j =>
        sum_divisors_dvd_moebius_mul_div_totient
          (hu_coord (m.succAbove j)).1 (hu_coord (m.succAbove j)).2.1 (hvu j)
      rw [Finset.prod_congr rfl (fun j _ => hcoord j)]
      have htot_u : (∏ l : Fin (k + 1), ((u l).totient : ℝ)) =
          ((u m).totient : ℝ) * ∏ j : Fin k, ((m.removeNth u j).totient : ℝ) := by
        rw [Fin.prod_univ_succAbove _ m]; rfl
      rw [htot_u, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
      simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
      ring
    -- Step 2: Re-index `u` by `c : Fin k → sqFreeCoprimeIcc W ⌊Z⌋₊` (`m.removeNth u j = v j * c j`)
    -- and `uₘ = u m`.
    let C_box : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z⌋₊)
    let F_vc : (Fin k → ℕ) → ℝ := fun c =>
      if (fun j => v j * c j) ∈ coupledSimplex k W Z then
        coupledFiberSum W Z y m (fun j => v j * c j)
      else 0
    have heta_c :
        etaWeight W Z y m v =
          (∏ j : Fin k,
            ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
              (((v j).totient : ℝ) ^ 2))) *
          ∑ c ∈ C_box,
            (∏ j : Fin k,
              (((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))) *
            F_vc c := by
      rw [heta_u, Finset.mul_sum]
      -- Group `u` by `c = fun j => m.removeNth u j / v j ∈ C_box`.
      have hpartition :
          (∑ u ∈ (coupledSimplex (k + 1) W Z).filter
              (fun u => ∀ j : Fin k, v j ∣ m.removeNth u j),
            (y u / ((u m).totient : ℝ)) *
              ∏ j : Fin k,
                ((((ArithmeticFunction.moebius (m.removeNth u j) : ℤ) : ℝ) * (v j : ℝ)) /
                  (((m.removeNth u j).totient : ℝ) ^ 2))) =
          ∑ c ∈ C_box,
            ∑ u ∈ ((coupledSimplex (k + 1) W Z).filter
                (fun u => ∀ j : Fin k, v j ∣ m.removeNth u j)).filter
                (fun u => (fun j => m.removeNth u j / v j) = c),
              (y u / ((u m).totient : ℝ)) *
                ∏ j : Fin k,
                  ((((ArithmeticFunction.moebius (m.removeNth u j) : ℤ) : ℝ) * (v j : ℝ)) /
                    (((m.removeNth u j).totient : ℝ) ^ 2)) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun u hu => ?_) _
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, hvu⟩
        have hu_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp hu_mem).1).1
        rw [Fintype.mem_piFinset] at hu_pi ⊢
        intro j
        rcases mem_sqFreeCoprimeIcc.mp (hu_pi (m.succAbove j)) with ⟨hu1, huZ, hsq_u, hcop_u⟩
        have hmul : v j * (m.removeNth u j / v j) = m.removeNth u j :=
          Nat.mul_div_cancel' (hvu j)
        have hdiv : (m.removeNth u j / v j) ∣ m.removeNth u j := ⟨v j, by rw [mul_comm, hmul]⟩
        rw [mem_sqFreeCoprimeIcc]
        exact ⟨Nat.pos_of_dvd_of_pos hdiv hu1, le_trans (Nat.div_le_self _ _) huZ,
          hsq_u.squarefree_of_dvd hdiv, hcop_u.coprime_dvd_left hdiv⟩
      rw [hpartition]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      let u' : Fin k → ℕ := fun j => v j * c j
      by_cases hu'_ok : u' ∈ coupledSimplex k W Z
      · simp only [F_vc, u', hu'_ok, ↓reduceIte]
        rcases (mem_coupledSimplex hZ0).mp hu'_ok with ⟨hu'_coord, hu'_prod, hu'_pw⟩
        have hfactor_prod :
            (∏ j : Fin k,
              ((((ArithmeticFunction.moebius (u' j) : ℤ) : ℝ) * (v j : ℝ)) /
                (((u' j).totient : ℝ) ^ 2))) =
            (∏ j : Fin k,
              ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
                (((v j).totient : ℝ) ^ 2))) *
              (∏ j : Fin k,
                (((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          have hcop_vc : Nat.Coprime (v j) (c j) :=
            (Nat.squarefree_mul_iff.mp (hu'_coord j).2.1).1
          dsimp [u']
          rw [moebius_mul_of_coprime hcop_vc, Nat.totient_mul hcop_vc, Nat.cast_mul]
          ring
        have hbij_um :
            (∑ u ∈ ((coupledSimplex (k + 1) W Z).filter
                (fun u => ∀ j : Fin k, v j ∣ m.removeNth u j)).filter
                (fun u => (fun j => m.removeNth u j / v j) = c),
              (y u / ((u m).totient : ℝ)) *
                ∏ j : Fin k,
                  ((((ArithmeticFunction.moebius (m.removeNth u j) : ℤ) : ℝ) * (v j : ℝ)) /
                    (((m.removeNth u j).totient : ℝ) ^ 2))) =
            (∏ j : Fin k,
              ((((ArithmeticFunction.moebius (u' j) : ℤ) : ℝ) * (v j : ℝ)) /
                (((u' j).totient : ℝ) ^ 2))) *
              coupledFiberSum W Z y m u' := by
          unfold coupledFiberSum
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun (u : Fin (k + 1) → ℕ) _ => u m) ?_ ?_ ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu1, hc_eq⟩
            rcases Finset.mem_filter.mp hu1 with ⟨hu_mem, hvu⟩
            have hu'_eq : m.removeNth u = u' := by
              ext j; dsimp only [u']; rw [← congrFun hc_eq j]; exact (Nat.mul_div_cancel' (hvu j)).symm
            rcases (mem_coupledSimplex hZ0).mp hu_mem with ⟨hu_c, hu_p, hu_pw⟩
            have hP_pos : (0 : ℝ) < ((∏ j : Fin k, u' j : ℕ) : ℝ) := by
              exact_mod_cast Finset.prod_pos (fun j _ => (hu'_coord j).1)
            rw [Finset.mem_filter, mem_sqFreeCoprimeIcc]
            refine ⟨⟨(hu_c m).1, ?_, (hu_c m).2.1, (hu_c m).2.2⟩, fun j => ?_⟩
            · rw [Nat.le_floor_iff (div_nonneg hZ0 hP_pos.le), le_div_iff₀ hP_pos]
              have hsp : (u m : ℝ) * ((∏ j : Fin k, u' j : ℕ) : ℝ) =
                  ((∏ l : Fin (k + 1), u l : ℕ) : ℝ) := by
                rw [← hu'_eq]
                exact_mod_cast (Fin.prod_univ_succAbove u m).symm
              linarith
            · rw [← hu'_eq]
              exact hu_pw (m.ne_succAbove j)
          · intro u₁ hu₁ u₂ hu₂ hm_eq
            rcases Finset.mem_filter.mp hu₁ with ⟨hu₁', hc₁⟩
            rcases Finset.mem_filter.mp hu₂ with ⟨hu₂', hc₂⟩
            have hvu₁ := (Finset.mem_filter.mp hu₁').2
            have hvu₂ := (Finset.mem_filter.mp hu₂').2
            have hrem1 : m.removeNth u₁ = u' := by
              ext j; dsimp only [u']; rw [← congrFun hc₁ j]; exact (Nat.mul_div_cancel' (hvu₁ j)).symm
            have hrem2 : m.removeNth u₂ = u' := by
              ext j; dsimp only [u']; rw [← congrFun hc₂ j]; exact (Nat.mul_div_cancel' (hvu₂ j)).symm
            have h1 : (m.insertNth (u₁ m) (m.removeNth u₁) : Fin (k + 1) → ℕ) = u₁ :=
              m.insertNth_self_removeNth u₁
            have h2 : (m.insertNth (u₂ m) (m.removeNth u₂) : Fin (k + 1) → ℕ) = u₂ :=
              m.insertNth_self_removeNth u₂
            rw [← h1, ← h2, hm_eq, hrem1, hrem2]
          · intro uₘ huₘ
            rcases Finset.mem_filter.mp huₘ with ⟨huₘ_icc, huₘ_cop⟩
            rcases mem_sqFreeCoprimeIcc.mp huₘ_icc with ⟨hum1, hum_le, hum_sq, hum_copW⟩
            have hP_pos : (0 : ℝ) < ((∏ j : Fin k, u' j : ℕ) : ℝ) := by
              exact_mod_cast Finset.prod_pos (fun j _ => (hu'_coord j).1)
            refine ⟨(m.insertNth uₘ u' : Fin (k + 1) → ℕ), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
              · rw [mem_coupledSimplex hZ0]
                refine ⟨fun l => ?_, ?_, fun l₁ l₂ => ?_⟩
                · refine m.succAboveCases ?_ ?_ l
                  · simpa [Fin.insertNth_apply_same] using ⟨hum1, hum_sq, hum_copW⟩
                  · intro j; simpa [Fin.insertNth_apply_succAbove] using hu'_coord j
                · rw [Fin.prod_univ_succAbove _ m, Nat.cast_mul]
                  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                  have hreal : (uₘ : ℝ) ≤ Z / ((∏ j : Fin k, u' j : ℕ) : ℝ) :=
                    (Nat.le_floor_iff (div_nonneg hZ0 hP_pos.le)).mp hum_le
                  exact (le_div_iff₀ hP_pos).mp hreal
                · refine m.succAboveCases ?_ (fun j₁ => ?_) l₁
                  · refine m.succAboveCases ?_ (fun j₂ => ?_) l₂
                    · intro hl'; exact absurd rfl hl'
                    · intro _
                      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
                        huₘ_cop j₂
                  · refine m.succAboveCases ?_ (fun j₂ => ?_) l₂
                    · intro _
                      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
                        (huₘ_cop j₁).symm
                    · intro hl'
                      have hj12 : j₁ ≠ j₂ := fun heq => hl' (heq ▸ rfl)
                      simpa [Fin.insertNth_apply_succAbove] using hu'_pw hj12
              · intro j
                simp only [Fin.removeNth, Fin.insertNth_apply_succAbove, u']
                exact dvd_mul_right (v j) (c j)
              · ext j
                simp only [Fin.removeNth, Fin.insertNth_apply_succAbove, u']
                exact Nat.mul_div_cancel_left (c j) (hv_coord j).1
            · simp [Fin.insertNth_apply_same]
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu1, hc_eq⟩
            have hvu := (Finset.mem_filter.mp hu1).2
            have hu'_eq : m.removeNth u = u' := by
              ext j; dsimp only [u']; rw [← congrFun hc_eq j]; exact (Nat.mul_div_cancel' (hvu j)).symm
            have hins_eq : (m.insertNth (u m) u' : Fin (k + 1) → ℕ) = u := by
              rw [← hu'_eq]; exact m.insertNth_self_removeNth u
            rw [hu'_eq, hins_eq]
            ring
        rw [hbij_um, hfactor_prod]
        ring
      · simp only [F_vc, u', hu'_ok, ↓reduceIte, mul_zero]
        have hemp : (((coupledSimplex (k + 1) W Z).filter
            (fun u => ∀ j : Fin k, v j ∣ m.removeNth u j)).filter
            (fun u => (fun j => m.removeNth u j / v j) = c)) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hu_mem, hvu⟩, hc_eq⟩
          rcases (mem_coupledSimplex hZ0).mp hu_mem with ⟨hu_c, hu_p, hu_pw⟩
          have hu'_eq : m.removeNth u = u' := by
            ext j; dsimp only [u']; rw [← congrFun hc_eq j]; exact (Nat.mul_div_cancel' (hvu j)).symm
          apply hu'_ok
          rw [← hu'_eq, mem_coupledSimplex hZ0]
          refine ⟨fun j => hu_c (m.succAbove j), ?_,
            fun j₁ j₂ hj => hu_pw (succAbove_ne_of_ne m hj)⟩
          have hle : ∏ j : Fin k, m.removeNth u j ≤ ∏ l : Fin (k + 1), u l := by
            rw [Fin.prod_univ_succAbove u m]
            exact Nat.le_mul_of_pos_left _ (hu_c m).1
          exact le_trans (by exact_mod_cast hle) hu_p
        rw [hemp, Finset.sum_empty]
    -- Step 3: Split `c = 1` from `c ≠ 1` in `heta_c`.
    rw [heta_c]
    let c₁ : Fin k → ℕ := fun _ => 1
    have hZ_fl1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
    have hc₁_mem : c₁ ∈ C_box :=
      Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hZ_fl1)
    rw [← Finset.add_sum_erase C_box _ hc₁_mem]
    have hc₁_term :
        (∏ j : Fin k,
          (((ArithmeticFunction.moebius (c₁ j) : ℤ) : ℝ) / (((c₁ j).totient : ℝ) ^ 2))) *
          F_vc c₁ = coupledFiberSum W Z y m v := by
      dsimp [c₁, F_vc]
      simp [hv_mem]
    rw [hc₁_term, mul_add, add_sub_cancel_left, abs_mul]
    have hv_abs :
        |∏ j : Fin k,
          ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
            (((v j).totient : ℝ) ^ 2))| ≤
        ∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) := by
      rw [Finset.abs_prod]
      refine finset_prod_le_prod' (fun _ _ => abs_nonneg _) (fun j _ => ?_)
      rw [abs_div, abs_mul, abs_of_nonneg (a := (v j : ℝ)) (Nat.cast_nonneg (v j)),
        abs_of_nonneg (a := ((v j).totient : ℝ) ^ 2) (sq_nonneg _)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_moebius_le_one _)) (sq_nonneg _)
    have herase_eq : C_box.erase c₁ = C_box.filter (fun c => ∃ j : Fin k, c j ≠ 1) := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hmem⟩
        refine ⟨hmem, ?_⟩
        by_contra hall; push Not at hall; exact hne (funext hall)
      · rintro ⟨hmem, j, hne⟩
        exact ⟨fun heq => hne (congrFun heq j), hmem⟩
    have hc_tail :
        |∑ c ∈ C_box.erase c₁,
          (∏ j : Fin k,
            (((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))) *
          F_vc c| ≤
        ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d) := by
      rw [herase_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_c : ∀ c ∈ C_box.filter (fun c => ∃ j : Fin k, c j ≠ 1),
          |(∏ j : Fin k,
            (((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))) *
            F_vc c| ≤
          (∏ j : Fin k, ((1 : ℝ) / (((c j).totient : ℝ) ^ 2))) * (M_F * S_1d) := by
        intro c _
        rw [abs_mul, Finset.abs_prod]
        have h1 : (∏ j : Fin k,
            |(((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))|) ≤
            ∏ j : Fin k, ((1 : ℝ) / (((c j).totient : ℝ) ^ 2)) := by
          refine finset_prod_le_prod' (fun _ _ => abs_nonneg _) (fun j _ => ?_)
          rw [abs_div, abs_of_nonneg (a := ((c j).totient : ℝ) ^ 2) (sq_nonneg _)]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one _) (sq_nonneg _)
        have h2 : |F_vc c| ≤ M_F * S_1d := by
          dsimp [F_vc]
          split_ifs with hok
          · exact abs_coupledFiberSum_le hZ hMF hy m hok
          · rw [abs_zero]
            exact mul_nonneg hMF (Finset.sum_nonneg (fun _ _ => by positivity))
        exact mul_le_mul h1 h2 (abs_nonneg _)
          (Finset.prod_nonneg (fun _ _ => by positivity))
      calc (∑ c ∈ C_box.filter (fun c => ∃ j : Fin k, c j ≠ 1),
              |(∏ j : Fin k,
                (((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))) *
                F_vc c|)
          ≤ (∑ c ∈ C_box.filter (fun c => ∃ j : Fin k, c j ≠ 1),
              ∏ j : Fin k, ((1 : ℝ) / (((c j).totient : ℝ) ^ 2))) * (M_F * S_1d) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum hper_c
        _ ≤ ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d) := by
            have htail := sum_tuple_inv_totient_sq_ne_one_le (ι := Fin k) hw₀2
              (by simpa [Fintype.card_fin] using hw₀_k) hW_wheel ⌊Z⌋₊
            simpa [C_box, Fintype.card_fin] using
              mul_le_mul_of_nonneg_right htail
                (mul_nonneg hMF (Finset.sum_nonneg (fun _ _ => by positivity)))
    calc |∏ j : Fin k,
            ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
              (((v j).totient : ℝ) ^ 2))| *
          |∑ c ∈ C_box.erase c₁,
            (∏ j : Fin k,
              (((ArithmeticFunction.moebius (c j) : ℤ) : ℝ) / (((c j).totient : ℝ) ^ 2))) *
            F_vc c|
        ≤ (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            (((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d)) :=
          mul_le_mul hv_abs hc_tail (abs_nonneg _)
            (Finset.prod_nonneg (fun _ _ => by positivity))
      _ = (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d) := by ring

lemma abs_etaWeight_le {k W w₀ : ℕ} (hw₀2 : 2 ≤ w₀) (hw₀_k : 4 * k ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {Z : ℝ} (hZ : 1 ≤ Z) {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) W Z, |y u| ≤ M_F)
    (m : Fin (k + 1)) (v : Fin k → ℕ) :
    |etaWeight W Z y m v| ≤
      2 * M_F * (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) *
        ∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) := by
  have hS_nn : 0 ≤ ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hprod_nn : 0 ≤ ∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  rcases etaWeight_approx hw₀2 hw₀_k hW_wheel hZ hMF hy m v with ⟨hnot, hmem_bound⟩
  by_cases hv : v ∈ coupledSimplex k W Z
  · have herr := hmem_bound hv
    let main := (∏ j : Fin k, (((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
      (((v j).totient : ℝ) ^ 2)) * coupledFiberSum W Z y m v
    have hmain_le : |main| ≤
        (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
          (M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) := by
      dsimp [main]
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul ?_ (abs_coupledFiberSum_le hZ hMF hy m hv) (abs_nonneg _) hprod_nn
      refine finset_prod_le_prod' (fun _ _ => abs_nonneg _) (fun j _ => ?_)
      rw [abs_div, abs_mul, abs_of_nonneg (a := (v j : ℝ)) (Nat.cast_nonneg (v j)), abs_of_nonneg (a := ((v j).totient : ℝ) ^ 2) (sq_nonneg _)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_moebius_le_one _)) (sq_nonneg _)
    have h4k_le1 : (4 * (k : ℝ)) / (w₀ : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hw₀_k
    have htri : |etaWeight W Z y m v| ≤ |etaWeight W Z y m v - main| + |main| := by
      have : etaWeight W Z y m v = (etaWeight W Z y m v - main) + main := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    calc |etaWeight W Z y m v|
        ≤ (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            ((4 * (k : ℝ)) / (w₀ : ℝ)) *
            (M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) +
          (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            (M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) :=
          htri.trans (add_le_add herr hmain_le)
      _ ≤ (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) * 1 *
            (M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) +
          (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
            (M_F * ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4k_le1 hprod_nn)
              (mul_nonneg hMF hS_nn)) le_rfl
      _ = 2 * M_F * (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) *
            ∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) := by ring
  · rw [hnot hv, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMF) hS_nn) hprod_nn

/-! ## Section 4: Unified Off-Diagonal Cross-Coprimality Bilinear Expansion -/

/-- The off-diagonal index type `{(i, j) ∈ Fin n × Fin n | i ≠ j}` of cardinality `n * (n - 1)`. -/
abbrev OffDiag (n : ℕ) : Type :=
  { ij : Fin n × Fin n // ij.1 ≠ ij.2 }

lemma card_offDiag_le (n : ℕ) : Fintype.card (OffDiag n) ≤ n * n := by
  calc Fintype.card (OffDiag n)
      ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
    _ = n * n := by simp [Fintype.card_prod, Fintype.card_fin]

/-- Row product `A_i(s) = ∏_{p : OffDiag n, p.1.1 = i} s(p)`. -/
def rowProd {n : ℕ} (s : OffDiag n → ℕ) (i : Fin n) : ℕ :=
  ∏ p ∈ Finset.univ.filter (fun p : OffDiag n => p.1.1 = i), s p

/-- Column product `B_j(s) = ∏_{p : OffDiag n, p.1.2 = j} s(p)`. -/
def colProd {n : ℕ} (s : OffDiag n → ℕ) (j : Fin n) : ℕ :=
  ∏ p ∈ Finset.univ.filter (fun p : OffDiag n => p.1.2 = j), s p

/-- Compatibility condition ensuring `(r, s)` can simultaneously divide a pair `(d, e)` in
`coupledSimplex n W Z`. -/
def CompatRS {n : ℕ} (r : Fin n → ℕ) (s : OffDiag n → ℕ) : Prop :=
  Pairwise (fun p₁ p₂ => Nat.Coprime (s p₁) (s p₂)) ∧
    ∀ (i : Fin n) (p : OffDiag n), Nat.Coprime (r i) (s p)

/-- Divisor-filtered sum `∑_{d ∈ coupledSimplex n W Z, ∀ i, u_i ∣ d_i} α(d)`. -/
noncomputable def coupledDivSum {n : ℕ} (W : ℕ) (Z : ℝ) (α : (Fin n → ℕ) → ℝ)
    (u : Fin n → ℕ) : ℝ :=
  ∑ d ∈ (coupledSimplex n W Z).filter (fun d => ∀ i : Fin n, u i ∣ d i), α d

lemma totient_prod_rowProd_eq {n : ℕ} {s : OffDiag n → ℕ}
    (hpw : Pairwise (fun p₁ p₂ => Nat.Coprime (s p₁) (s p₂))) :
    (∏ i : Fin n, ((rowProd s i).totient : ℝ)) =
      ∏ p : OffDiag n, ((s p).totient : ℝ) := by
  have h1 : ∀ i : Fin n,
      ((rowProd s i).totient : ℝ) =
        ∏ p ∈ Finset.univ.filter (fun p : OffDiag n => p.1.1 = i), ((s p).totient : ℝ) := by
    intro i
    unfold rowProd
    rw [totient_prod_of_pairwise_coprime (fun p₁ _ p₂ _ hp12 => hpw hp12), Nat.cast_prod]
  rw [Finset.prod_congr rfl (fun i _ => h1 i)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma totient_prod_colProd_eq {n : ℕ} {s : OffDiag n → ℕ}
    (hpw : Pairwise (fun p₁ p₂ => Nat.Coprime (s p₁) (s p₂))) :
    (∏ j : Fin n, ((colProd s j).totient : ℝ)) =
      ∏ p : OffDiag n, ((s p).totient : ℝ) := by
  have h1 : ∀ j : Fin n,
      ((colProd s j).totient : ℝ) =
        ∏ p ∈ Finset.univ.filter (fun p : OffDiag n => p.1.2 = j), ((s p).totient : ℝ) := by
    intro j
    unfold colProd
    rw [totient_prod_of_pairwise_coprime (fun p₁ _ p₂ _ hp12 => hpw hp12), Nat.cast_prod]
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma prod_rowProd_eq {n : ℕ} (s : OffDiag n → ℕ) :
    (∏ i : Fin n, (rowProd s i : ℝ)) = ∏ p : OffDiag n, (s p : ℝ) := by
  have h1 : ∀ i : Fin n, (rowProd s i : ℝ) =
      ∏ p ∈ Finset.univ.filter (fun p : OffDiag n => p.1.1 = i), (s p : ℝ) := by
    intro i; unfold rowProd; rw [Nat.cast_prod]
  rw [Finset.prod_congr rfl (fun i _ => h1 i)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma prod_colProd_eq {n : ℕ} (s : OffDiag n → ℕ) :
    (∏ j : Fin n, (colProd s j : ℝ)) = ∏ p : OffDiag n, (s p : ℝ) := by
  have h1 : ∀ j : Fin n, (colProd s j : ℝ) =
      ∏ p ∈ Finset.univ.filter (fun p : OffDiag n => p.1.2 = j), (s p : ℝ) := by
    intro j; unfold colProd; rw [Nat.cast_prod]
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- **Unified Off-Diagonal Cross-Coprimality Bilinear Expansion**:
Expands the `∀ i ≠ j, Coprime (d i) (e j)` bilinear form over `(s, r)` into factored
`coupledDivSum` products. -/
theorem coupled_offDiag_bilinear_eq {n W : ℕ} {Z : ℝ} (hZ : 1 ≤ Z)
    (α : (Fin n → ℕ) → ℝ) (w : ℕ → ℝ) :
    (∑ d ∈ coupledSimplex n W Z,
      ∑ e ∈ coupledSimplex n W Z,
        if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then
          α d * α e * ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, w r_i)
        else 0) =
    open Classical in
    ∑ s ∈ Fintype.piFinset (fun _ : OffDiag n => sqFreeCoprimeIcc W ⌊Z⌋₊),
      (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
      ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)).filter
          (fun r => CompatRS r s),
        (∏ i : Fin n, w (r i)) *
          coupledDivSum W Z α (fun i => r i * rowProd s i) *
          coupledDivSum W Z α (fun j => r j * colProd s j) := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  let S_box := Fintype.piFinset (fun _ : OffDiag n => sqFreeCoprimeIcc W ⌊Z⌋₊)
  let R_box := Fintype.piFinset (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)
  have hgcd_div_eq :
      ∀ {a b : ℕ}, a ∈ sqFreeCoprimeIcc W ⌊Z⌋₊ → b ∈ sqFreeCoprimeIcc W ⌊Z⌋₊ →
        (Nat.gcd a b).divisors = (sqFreeCoprimeIcc W ⌊Z⌋₊).filter (fun c => c ∣ a ∧ c ∣ b) := by
    intro a b ha hb
    rcases mem_sqFreeCoprimeIcc.mp ha with ⟨ha1, haZ, hsq_a, hcop_a⟩
    ext c
    simp only [Nat.mem_divisors, Finset.mem_filter, mem_sqFreeCoprimeIcc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hca, hcb⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hca ha1, le_trans (Nat.le_of_dvd ha1 hca) haZ,
        hsq_a.squarefree_of_dvd hca, hcop_a.coprime_dvd_left hca⟩, hca, hcb⟩
    · rintro ⟨_, hca, hcb⟩
      exact ⟨⟨hca, hcb⟩, Nat.gcd_ne_zero_left (by omega)⟩
  -- Rewrite each `(d, e)` summand as a sum over `s ∈ S_box` and `r ∈ R_box`.
  have hper_de :
      ∀ d ∈ coupledSimplex n W Z, ∀ e ∈ coupledSimplex n W Z,
        (if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then
          α d * α e * ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, w r_i)
        else 0) =
        ∑ s ∈ S_box,
          ∑ r ∈ R_box,
            if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
                (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
              (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
                (∏ i : Fin n, w (r i)) * α d * α e
            else 0 := by
    intro d hd e he
    have hd_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have he_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    rw [Fintype.mem_piFinset] at hd_pi he_pi
    have hind_s :
        (if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) =
        ∑ s ∈ S_box,
          if ∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2 then
            ∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)
          else 0 := by
      have h1 :
          (if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) =
          ∏ p : OffDiag n,
            (if Nat.gcd (d p.1.1) (e p.1.2) = 1 then (1 : ℝ) else 0) := by
        by_cases hall : ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2)
        · have hpr : (∏ p : OffDiag n,
              (if Nat.gcd (d p.1.1) (e p.1.2) = 1 then (1 : ℝ) else 0)) = 1 :=
            Finset.prod_eq_one (fun p _ => by
              have hgp : Nat.gcd (d p.1.1) (e p.1.2) = 1 := hall p
              simp [hgp])
          rw [hpr, ite_eq_left_of_eq_true _ _ (eq_true hall)]
        · have hpr : (∏ p : OffDiag n,
              (if Nat.gcd (d p.1.1) (e p.1.2) = 1 then (1 : ℝ) else 0)) = 0 := by
            have hall' := hall
            push Not at hall'
            rcases hall' with ⟨p₀, hp₀⟩
            exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by
              have hgp : Nat.gcd (d p₀.1.1) (e p₀.1.2) ≠ 1 := hp₀
              simp [hgp])
          rw [hpr, ite_eq_right_of_eq_false _ _ (eq_false hall)]
      rw [h1]
      have h2 : ∀ p : OffDiag n,
          (if Nat.gcd (d p.1.1) (e p.1.2) = 1 then (1 : ℝ) else 0) =
          ∑ a ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            if a ∣ d p.1.1 ∧ a ∣ e p.1.2 then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0 := by
        intro p
        have hg1 : 1 ≤ Nat.gcd (d p.1.1) (e p.1.2) :=
          Nat.gcd_pos_of_pos_left _ (mem_sqFreeCoprimeIcc.mp (hd_pi p.1.1)).1
        rw [← sum_divisors_moebius_real _ hg1, hgcd_div_eq (hd_pi p.1.1) (he_pi p.1.2),
          Finset.sum_filter]
      rw [Finset.prod_congr rfl (fun p _ => h2 p),
        Finset.prod_univ_sum (fun _ : OffDiag n => sqFreeCoprimeIcc W ⌊Z⌋₊)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hs_ok : ∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2
      · have hpr : (∏ p : OffDiag n,
            (if s p ∣ d p.1.1 ∧ s p ∣ e p.1.2 then
              ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ) else 0)) =
            ∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ) :=
          Finset.prod_congr rfl (fun p _ => by simp [hs_ok p])
        rw [hpr, ite_eq_left_of_eq_true _ _ (eq_true hs_ok)]
      · have hpr : (∏ p : OffDiag n,
            (if s p ∣ d p.1.1 ∧ s p ∣ e p.1.2 then
              ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ) else 0)) = 0 := by
          have hs_ok' := hs_ok
          push Not at hs_ok'
          rcases hs_ok' with ⟨p₀, hp₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [not_and.mpr hp₀])
        rw [hpr, ite_eq_right_of_eq_false _ _ (eq_false hs_ok)]
    have hind_r :
        (∏ i : Fin n, ∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, w r_i) =
        ∑ r ∈ R_box,
          if ∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i then ∏ i : Fin n, w (r i) else 0 := by
      have h1 : ∀ i : Fin n,
          (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, w r_i) =
          ∑ a ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            if a ∣ d i ∧ a ∣ e i then w a else 0 := by
        intro i
        rw [hgcd_div_eq (hd_pi i) (he_pi i), Finset.sum_filter]
      rw [Finset.prod_congr rfl (fun i _ => h1 i),
        Finset.prod_univ_sum (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr_ok : ∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i
      · have hpr : (∏ i : Fin n, (if r i ∣ d i ∧ r i ∣ e i then w (r i) else 0)) =
            ∏ i : Fin n, w (r i) :=
          Finset.prod_congr rfl (fun i _ => by simp [hr_ok i])
        rw [hpr, ite_eq_left_of_eq_true _ _ (eq_true hr_ok)]
      · have hpr : (∏ i : Fin n, (if r i ∣ d i ∧ r i ∣ e i then w (r i) else 0)) = 0 := by
          have hr_ok' := hr_ok
          push Not at hr_ok'
          rcases hr_ok' with ⟨i₀, hi₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_and.mpr hi₀])
        rw [hpr, ite_eq_right_of_eq_false _ _ (eq_false hr_ok)]
    have hsplit_if :
        (if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then
          α d * α e * ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, w r_i)
        else 0) =
        (if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) *
          (∏ i : Fin n, ∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, w r_i) * (α d * α e) := by
      split_ifs <;> ring
    rw [hsplit_if, hind_s, hind_r, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases hs : ∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2 <;>
      by_cases hr : ∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i <;>
      simp [hs, hr, mul_assoc]
  -- Swap `(d, e)` with `(s, r)` via 2×2 `Finset.sum_comm`:
  have hswap2 :
      (∑ d ∈ coupledSimplex n W Z,
        ∑ e ∈ coupledSimplex n W Z,
          ∑ s ∈ S_box,
            ∑ r ∈ R_box,
              if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
                  (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
                (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
                  (∏ i : Fin n, w (r i)) * α d * α e
              else 0) =
      ∑ s ∈ S_box,
        ∑ r ∈ R_box,
          ∑ d ∈ coupledSimplex n W Z,
            ∑ e ∈ coupledSimplex n W Z,
              if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
                  (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
                (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
                  (∏ i : Fin n, w (r i)) * α d * α e
              else 0 := by
    trans (∑ d ∈ coupledSimplex n W Z, ∑ s ∈ S_box, ∑ e ∈ coupledSimplex n W Z, ∑ r ∈ R_box,
      if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
          (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
        (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
          (∏ i : Fin n, w (r i)) * α d * α e
      else 0)
    · refine Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    trans (∑ s ∈ S_box, ∑ d ∈ coupledSimplex n W Z, ∑ e ∈ coupledSimplex n W Z, ∑ r ∈ R_box,
      if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
          (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
        (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
          (∏ i : Fin n, w (r i)) * α d * α e
      else 0)
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl (fun s _ => ?_)
    trans (∑ d ∈ coupledSimplex n W Z, ∑ r ∈ R_box, ∑ e ∈ coupledSimplex n W Z,
      if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
          (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
        (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
          (∏ i : Fin n, w (r i)) * α d * α e
      else 0)
    · refine Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => hper_de d hd e he)),
    hswap2]
  clear hswap2 hper_de
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases hcompat : CompatRS r s
  · simp only [hcompat, ↓reduceIte]
    rcases hcompat with ⟨hpw_s, hcop_rs⟩
    have hd_equiv : ∀ d ∈ coupledSimplex n W Z,
        ((∀ i : Fin n, r i ∣ d i) ∧ (∀ p : OffDiag n, s p ∣ d p.1.1)) ↔
          (∀ i : Fin n, (r i * rowProd s i) ∣ d i) := by
      intro d _
      constructor
      · rintro ⟨hrd, hsd⟩ i
        have hcop_r_row : Nat.Coprime (r i) (rowProd s i) := by
          unfold rowProd
          exact Nat.Coprime.prod_right (fun p _ => hcop_rs i p)
        have hrow_dvd : rowProd s i ∣ d i := by
          unfold rowProd
          refine prod_dvd_of_pairwise_coprime (fun p₁ _ p₂ _ hp12 => hpw_s hp12) (fun p hp => ?_)
          have hpi : p.1.1 = i := (Finset.mem_filter.mp hp).2
          exact hpi ▸ hsd p
        exact hcop_r_row.mul_dvd_of_dvd_of_dvd (hrd i) hrow_dvd
      · intro hmul
        refine ⟨fun i => dvd_trans (dvd_mul_right (r i) _) (hmul i), fun p => ?_⟩
        have hsp_row : s p ∣ rowProd s p.1.1 := by
          unfold rowProd
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        exact dvd_trans (dvd_trans hsp_row (dvd_mul_left _ (r p.1.1))) (hmul p.1.1)
    have he_equiv : ∀ e ∈ coupledSimplex n W Z,
        ((∀ j : Fin n, r j ∣ e j) ∧ (∀ p : OffDiag n, s p ∣ e p.1.2)) ↔
          (∀ j : Fin n, (r j * colProd s j) ∣ e j) := by
      intro e _
      constructor
      · rintro ⟨hre, hse⟩ j
        have hcop_r_col : Nat.Coprime (r j) (colProd s j) := by
          unfold colProd
          exact Nat.Coprime.prod_right (fun p _ => hcop_rs j p)
        have hcol_dvd : colProd s j ∣ e j := by
          unfold colProd
          refine prod_dvd_of_pairwise_coprime (fun p₁ _ p₂ _ hp12 => hpw_s hp12) (fun p hp => ?_)
          have hpj : p.1.2 = j := (Finset.mem_filter.mp hp).2
          exact hpj ▸ hse p
        exact hcop_r_col.mul_dvd_of_dvd_of_dvd (hre j) hcol_dvd
      · intro hmul
        refine ⟨fun j => dvd_trans (dvd_mul_right (r j) _) (hmul j), fun p => ?_⟩
        have hsp_col : s p ∣ colProd s p.1.2 := by
          unfold colProd
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        exact dvd_trans (dvd_trans hsp_col (dvd_mul_left _ (r p.1.2))) (hmul p.1.2)
    have hfactor_de :
        (∑ d ∈ coupledSimplex n W Z,
          ∑ e ∈ coupledSimplex n W Z,
            if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
                (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
              (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
                (∏ i : Fin n, w (r i)) * α d * α e
            else 0) =
        (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
          ((∏ i : Fin n, w (r i)) *
            coupledDivSum W Z α (fun i => r i * rowProd s i) *
            coupledDivSum W Z α (fun j => r j * colProd s j)) := by
      unfold coupledDivSum
      rw [Finset.sum_filter, Finset.sum_filter]
      have hrw1 : ∀ d ∈ coupledSimplex n W Z,
          (∑ e ∈ coupledSimplex n W Z,
            if (∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
                (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2) then
              (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
                (∏ i : Fin n, w (r i)) * α d * α e
            else 0) =
          (if ∀ i : Fin n, r i * rowProd s i ∣ d i then
            (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
              (∏ i : Fin n, w (r i)) * α d
          else 0) *
          (∑ e ∈ coupledSimplex n W Z,
            if ∀ j : Fin n, r j * colProd s j ∣ e j then α e else 0) := by
        intro d hd
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e he => ?_)
        have hcond :
            ((∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
              (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2)) ↔
            ((∀ i : Fin n, r i * rowProd s i ∣ d i) ∧
              (∀ j : Fin n, r j * colProd s j ∣ e j)) := by
          rw [← hd_equiv d hd, ← he_equiv e he, forall_and, forall_and]
          tauto
        rw [if_congr hcond rfl rfl]
        by_cases h1 : ∀ i : Fin n, r i * rowProd s i ∣ d i <;>
          by_cases h2 : ∀ j : Fin n, r j * colProd s j ∣ e j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩),
            ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.2)),
            ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.1)),
            ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.1)),
            ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
      rw [Finset.sum_congr rfl hrw1, ← Finset.sum_mul]
      have hrw_d :
          (∑ d ∈ coupledSimplex n W Z,
            if ∀ i : Fin n, r i * rowProd s i ∣ d i then
              (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
                (∏ i : Fin n, w (r i)) * α d
            else 0) =
          ((∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
            (∏ i : Fin n, w (r i))) *
            ∑ d ∈ coupledSimplex n W Z,
              if ∀ i : Fin n, r i * rowProd s i ∣ d i then α d else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        split_ifs <;> ring
      rw [hrw_d]
      ring
    exact hfactor_de
  · simp only [hcompat, ↓reduceIte]
    refine Finset.sum_eq_zero (fun d hd => Finset.sum_eq_zero (fun e he => ?_))
    rcases (mem_coupledSimplex hZ0).mp hd with ⟨_, _, hpw_d⟩
    rcases (mem_coupledSimplex hZ0).mp he with ⟨_, _, hpw_e⟩
    have hnot_cond :
        ¬ ((∀ i : Fin n, r i ∣ d i ∧ r i ∣ e i) ∧
            (∀ p : OffDiag n, s p ∣ d p.1.1 ∧ s p ∣ e p.1.2)) := by
      rintro ⟨hr_de, hs_de⟩
      apply hcompat
      refine ⟨fun p₁ p₂ hp12 => ?_, fun i p => ?_⟩
      · by_cases hrow : p₁.1.1 = p₂.1.1
        · have hcol : p₁.1.2 ≠ p₂.1.2 := fun hc =>
            hp12 (Subtype.ext (Prod.ext hrow hc))
          exact ((hpw_e hcol).coprime_dvd_left (hs_de p₁).2).coprime_dvd_right (hs_de p₂).2
        · exact ((hpw_d hrow).coprime_dvd_left (hs_de p₁).1).coprime_dvd_right (hs_de p₂).1
      · by_cases hi : i = p.1.1
        · have hij : i ≠ p.1.2 := hi ▸ p.2
          exact ((hpw_e hij).coprime_dvd_left (hr_de i).2).coprime_dvd_right (hs_de p).2
        · exact ((hpw_d hi).coprime_dvd_left (hr_de i).1).coprime_dvd_right (hs_de p).1
    simp only [hnot_cond, ↓reduceIte]

/-! ## Section 5: `S₁` and `S₂^{(m)}` Quadratic Form Diagonalization Theorems -/

/-- **`S₁` Quadratic Form Diagonalization Theorem**:
Approximates the cross-coprime `1 / lcm` Selberg quadratic form by
`∑_{r ∈ coupledSimplex n W Z} y(r)^2 / ∏ φ(r_i)` up to `(4 n^2 / w₀) * M_F^2 * S_{1d}^n`. -/
theorem selberg_S1_quadratic_approx {n W w₀ : ℕ} (hw₀2 : 2 ≤ w₀) (hw₀_n : 4 * (n * n) ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {Z : ℝ} (hZ : 1 ≤ Z) {y : (Fin n → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex n W Z, |y u| ≤ M_F) :
    |(∑ d ∈ coupledSimplex n W Z,
        ∑ e ∈ coupledSimplex n W Z,
          open Classical in
          if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then
            (selbergWeight W Z y d * selbergWeight W Z y e) /
              ∏ i : Fin n, (Nat.lcm (d i) (e i) : ℝ)
          else 0) -
      (∑ r ∈ coupledSimplex n W Z,
        (y r) ^ 2 / ∏ i : Fin n, ((r i).totient : ℝ))| ≤
      ((4 * (n : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 *
        (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ n := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  let S_1d : ℝ := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)
  let α : (Fin n → ℕ) → ℝ := fun d => selbergWeight W Z y d / ∏ i : Fin n, (d i : ℝ)
  have hlhs_eq :
      (∑ d ∈ coupledSimplex n W Z,
        ∑ e ∈ coupledSimplex n W Z,
          if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then
            (selbergWeight W Z y d * selbergWeight W Z y e) /
              ∏ i : Fin n, (Nat.lcm (d i) (e i) : ℝ)
          else 0) =
      ∑ d ∈ coupledSimplex n W Z,
        ∑ e ∈ coupledSimplex n W Z,
          if ∀ p : OffDiag n, Nat.Coprime (d p.1.1) (e p.1.2) then
            α d * α e * ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, (r_i.totient : ℝ))
          else 0 := by
    refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => ?_))
    rcases (mem_coupledSimplex hZ0).mp hd with ⟨hd_c, _, _⟩
    rcases (mem_coupledSimplex hZ0).mp he with ⟨he_c, _, _⟩
    split_ifs with hcop
    · dsimp [α]
      have hlcm :
          (1 : ℝ) / (∏ i : Fin n, (Nat.lcm (d i) (e i) : ℝ)) =
          (1 / ((∏ i : Fin n, (d i : ℝ)) * (∏ i : Fin n, (e i : ℝ)))) *
            ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, (r_i.totient : ℝ)) := by
        calc (1 : ℝ) / (∏ i : Fin n, (Nat.lcm (d i) (e i) : ℝ))
            = ∏ i : Fin n, ((1 : ℝ) / (Nat.lcm (d i) (e i) : ℝ)) := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one]
          _ = ∏ i : Fin n, ((1 / ((d i : ℝ) * (e i : ℝ))) *
                ∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, (r_i.totient : ℝ)) :=
                Finset.prod_congr rfl (fun i _ =>
                  inv_lcm_eq_sum_divisors_gcd (hd_c i).1 (he_c i).1)
          _ = (∏ i : Fin n, (1 / ((d i : ℝ) * (e i : ℝ)))) *
                ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, (r_i.totient : ℝ)) :=
                Finset.prod_mul_distrib
          _ = (1 / ((∏ i : Fin n, (d i : ℝ)) * (∏ i : Fin n, (e i : ℝ)))) *
                ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, (r_i.totient : ℝ)) := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib]
      calc (selbergWeight W Z y d * selbergWeight W Z y e) /
              (∏ i : Fin n, (Nat.lcm (d i) (e i) : ℝ))
          = (selbergWeight W Z y d * selbergWeight W Z y e) *
              ((1 : ℝ) / ∏ i : Fin n, (Nat.lcm (d i) (e i) : ℝ)) := (mul_one_div _ _).symm
        _ = (selbergWeight W Z y d / ∏ i : Fin n, (d i : ℝ)) *
              (selbergWeight W Z y e / ∏ i : Fin n, (e i : ℝ)) *
              ∏ i : Fin n, (∑ r_i ∈ (Nat.gcd (d i) (e i)).divisors, (r_i.totient : ℝ)) := by
            rw [hlcm]; ring
    · rfl
  rw [hlhs_eq, coupled_offDiag_bilinear_eq hZ α (fun r => (r.totient : ℝ))]
  let S_box := Fintype.piFinset (fun _ : OffDiag n => sqFreeCoprimeIcc W ⌊Z⌋₊)
  let R_box := Fintype.piFinset (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)
  let s₁ : OffDiag n → ℕ := fun _ => 1
  have hZ_fl1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
  have hs₁_mem : s₁ ∈ S_box :=
    Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hZ_fl1)
  rw [← Finset.add_sum_erase S_box _ hs₁_mem]
  -- Evaluate the `s = 1` main term.
  have hs₁_main :
      (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s₁ p) : ℤ) : ℝ)) *
        (∑ r ∈ R_box.filter (fun r => CompatRS r s₁),
          (∏ i : Fin n, ((r i).totient : ℝ)) *
            coupledDivSum W Z α (fun i => r i * rowProd s₁ i) *
            coupledDivSum W Z α (fun j => r j * colProd s₁ j)) =
      ∑ r ∈ coupledSimplex n W Z, (y r) ^ 2 / ∏ i : Fin n, ((r i).totient : ℝ) := by
    have hmu1 : (∏ p : OffDiag n, ((ArithmeticFunction.moebius (s₁ p) : ℤ) : ℝ)) = 1 := by
      simp [s₁]
    have hrow1 : ∀ i : Fin n, rowProd s₁ i = 1 := fun i => by simp [rowProd, s₁]
    have hcol1 : ∀ j : Fin n, colProd s₁ j = 1 := fun j => by simp [colProd, s₁]
    have hcompat1 : ∀ r : Fin n → ℕ, CompatRS r s₁ := fun _ =>
      ⟨fun _ _ _ => Nat.coprime_one_left _, fun _ _ => Nat.coprime_one_right _⟩
    rw [hmu1, one_mul, Finset.filter_true_of_mem (fun r _ => hcompat1 r)]
    have hterm_r : ∀ r ∈ R_box,
        (∏ i : Fin n, ((r i).totient : ℝ)) *
          coupledDivSum W Z α (fun i => r i * rowProd s₁ i) *
          coupledDivSum W Z α (fun j => r j * colProd s₁ j) =
        if r ∈ coupledSimplex n W Z then
          (y r) ^ 2 / ∏ i : Fin n, ((r i).totient : ℝ)
        else 0 := by
      intro r hr
      simp only [hrow1, hcol1, mul_one]
      have hdiv_r : coupledDivSum W Z α r =
          if r ∈ coupledSimplex n W Z then
            ((∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) * y r) /
              ∏ i : Fin n, ((r i).totient : ℝ)
          else 0 := sum_selbergWeight_div_id hZ y r
      rw [hdiv_r]
      split_ifs with hrm
      · rcases (mem_coupledSimplex hZ0).mp hrm with ⟨hr_c, _, _⟩
        have hmu_sq : (∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          exact Finset.prod_eq_one (fun i _ => moebius_sq_of_squarefree (hr_c i).2.1)
        have htot_ne : (∏ i : Fin n, ((r i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i _ => by
            exact_mod_cast (Nat.totient_pos.mpr (hr_c i).1).ne')
        calc (∏ i : Fin n, ((r i).totient : ℝ)) *
                (((∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) * y r) /
                  ∏ i : Fin n, ((r i).totient : ℝ)) *
                (((∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) * y r) /
                  ∏ i : Fin n, ((r i).totient : ℝ))
            = ((∏ i : Fin n, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) ^ 2 * (y r) ^ 2) *
                ((∏ i : Fin n, ((r i).totient : ℝ)) /
                  ((∏ i : Fin n, ((r i).totient : ℝ)) * (∏ i : Fin n, ((r i).totient : ℝ)))) :=
              by ring
          _ = (y r) ^ 2 / ∏ i : Fin n, ((r i).totient : ℝ) := by
              rw [hmu_sq, one_mul]
              field_simp [htot_ne]
      · ring
    rw [Finset.sum_congr rfl hterm_r, ← Finset.sum_filter]
    have hset : R_box.filter (· ∈ coupledSimplex n W Z) = coupledSimplex n W Z := by
      ext r
      simp only [Finset.mem_filter, R_box]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, h⟩⟩
    rw [hset]
  rw [hs₁_main, add_sub_cancel_left]
  -- Bound the `s ≠ 1` error terms.
  have herase_eq : S_box.erase s₁ = S_box.filter (fun s => ∃ p : OffDiag n, s p ≠ 1) := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hmem, ?_⟩
      by_contra hall; push Not at hall; exact hne (funext hall)
    · rintro ⟨hmem, p, hne⟩
      exact ⟨fun heq => hne (congrFun heq p), hmem⟩
  rw [herase_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_s :
      ∀ s ∈ S_box.filter (fun s => ∃ p : OffDiag n, s p ≠ 1),
        |(∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
          ∑ r ∈ R_box.filter (fun r => CompatRS r s),
            (∏ i : Fin n, ((r i).totient : ℝ)) *
              coupledDivSum W Z α (fun i => r i * rowProd s i) *
              coupledDivSum W Z α (fun j => r j * colProd s j)| ≤
        (∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * (M_F ^ 2 * S_1d ^ n) := by
    intro s _
    rw [abs_mul, Finset.abs_prod]
    have hmu_le1 : (∏ p : OffDiag n, |((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)|) ≤ 1 :=
      (finset_prod_le_prod' (fun _ _ => abs_nonneg _) (fun p _ => abs_moebius_le_one _)).trans_eq
        Finset.prod_const_one
    have hr_bound :
        |∑ r ∈ R_box.filter (fun r => CompatRS r s),
          (∏ i : Fin n, ((r i).totient : ℝ)) *
            coupledDivSum W Z α (fun i => r i * rowProd s i) *
            coupledDivSum W Z α (fun j => r j * colProd s j)| ≤
        (∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * (M_F ^ 2 * S_1d ^ n) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_r :
          ∀ r ∈ R_box.filter (fun r => CompatRS r s),
            |(∏ i : Fin n, ((r i).totient : ℝ)) *
              coupledDivSum W Z α (fun i => r i * rowProd s i) *
              coupledDivSum W Z α (fun j => r j * colProd s j)| ≤
            ((∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * M_F ^ 2) *
              ∏ i : Fin n, ((1 : ℝ) / (((r i).totient : ℝ))) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_box, hpw_s, hcop_rs⟩
        have hdivA := sum_selbergWeight_div_id (W := W) hZ y (fun i => r i * rowProd s i)
        have hdivB := sum_selbergWeight_div_id (W := W) hZ y (fun j => r j * colProd s j)
        change coupledDivSum W Z α (fun i => r i * rowProd s i) = _ at hdivA
        change coupledDivSum W Z α (fun j => r j * colProd s j) = _ at hdivB
        rw [hdivA, hdivB]
        by_cases hA : (fun i => r i * rowProd s i) ∈ coupledSimplex n W Z <;>
          by_cases hB : (fun j => r j * colProd s j) ∈ coupledSimplex n W Z
        · simp only [hA, hB, ↓reduceIte]
          have htotA : (∏ i : Fin n, (((r i * rowProd s i).totient : ℝ))) =
              (∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ) := by
            have h1 : ∀ i : Fin n, ((r i * rowProd s i).totient : ℝ) =
                ((r i).totient : ℝ) * ((rowProd s i).totient : ℝ) := by
              intro i
              have hc : Nat.Coprime (r i) (rowProd s i) :=
                Nat.Coprime.prod_right (fun p _ => hcop_rs i p)
              rw [Nat.totient_mul hc, Nat.cast_mul]
            rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib,
              totient_prod_rowProd_eq hpw_s]
          have htotB : (∏ j : Fin n, (((r j * colProd s j).totient : ℝ))) =
              (∏ j : Fin n, ((r j).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ) := by
            have h1 : ∀ j : Fin n, ((r j * colProd s j).totient : ℝ) =
                ((r j).totient : ℝ) * ((colProd s j).totient : ℝ) := by
              intro j
              have hc : Nat.Coprime (r j) (colProd s j) :=
                Nat.Coprime.prod_right (fun p _ => hcop_rs j p)
              rw [Nat.totient_mul hc, Nat.cast_mul]
            rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib,
              totient_prod_colProd_eq hpw_s]
          rw [htotA, htotB]
          have hr_pos : (0 : ℝ) < ∏ i : Fin n, ((r i).totient : ℝ) := by
            rw [Fintype.mem_piFinset] at hr_box
            exact Finset.prod_pos (fun i _ => by
              exact_mod_cast Nat.totient_pos.mpr (mem_sqFreeCoprimeIcc.mp (hr_box i)).1)
          have hs_nn : (0 : ℝ) ≤ ∏ p : OffDiag n, ((s p).totient : ℝ) :=
            Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
          rw [abs_mul, abs_mul, abs_of_pos hr_pos, abs_div, abs_div,
            abs_of_nonneg (mul_nonneg hr_pos.le hs_nn)]
          have hnumA : |((∏ i : Fin n,
              ((ArithmeticFunction.moebius (r i * rowProd s i) : ℤ) : ℝ)) *
              y (fun i => r i * rowProd s i))| ≤ M_F := by
            rw [abs_mul, Finset.abs_prod]
            have hm1 : (∏ i : Fin n,
                |((ArithmeticFunction.moebius (r i * rowProd s i) : ℤ) : ℝ)|) ≤ 1 :=
              (finset_prod_le_prod' (fun _ _ => abs_nonneg _)
                (fun _ _ => abs_moebius_le_one _)).trans_eq Finset.prod_const_one
            calc (∏ i : Fin n, |((ArithmeticFunction.moebius (r i * rowProd s i) : ℤ) : ℝ)|) *
                  |y (fun i => r i * rowProd s i)|
                ≤ 1 * M_F := mul_le_mul hm1 (hy _ hA) (abs_nonneg _) zero_le_one
              _ = M_F := one_mul _
          have hnumB : |((∏ j : Fin n,
              ((ArithmeticFunction.moebius (r j * colProd s j) : ℤ) : ℝ)) *
              y (fun j => r j * colProd s j))| ≤ M_F := by
            rw [abs_mul, Finset.abs_prod]
            have hm1 : (∏ j : Fin n,
                |((ArithmeticFunction.moebius (r j * colProd s j) : ℤ) : ℝ)|) ≤ 1 :=
              (finset_prod_le_prod' (fun _ _ => abs_nonneg _)
                (fun _ _ => abs_moebius_le_one _)).trans_eq Finset.prod_const_one
            calc (∏ j : Fin n, |((ArithmeticFunction.moebius (r j * colProd s j) : ℤ) : ℝ)|) *
                  |y (fun j => r j * colProd s j)|
                ≤ 1 * M_F := mul_le_mul hm1 (hy _ hB) (abs_nonneg _) zero_le_one
              _ = M_F := one_mul _
          have hden_eq :
              (∏ i : Fin n, ((r i).totient : ℝ)) *
                (M_F / ((∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ))) *
                (M_F / ((∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ))) =
              ((∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * M_F ^ 2) *
                ∏ i : Fin n, ((1 : ℝ) / (((r i).totient : ℝ))) := by
            rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow,
              Finset.prod_div_distrib, Finset.prod_const_one]
            field_simp [hr_pos.ne']
          rw [← hden_eq]
          have hstep1 :
              |((∏ i : Fin n, ((ArithmeticFunction.moebius (r i * rowProd s i) : ℤ) : ℝ)) *
                y (fun i => r i * rowProd s i))| /
                ((∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ)) ≤
              M_F / ((∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ)) :=
            div_le_div_of_nonneg_right hnumA (mul_nonneg hr_pos.le hs_nn)
          have hstep2 :
              |((∏ j : Fin n, ((ArithmeticFunction.moebius (r j * colProd s j) : ℤ) : ℝ)) *
                y (fun j => r j * colProd s j))| /
                ((∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ)) ≤
              M_F / ((∏ i : Fin n, ((r i).totient : ℝ)) * ∏ p : OffDiag n, ((s p).totient : ℝ)) :=
            div_le_div_of_nonneg_right hnumB (mul_nonneg hr_pos.le hs_nn)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hstep1 hr_pos.le) hstep2
            (div_nonneg (abs_nonneg _) (mul_nonneg hr_pos.le hs_nn))
            (mul_nonneg hr_pos.le (div_nonneg hMF (mul_nonneg hr_pos.le hs_nn)))
        · simp only [hB, ↓reduceIte, mul_zero, abs_zero]
          exact mul_nonneg
            (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (sq_nonneg _))
            (Finset.prod_nonneg (fun _ _ => by positivity))
        · simp only [hA, ↓reduceIte, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg
            (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (sq_nonneg _))
            (Finset.prod_nonneg (fun _ _ => by positivity))
        · simp only [hA, ↓reduceIte, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg
            (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (sq_nonneg _))
            (Finset.prod_nonneg (fun _ _ => by positivity))
      calc (∑ r ∈ R_box.filter (fun r => CompatRS r s),
              |(∏ i : Fin n, ((r i).totient : ℝ)) *
                coupledDivSum W Z α (fun i => r i * rowProd s i) *
                coupledDivSum W Z α (fun j => r j * colProd s j)|)
          ≤ ((∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * M_F ^ 2) *
              ∑ r ∈ R_box, ∏ i : Fin n, ((1 : ℝ) / (((r i).totient : ℝ))) := by
            refine (Finset.sum_le_sum hper_r).trans ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))
              (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (sq_nonneg _))
        _ = (∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * (M_F ^ 2 * S_1d ^ n) := by
            rw [← Finset.prod_univ_sum (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)
              (fun _ t => (1 : ℝ) / (t.totient : ℝ))]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            dsimp [S_1d]
            ring
    calc (∏ p : OffDiag n, |((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)|) *
          |∑ r ∈ R_box.filter (fun r => CompatRS r s),
            (∏ i : Fin n, ((r i).totient : ℝ)) *
              coupledDivSum W Z α (fun i => r i * rowProd s i) *
              coupledDivSum W Z α (fun j => r j * colProd s j)|
        ≤ 1 * ((∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) *
            (M_F ^ 2 * S_1d ^ n)) :=
          mul_le_mul hmu_le1 hr_bound (abs_nonneg _) zero_le_one
      _ = (∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * (M_F ^ 2 * S_1d ^ n) :=
          one_mul _
  calc (∑ s ∈ S_box.filter (fun s => ∃ p : OffDiag n, s p ≠ 1),
          |(∏ p : OffDiag n, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
            ∑ r ∈ R_box.filter (fun r => CompatRS r s),
              (∏ i : Fin n, ((r i).totient : ℝ)) *
                coupledDivSum W Z α (fun i => r i * rowProd s i) *
                coupledDivSum W Z α (fun j => r j * colProd s j)|)
      ≤ (∑ s ∈ S_box.filter (fun s => ∃ p : OffDiag n, s p ≠ 1),
          ∏ p : OffDiag n, ((1 : ℝ) / (((s p).totient : ℝ) ^ 2))) * (M_F ^ 2 * S_1d ^ n) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hper_s
    _ ≤ ((4 * (Fintype.card (OffDiag n) : ℝ)) / (w₀ : ℝ)) * (M_F ^ 2 * S_1d ^ n) := by
        have hw₀_card : 4 * Fintype.card (OffDiag n) ≤ w₀ :=
          le_trans (Nat.mul_le_mul_left 4 (card_offDiag_le n)) hw₀_n
        have htail := sum_tuple_inv_totient_sq_ne_one_le (ι := OffDiag n)
          hw₀2 hw₀_card hW_wheel ⌊Z⌋₊
        exact mul_le_mul_of_nonneg_right htail
          (mul_nonneg (sq_nonneg _)
            (pow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) n))
    _ ≤ ((4 * (n : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ n := by
        have hc : (Fintype.card (OffDiag n) : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast card_offDiag_le n
        have hdiv : (4 * (Fintype.card (OffDiag n) : ℝ)) / (w₀ : ℝ) ≤
            (4 * (n : ℝ) ^ 2) / (w₀ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg w₀)
        calc ((4 * (Fintype.card (OffDiag n) : ℝ)) / (w₀ : ℝ)) * (M_F ^ 2 * S_1d ^ n)
            ≤ ((4 * (n : ℝ) ^ 2) / (w₀ : ℝ)) * (M_F ^ 2 * S_1d ^ n) :=
              mul_le_mul_of_nonneg_right hdiv
                (mul_nonneg (sq_nonneg _)
                  (pow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) n))
          _ = ((4 * (n : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ n := by ring

/-! ### `S₂^{(m)}` Helpers: Pointwise Lower Bound and Weighted Sum Bounds for `phi2` -/

private lemma phi2_mul_sq_div_totient_pow_four_ge {W w₀ : ℕ} (hw₀3 : 3 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {v N : ℕ} (hv : v ∈ sqFreeCoprimeIcc W N) :
    (1 : ℝ) / (v.totient : ℝ) ≤ phi2 v * ((v : ℝ) ^ 2) / ((v.totient : ℝ) ^ 4) := by
  rcases mem_sqFreeCoprimeIcc.mp hv with ⟨hv1, _, hsq, hcopW⟩
  have hv_eq : ∏ p ∈ v.primeFactors, p = v := Nat.prod_primeFactors_of_squarefree hsq
  have htot_eq : (v.totient : ℝ) = ∏ p ∈ v.primeFactors, (p.totient : ℝ) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
  have hv_cast : (v : ℝ) = ∏ p ∈ v.primeFactors, (p : ℝ) := (congrArg (Nat.cast (R := ℝ)) hv_eq.symm).trans (Nat.cast_prod _ _)
  unfold phi2
  rw [hv_cast, htot_eq]
  have hlhs : (1 : ℝ) / ∏ p ∈ v.primeFactors, (p.totient : ℝ) =
      ∏ p ∈ v.primeFactors, ((1 : ℝ) / (p.totient : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have hrhs : ((∏ p ∈ v.primeFactors, ((p : ℝ) - 2)) *
        (∏ p ∈ v.primeFactors, (p : ℝ)) ^ 2) /
        (∏ p ∈ v.primeFactors, (p.totient : ℝ)) ^ 4 =
      ∏ p ∈ v.primeFactors, ((((p : ℝ) - 2) * (p : ℝ) ^ 2) / ((p.totient : ℝ) ^ 4)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow]
  rw [hlhs, hrhs]
  refine finset_prod_le_prod' (fun _ _ => by positivity) (fun p hp => ?_)
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_gt : w₀ < p := by
    by_contra hle; push Not at hle
    exact hp_pr.not_dvd_one
      (hcopW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_wheel p hp_pr hle))
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by
    have : 4 ≤ p := by omega
    exact_mod_cast this
  rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ hp1_pos (pow_pos hp1_pos 4)]
  have hpoly : ((p : ℝ) - 1) ^ 4 ≤ (((p : ℝ) - 2) * (p : ℝ) ^ 2) * ((p : ℝ) - 1) := by
    nlinarith [sq_nonneg ((p : ℝ) - 2)]
  linarith [hpoly]

private lemma sum_sqFreeCoprimeIcc_sq_div_totient_pow_four_le_exp {W w₀ : ℕ} (hw₀4 : 4 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) ≤
      Real.exp (4 / (w₀ : ℝ)) := by
  classical
  let P : Finset ℕ := (Finset.Icc (w₀ + 1) N).filter Nat.Prime
  have hsub :
      (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) ≤
        ∑ T ∈ P.powerset, ∏ p ∈ T, (2 / ((p.totient : ℝ) ^ 2)) := by
    have hterm : ∀ a ∈ sqFreeCoprimeIcc W N,
        ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4) ≤
          ∏ p ∈ a.primeFactors, (2 / ((p.totient : ℝ) ^ 2)) := by
      intro a ha
      rcases mem_sqFreeCoprimeIcc.mp ha with ⟨_, _, hsq, hcopW⟩
      have ha_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
      have htot_eq : (a.totient : ℝ) = ∏ p ∈ a.primeFactors, (p.totient : ℝ) := by
        rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
      have ha_cast : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) :=
        (congrArg (Nat.cast (R := ℝ)) ha_eq.symm).trans (Nat.cast_prod _ _)
      rw [ha_cast, htot_eq, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine finset_prod_le_prod' (fun _ _ => by positivity) (fun p hp => ?_)
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_gt : w₀ < p := by
        by_contra hle; push Not at hle
        exact hp_pr.not_dvd_one
          (hcopW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_wheel p hp_pr hle))
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by
        have : 5 ≤ p := by omega
        exact_mod_cast this
      rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ (pow_pos hp1_pos 4) (pow_pos hp1_pos 2)]
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    refine (Finset.sum_le_sum hterm).trans ?_
    have hinj : Set.InjOn (fun a : ℕ => a.primeFactors) ↑(sqFreeCoprimeIcc W N) := by
      intro a₁ ha₁ a₂ ha₂ hpf
      dsimp only at hpf
      have hsq1 := (mem_sqFreeCoprimeIcc.mp (Finset.mem_coe.mp ha₁)).2.2.1
      have hsq2 := (mem_sqFreeCoprimeIcc.mp (Finset.mem_coe.mp ha₂)).2.2.1
      rw [← Nat.prod_primeFactors_of_squarefree hsq1,
        ← Nat.prod_primeFactors_of_squarefree hsq2, hpf]
    rw [← Finset.sum_image
      (f := fun T : Finset ℕ => ∏ p ∈ T, (2 / ((p.totient : ℝ) ^ 2))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨a, ha, rfl⟩
    rcases mem_sqFreeCoprimeIcc.mp ha with ⟨ha1, haN, _, hcopW⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_gt : w₀ < p := by
      by_contra hle; push Not at hle
      exact hp_pr.not_dvd_one (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (hW_wheel p hp_pr hle))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
      le_trans (Nat.le_of_dvd ha1 hp_dvd) haN⟩, hp_pr⟩
  calc (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4))
      ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, (2 / ((p.totient : ℝ) ^ 2)) := hsub
    _ = ∏ p ∈ P, (1 + 2 / ((p.totient : ℝ) ^ 2)) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp (2 / ((p.totient : ℝ) ^ 2)) :=
        finset_prod_le_prod' (fun _ _ => by positivity)
          (fun p _ => by linarith [Real.add_one_le_exp (2 / ((p.totient : ℝ) ^ 2))])
    _ = Real.exp (∑ p ∈ P, (2 / ((p.totient : ℝ) ^ 2))) := (Real.exp_sum P _).symm
    _ ≤ Real.exp (4 / (w₀ : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h2 : (∑ p ∈ P, (2 / ((p.totient : ℝ) ^ 2))) =
            2 * ∑ p ∈ P, ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h2]
        have hp_le : (∑ p ∈ P, ((1 : ℝ) / ((p.totient : ℝ) ^ 2))) ≤ 2 / (w₀ : ℝ) := by
          simpa only [P] using sum_primes_gt_inv_totient_sq_le (by omega : 2 ≤ w₀) N
        calc 2 * ∑ p ∈ P, ((1 : ℝ) / ((p.totient : ℝ) ^ 2))
            ≤ 2 * (2 / (w₀ : ℝ)) := mul_le_mul_of_nonneg_left hp_le (by norm_num)
          _ = 4 / (w₀ : ℝ) := by ring

private lemma sum_tuple_sq_div_totient_pow_four_ne_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W w₀ : ℕ}
    (hw₀4 : 4 ≤ w₀) (hw₀_card : 8 * Fintype.card ι ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ s ∈ (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N)).filter
        (fun s => ∃ i : ι, s i ≠ 1),
      ∏ i : ι, (((s i : ℝ) ^ 2) / (((s i).totient : ℝ) ^ 4))) ≤
      (8 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have hemp : sqFreeCoprimeIcc W 0 = ∅ := by
      ext r; simp only [mem_sqFreeCoprimeIcc, Finset.notMem_empty, iff_false]; omega
    rcases isEmpty_or_nonempty ι with _ | _
    · have hf : ((Fintype.piFinset (fun _ : ι => (∅ : Finset ℕ))).filter
          (fun s : ι → ℕ => ∃ i : ι, s i ≠ 1)) = ∅ := by
        ext s; simp [IsEmpty.exists_iff]
      rw [hemp, hf, Finset.sum_empty]; positivity
    · have hpi_emp : Fintype.piFinset (fun _ : ι => (∅ : Finset ℕ)) = ∅ := by
        ext s; simp
      rw [hemp, hpi_emp, Finset.filter_empty, Finset.sum_empty]; positivity
  · let s₁ : ι → ℕ := fun _ => 1
    have hs₁_mem : s₁ ∈ Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N) :=
      Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hN1)
    have hfilter_eq :
        (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N)).filter
          (fun s => ∃ i : ι, s i ≠ 1) =
        (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N)).erase s₁ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hmem, i, hne⟩; exact ⟨fun heq => hne (congrFun heq i), hmem⟩
      · rintro ⟨hne, hmem⟩
        refine ⟨hmem, ?_⟩
        by_contra hall; push Not at hall; exact hne (funext hall)
    rw [hfilter_eq]
    have hadd := Finset.add_sum_erase
      (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N))
      (fun s : ι → ℕ => ∏ i : ι, (((s i : ℝ) ^ 2) / (((s i).totient : ℝ) ^ 4))) hs₁_mem
    have hs₁_val : (∏ i : ι, (((s₁ i : ℝ) ^ 2) / (((s₁ i).totient : ℝ) ^ 4))) = 1 := by
      simp [s₁]
    rw [hs₁_val] at hadd
    have htotal :
        (∑ s ∈ Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N),
          ∏ i : ι, (((s i : ℝ) ^ 2) / (((s i).totient : ℝ) ^ 4))) ≤
        Real.exp ((4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ)) := by
      rw [← Finset.prod_univ_sum (fun _ : ι => sqFreeCoprimeIcc W N)
        (fun _ a => ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4))]
      simp only [Finset.prod_const, Finset.card_univ]
      calc (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) ^ Fintype.card ι
          ≤ (Real.exp (4 / (w₀ : ℝ))) ^ Fintype.card ι :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
              (sum_sqFreeCoprimeIcc_sq_div_totient_pow_four_le_exp hw₀4 hW_wheel N) _
        _ = Real.exp ((Fintype.card ι : ℝ) * (4 / (w₀ : ℝ))) :=
            (Real.exp_nat_mul (4 / (w₀ : ℝ)) (Fintype.card ι)).symm
        _ = Real.exp ((4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ)) := by ring_nf
    have hx0 : 0 ≤ (4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) := by positivity
    have hx_half : (4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hcard_le : (8 : ℝ) * (Fintype.card ι : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀_card
      linarith
    have hexp_bound := exp_sub_one_le_two_mul hx0 hx_half
    have h8 : 2 * ((4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ)) =
        (8 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) := by ring
    linarith

private lemma sum_sqFreeCoprimeIcc_phi2_mul_sq_div_totient_pow_four_le
    {W w₀ : ℕ} (hw₀8 : 8 ≤ w₀) (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ v ∈ sqFreeCoprimeIcc W N, phi2 v * ((v : ℝ) ^ 2) / ((v.totient : ℝ) ^ 4)) ≤
      2 * ∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ) := by
  classical
  -- Pointwise for `v ∈ sqFreeCoprimeIcc W N`, `phi2 v * v^2 / φ(v)^4 ≤ ∑_{a ∈ v.divisors} (a^2 / φ(a)^4) * (1 / φ(v / a))`.
  have hpt : ∀ v ∈ sqFreeCoprimeIcc W N,
      phi2 v * ((v : ℝ) ^ 2) / ((v.totient : ℝ) ^ 4) ≤
        ∑ a ∈ v.divisors,
          (((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) * ((1 : ℝ) / (((v / a).totient : ℝ))) := by
    intro v hv
    rcases mem_sqFreeCoprimeIcc.mp hv with ⟨_, _, hsq, hcopW⟩
    have hv0 : v ≠ 0 := hsq.ne_zero
    have hv_eq : ∏ p ∈ v.primeFactors, p = v := Nat.prod_primeFactors_of_squarefree hsq
    have htot_eq : (v.totient : ℝ) = ∏ p ∈ v.primeFactors, (p.totient : ℝ) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
    have hv_cast : (v : ℝ) = ∏ p ∈ v.primeFactors, (p : ℝ) := (congrArg (Nat.cast (R := ℝ)) hv_eq.symm).trans (Nat.cast_prod _ _)
    unfold phi2
    rw [hv_cast, htot_eq, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    have hp_le : ∀ p ∈ v.primeFactors,
        (((p : ℝ) - 2) * (p : ℝ) ^ 2) / ((p.totient : ℝ) ^ 4) ≤
          (1 : ℝ) / (p.totient : ℝ) + ((p : ℝ) ^ 2) / ((p.totient : ℝ) ^ 4) := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_gt : w₀ < p := by
        by_contra hle; push Not at hle
        exact hp_pr.not_dvd_one
          (hcopW.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hW_wheel p hp_pr hle))
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by
        have : 5 ≤ p := by omega
        exact_mod_cast this
      rw [Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) + ((p : ℝ) ^ 2) / (((p : ℝ) - 1) ^ 4) =
          (((p : ℝ) - 1) ^ 3 + (p : ℝ) ^ 2) / (((p : ℝ) - 1) ^ 4) := by
        field_simp [hp1_pos.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp1_pos.le 4)
      have hdiff : (((p : ℝ) - 1) ^ 3 + (p : ℝ) ^ 2) - (((p : ℝ) - 2) * (p : ℝ) ^ 2) =
          3 * (p : ℝ) - 1 := by ring
      linarith
    refine (finset_prod_le_prod'
      (fun p hp => by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4))
      hp_le).trans_eq ?_
    -- Expand `∏_{p ∈ v.primeFactors} (1 / φ(p) + p^2 / φ(p)^4)` over `a ∈ v.divisors`.
    have hpow_expand :
        (∏ p ∈ v.primeFactors, ((1 : ℝ) / (p.totient : ℝ) + ((p : ℝ) ^ 2) / ((p.totient : ℝ) ^ 4))) =
        (1 / ∏ p ∈ v.primeFactors, (p.totient : ℝ)) *
          ∏ p ∈ v.primeFactors, (1 + ((p : ℝ) ^ 2) / ((p.totient : ℝ) ^ 3)) := by
      have h1 : (1 : ℝ) / ∏ p ∈ v.primeFactors, (p.totient : ℝ) =
          ∏ p ∈ v.primeFactors, ((1 : ℝ) / (p.totient : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp_pos : (0 : ℝ) < (p.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      field_simp [hp_pos.ne']
    rw [hpow_expand, Finset.prod_one_add v.primeFactors, Finset.mul_sum]
    refine Finset.sum_bij (fun (T : Finset ℕ) _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine Nat.mem_divisors.mpr ⟨?_, hv0⟩
      rw [← hv_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hT
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_powerset] at hT₁ hT₂
      have hpr1 : ∀ p ∈ T₁, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hT₁ hp)
      have hpr2 : ∀ p ∈ T₂, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hT₂ hp)
      have hpf : ∀ (T : Finset ℕ), (∀ p ∈ T, Nat.Prime p) → (∏ p ∈ T, p).primeFactors = T := by
        intro T hpr
        ext q
        have hne0 : (∏ p ∈ T, p) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun p hp => (hpr p hp).ne_zero)
        simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hq, hd⟩
          obtain ⟨p, hpT, hqp⟩ := hq.prime.exists_mem_finset_dvd hd
          exact ((hpr p hpT).dvd_iff_eq hq.ne_one |>.mp hqp) ▸ hpT
        · intro hqT; exact ⟨hpr q hqT, Finset.dvd_prod_of_mem _ hqT⟩
      rw [← hpf T₁ hpr1, ← hpf T₂ hpr2]
      exact congrArg Nat.primeFactors heq
    · intro a ha
      have had : a ∣ v := Nat.dvd_of_mem_divisors ha
      have hsq_a : Squarefree a := hsq.squarefree_of_dvd had
      exact ⟨a.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono had hv0),
        Nat.prod_primeFactors_of_squarefree hsq_a⟩
    · intro T hT
      rw [Finset.mem_powerset] at hT
      let a : ℕ := ∏ p ∈ T, p
      have hprT : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
      have had : a ∣ v := by
        rw [← hv_eq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hT
      have hmul : a * (v / a) = v := Nat.mul_div_cancel' had
      have hcop_av : Nat.Coprime a (v / a) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
      have htot_a : (a.totient : ℝ) = ∏ p ∈ T, (p.totient : ℝ) := by
        dsimp [a]
        rw [totient_prod_of_pairwise_coprime (fun p hp q hq hpq =>
          (hprT p hp).coprime_iff_not_dvd.mpr (fun hd =>
            hpq (((hprT q hq).dvd_iff_eq (hprT p hp).ne_one).mp hd).symm)), Nat.cast_prod]
      have htot_split : (∏ p ∈ v.primeFactors, (p.totient : ℝ)) =
          (a.totient : ℝ) * ((v / a).totient : ℝ) := by
        rw [← htot_eq]
        conv_lhs => rw [← hmul]
        rw [Nat.totient_mul hcop_av, Nat.cast_mul]
      have ha_cast : (a : ℝ) = ∏ p ∈ T, (p : ℝ) := Nat.cast_prod _ _
      have ha_tot_pos : (0 : ℝ) < (a.totient : ℝ) :=
        htot_a ▸ Finset.prod_pos (fun p hp => by exact_mod_cast Nat.totient_pos.mpr (hprT p hp).pos)
      have hqa_tot_pos : (0 : ℝ) < ((v / a).totient : ℝ) := by
        have hqa_dvd : (v / a) ∣ v := ⟨a, by rw [mul_comm, hmul]⟩
        exact_mod_cast Nat.totient_pos.mpr
          (Nat.pos_of_dvd_of_pos hqa_dvd (Nat.pos_of_ne_zero hv0))
      change (1 / ∏ p ∈ v.primeFactors, (p.totient : ℝ)) *
          (∏ p ∈ T, (((p : ℝ) ^ 2) / ((p.totient : ℝ) ^ 3))) =
        (((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) * (1 / ((v / a).totient : ℝ))
      rw [htot_split, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_pow,
        ← ha_cast, ← htot_a]
      field_simp [ha_tot_pos.ne', hqa_tot_pos.ne']
  -- Sum over `v ∈ sqFreeCoprimeIcc W N` and factor into `(a, b = v / a)`.
  refine (Finset.sum_le_sum hpt).trans ?_
  have hdouble :
      (∑ v ∈ sqFreeCoprimeIcc W N,
        ∑ a ∈ v.divisors,
          (((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) * ((1 : ℝ) / (((v / a).totient : ℝ)))) ≤
      (∑ a ∈ sqFreeCoprimeIcc W N, ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) *
        (∑ b ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (b.totient : ℝ)) := by
    rw [Finset.sum_mul]
    have hrewrite_v : ∀ v ∈ sqFreeCoprimeIcc W N,
        (∑ a ∈ v.divisors,
          (((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) * ((1 : ℝ) / (((v / a).totient : ℝ)))) =
        ∑ a ∈ sqFreeCoprimeIcc W N,
          if a ∣ v then
            (((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4)) * ((1 : ℝ) / (((v / a).totient : ℝ)))
          else 0 := by
      intro v hv
      rcases mem_sqFreeCoprimeIcc.mp hv with ⟨hv1, hvN, hsq_v, hcop_v⟩
      rw [← Finset.sum_filter]
      have hset : v.divisors = (sqFreeCoprimeIcc W N).filter (· ∣ v) := by
        ext a
        simp only [Nat.mem_divisors, Finset.mem_filter, mem_sqFreeCoprimeIcc]
        exact ⟨fun ⟨had, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos had hv1,
          le_trans (Nat.le_of_dvd hv1 had) hvN, hsq_v.squarefree_of_dvd had,
          hcop_v.coprime_dvd_left had⟩, had⟩, fun ⟨_, had⟩ => ⟨had, by omega⟩⟩
      rw [hset]
    rw [Finset.sum_congr rfl hrewrite_v, Finset.sum_comm]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha1 : 1 ≤ a := (mem_sqFreeCoprimeIcc.mp ha).1
    have hinj_q : Set.InjOn (fun v : ℕ => v / a) ↑((sqFreeCoprimeIcc W N).filter (a ∣ ·)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
      have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    rw [← Finset.sum_image (f := fun b : ℕ => (1 : ℝ) / (b.totient : ℝ)) hinj_q]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rcases Finset.mem_filter.mp hv with ⟨hv_mem, had⟩
    rcases mem_sqFreeCoprimeIcc.mp hv_mem with ⟨hv1, hvN, hsq_v, hcop_v⟩
    have hmul : a * (v / a) = v := Nat.mul_div_cancel' had
    have hdiv : (v / a) ∣ v := ⟨a, by rw [mul_comm, hmul]⟩
    rw [mem_sqFreeCoprimeIcc]
    exact ⟨Nat.pos_of_dvd_of_pos hdiv hv1, le_trans (Nat.div_le_self _ _) hvN,
      hsq_v.squarefree_of_dvd hdiv, hcop_v.coprime_dvd_left hdiv⟩
  refine hdouble.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => by positivity))
  have hexp := sum_sqFreeCoprimeIcc_sq_div_totient_pow_four_le_exp (by omega : 4 ≤ w₀) hW_wheel N
  have h4w : 4 / (w₀ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (8 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀8
    linarith
  have hexp2 : Real.exp (4 / (w₀ : ℝ)) ≤ 2 := by
    have h1 := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 4 / (w₀ : ℝ)) h4w
    linarith
  exact hexp.trans hexp2

/-- **`S₂^{(m)}` Quadratic Form Diagonalization Lower Bound**:
Lower-bounds the `1 / φ(lcm)` Selberg quadratic form on `{d_m = 1, e_m = 1}` by the coupled
squared marginal-fiber sum minus an explicit `O_k(1 / w₀) * M_F^2 * S_{1d}^{k + 2}` error. -/
theorem selberg_S2_quadratic_lower_bound {k W w₀ : ℕ}
    (hw₀8 : 8 ≤ w₀) (hw₀_k : 8 * (k * k + k) ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W)
    {Z : ℝ} (hZ : 1 ≤ Z) {y : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hy : ∀ u ∈ coupledSimplex (k + 1) W Z, |y u| ≤ M_F) (m : Fin (k + 1)) :
    (∑ v ∈ coupledSimplex k W Z,
      (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
        (coupledFiberSum W Z y m v) ^ 2) -
      ((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 *
        (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (k + 2)) ≤
    (∑ d' ∈ coupledSimplex k W Z,
      ∑ e' ∈ coupledSimplex k W Z,
        open Classical in
        if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
          (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) /
            ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
        else 0) := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  have hw₀2 : 2 ≤ w₀ := by omega
  have hw₀3 : 3 ≤ w₀ := by omega
  have hw₀4 : 4 ≤ w₀ := by omega
  have hw₀_4k : 4 * k ≤ w₀ := by omega
  let S_1d : ℝ := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  let α : (Fin k → ℕ) → ℝ := fun d' =>
    selbergWeight W Z y (m.insertNth 1 d') / ∏ j : Fin k, ((d' j).totient : ℝ)
  have hdiv_eq_eta : ∀ u' : Fin k → ℕ, coupledDivSum W Z α u' = etaWeight W Z y m u' :=
    fun _ => rfl
  -- Apply `coupled_offDiag_bilinear_eq` with `w = phi2`.
  have hrhs_eq :
      (∑ d' ∈ coupledSimplex k W Z,
        ∑ e' ∈ coupledSimplex k W Z,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) /
              ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
          else 0) =
      ∑ d' ∈ coupledSimplex k W Z,
        ∑ e' ∈ coupledSimplex k W Z,
          if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
            α d' * α e' * ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j)
          else 0 := by
    refine Finset.sum_congr rfl (fun d' hd' => Finset.sum_congr rfl (fun e' he' => ?_))
    rcases (mem_coupledSimplex hZ0).mp hd' with ⟨hd'_c, _, _⟩
    rcases (mem_coupledSimplex hZ0).mp he' with ⟨he'_c, _, _⟩
    split_ifs with hcop
    · dsimp [α]
      have hlcm :
          (1 : ℝ) / (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)) =
          (1 / ((∏ j : Fin k, ((d' j).totient : ℝ)) * (∏ j : Fin k, ((e' j).totient : ℝ)))) *
            ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) := by
        calc (1 : ℝ) / (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ))
            = ∏ j : Fin k, ((1 : ℝ) / ((Nat.lcm (d' j) (e' j)).totient : ℝ)) := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one]
          _ = ∏ j : Fin k, ((1 / (((d' j).totient : ℝ) * ((e' j).totient : ℝ))) *
                ∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) :=
                Finset.prod_congr rfl (fun j _ =>
                  inv_totient_lcm_eq_sum_divisors_gcd_phi2 (hd'_c j).2.1 (he'_c j).2.1)
          _ = (∏ j : Fin k, (1 / (((d' j).totient : ℝ) * ((e' j).totient : ℝ)))) *
                ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) :=
                Finset.prod_mul_distrib
          _ = (1 / ((∏ j : Fin k, ((d' j).totient : ℝ)) * (∏ j : Fin k, ((e' j).totient : ℝ)))) *
                ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) := by
                rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib]
      calc (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) /
              (∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ))
          = (selbergWeight W Z y (m.insertNth 1 d') * selbergWeight W Z y (m.insertNth 1 e')) *
              ((1 : ℝ) / ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)) :=
                (mul_one_div _ _).symm
        _ = (selbergWeight W Z y (m.insertNth 1 d') / ∏ j : Fin k, ((d' j).totient : ℝ)) *
              (selbergWeight W Z y (m.insertNth 1 e') / ∏ j : Fin k, ((e' j).totient : ℝ)) *
              ∏ j : Fin k, (∑ v_j ∈ (Nat.gcd (d' j) (e' j)).divisors, phi2 v_j) := by
            rw [hlcm]; ring
    · rfl
  rw [hrhs_eq, coupled_offDiag_bilinear_eq hZ α phi2]
  simp_rw [hdiv_eq_eta]
  let S_box := Fintype.piFinset (fun _ : OffDiag k => sqFreeCoprimeIcc W ⌊Z⌋₊)
  let V_box := Fintype.piFinset (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z⌋₊)
  let s₁ : OffDiag k → ℕ := fun _ => 1
  have hZ_fl1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
  have hs₁_mem : s₁ ∈ S_box :=
    Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hZ_fl1)
  rw [← Finset.add_sum_erase S_box _ hs₁_mem]
  have hphi2_nonneg : ∀ a ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, 0 ≤ phi2 a := by
    intro a _
    unfold phi2
    refine Finset.prod_nonneg (fun p hp => ?_)
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hphi2_sum_le :
      (∑ v ∈ V_box, ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4))) ≤
        (2 * S_1d) ^ k := by
    rw [← Finset.prod_univ_sum (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z⌋₊)
      (fun _ a => phi2 a * ((a : ℝ) ^ 2) / ((a.totient : ℝ) ^ 4))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg (fun a ha =>
        div_nonneg (mul_nonneg (hphi2_nonneg a ha) (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)))
      (sum_sqFreeCoprimeIcc_phi2_mul_sq_div_totient_pow_four_le hw₀8 hW_wheel ⌊Z⌋₊) k
  -- Step 1: Lower-bound the `s = 1` term.
  have hs₁_lower :
      (∑ v ∈ coupledSimplex k W Z,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) *
          (coupledFiberSum W Z y m v) ^ 2) -
        (((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) ≤
      (∏ p : OffDiag k, ((ArithmeticFunction.moebius (s₁ p) : ℤ) : ℝ)) *
        ∑ v ∈ V_box.filter (fun v => CompatRS v s₁),
          (∏ j : Fin k, phi2 (v j)) *
            etaWeight W Z y m (fun j => v j * rowProd s₁ j) *
            etaWeight W Z y m (fun j => v j * colProd s₁ j) := by
    have hmu1 : (∏ p : OffDiag k, ((ArithmeticFunction.moebius (s₁ p) : ℤ) : ℝ)) = 1 := by
      simp [s₁]
    have hrow1 : ∀ j : Fin k, rowProd s₁ j = 1 := fun j => by simp [rowProd, s₁]
    have hcol1 : ∀ j : Fin k, colProd s₁ j = 1 := fun j => by simp [colProd, s₁]
    have hcompat1 : ∀ v : Fin k → ℕ, CompatRS v s₁ := fun _ =>
      ⟨fun _ _ _ => Nat.coprime_one_left _, fun _ _ => Nat.coprime_one_right _⟩
    rw [hmu1, one_mul, Finset.filter_true_of_mem (fun v _ => hcompat1 v)]
    have hrw_v : ∀ v ∈ V_box,
        (∏ j : Fin k, phi2 (v j)) *
          etaWeight W Z y m (fun j => v j * rowProd s₁ j) *
          etaWeight W Z y m (fun j => v j * colProd s₁ j) =
        if v ∈ coupledSimplex k W Z then
          (∏ j : Fin k, phi2 (v j)) * (etaWeight W Z y m v) ^ 2
        else 0 := by
      intro v _
      simp only [hrow1, hcol1, mul_one]
      split_ifs with hvm
      · ring
      · rw [(etaWeight_approx hw₀2 hw₀_4k hW_wheel hZ hMF hy m v).1 hvm]
        ring
    rw [Finset.sum_congr rfl hrw_v, ← Finset.sum_filter]
    have hset : V_box.filter (· ∈ coupledSimplex k W Z) = coupledSimplex k W Z := by
      ext v
      simp only [Finset.mem_filter, V_box]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, h⟩⟩
    rw [hset]
    -- Use `(A + E)^2 ≥ A^2 - 2 |A| |E|` pointwise on `v ∈ coupledSimplex k W Z`.
    have hpt_lower : ∀ v ∈ coupledSimplex k W Z,
        (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) * (coupledFiberSum W Z y m v) ^ 2 -
          ((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
            (∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4))) ≤
        (∏ j : Fin k, phi2 (v j)) * (etaWeight W Z y m v) ^ 2 := by
      intro v hv
      have hv_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      rw [Fintype.mem_piFinset] at hv_pi
      rcases (mem_coupledSimplex hZ0).mp hv with ⟨hv_c, _, _⟩
      let A_v : ℝ := (∏ j : Fin k,
        (((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) / (((v j).totient : ℝ) ^ 2)) *
        coupledFiberSum W Z y m v
      let E_v : ℝ := etaWeight W Z y m v - A_v
      have hsq_ge : A_v ^ 2 - 2 * |A_v| * |E_v| ≤ (etaWeight W Z y m v) ^ 2 := by
        have hid : (etaWeight W Z y m v) ^ 2 = A_v ^ 2 + 2 * (A_v * E_v) + E_v ^ 2 := by
          dsimp [E_v]; ring
        have habs : -( |A_v| * |E_v| ) ≤ A_v * E_v := by
          rw [← abs_mul]; exact neg_abs_le _
        nlinarith [sq_nonneg E_v]
      have hphi2_prod_nn : 0 ≤ ∏ j : Fin k, phi2 (v j) :=
        Finset.prod_nonneg (fun j _ => hphi2_nonneg (v j) (hv_pi j))
      have hA_sq :
          (∏ j : Fin k, ((1 : ℝ) / (((v j).totient : ℝ)))) * (coupledFiberSum W Z y m v) ^ 2 ≤
            (∏ j : Fin k, phi2 (v j)) * A_v ^ 2 := by
        dsimp [A_v]
        have hmu_sq :
            (∏ j : Fin k,
              ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
                (((v j).totient : ℝ) ^ 2))) ^ 2 =
            ∏ j : Fin k, (((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [div_pow, mul_pow, moebius_sq_of_squarefree (hv_c j).2.1, one_mul, ← pow_mul]
        have h1 : (∏ j : Fin k, phi2 (v j)) *
            ((∏ j : Fin k,
              ((((ArithmeticFunction.moebius (v j) : ℤ) : ℝ) * (v j : ℝ)) /
                (((v j).totient : ℝ) ^ 2))) *
              coupledFiberSum W Z y m v) ^ 2 =
            (∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4))) *
              (coupledFiberSum W Z y m v) ^ 2 := by
          rw [mul_pow, hmu_sq, ← mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl (fun j _ => by ring)
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact finset_prod_le_prod' (fun _ _ => by positivity)
          (fun j _ => phi2_mul_sq_div_totient_pow_four_ge hw₀3 hW_wheel (hv_pi j))
      have hAE_le :
          (∏ j : Fin k, phi2 (v j)) * (2 * |A_v| * |E_v|) ≤
            ((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
              (∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4))) := by
        have hA_abs : |A_v| ≤
            (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) * (M_F * S_1d) := by
          dsimp [A_v]
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul ?_ (abs_coupledFiberSum_le hZ hMF hy m hv) (abs_nonneg _)
            (Finset.prod_nonneg (fun _ _ => by positivity))
          refine finset_prod_le_prod' (fun _ _ => abs_nonneg _) (fun j _ => ?_)
          rw [abs_div, abs_mul, abs_of_nonneg (a := (v j : ℝ)) (Nat.cast_nonneg (v j)), abs_of_nonneg (a := ((v j).totient : ℝ) ^ 2) (sq_nonneg _)]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_moebius_le_one _)) (sq_nonneg _)
        have hE_abs : |E_v| ≤
            (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
              ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d) :=
          (etaWeight_approx hw₀2 hw₀_4k hW_wheel hZ hMF hy m v).2 hv
        have hprod_comb :
            (∏ j : Fin k, phi2 (v j)) *
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) =
            ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun j _ => by ring)
        have hmul_AE : 2 * |A_v| * |E_v| ≤
            2 * ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) * (M_F * S_1d)) *
              ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hA_abs (by norm_num))
            hE_abs (abs_nonneg _)
            (mul_nonneg (by norm_num)
              (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (mul_nonneg hMF hS_nn)))
        calc (∏ j : Fin k, phi2 (v j)) * (2 * |A_v| * |E_v|)
            ≤ (∏ j : Fin k, phi2 (v j)) *
                (2 * ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) * (M_F * S_1d)) *
                  ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                    ((4 * (k : ℝ)) / (w₀ : ℝ)) * (M_F * S_1d))) :=
              mul_le_mul_of_nonneg_left hmul_AE hphi2_prod_nn
          _ = ((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
                ((∏ j : Fin k, phi2 (v j)) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) := by ring
          _ = ((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
                (∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4))) := by
              rw [hprod_comb]
      have hstep := mul_le_mul_of_nonneg_left hsq_ge hphi2_prod_nn
      linarith
    have hsum_err_v :
        (∑ v ∈ coupledSimplex k W Z,
          ((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2 *
            (∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)))) ≤
        ((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
      rw [← Finset.mul_sum]
      have hsub_V : coupledSimplex k W Z ⊆ V_box := fun v hv =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have h1 :
          (∑ v ∈ coupledSimplex k W Z,
            ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4))) ≤
          (2 * S_1d) ^ k :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_V (fun v hv _ =>
          Finset.prod_nonneg (fun j _ =>
            div_nonneg (mul_nonneg (hphi2_nonneg (v j) ((Fintype.mem_piFinset.mp hv) j))
              (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)))).trans hphi2_sum_le
      calc (((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2) *
            (∑ v ∈ coupledSimplex k W Z,
              ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)))
          ≤ (((8 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ 2) * (2 * S_1d) ^ k :=
            mul_le_mul_of_nonneg_left h1
              (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
        _ = ((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
            rw [mul_pow, pow_add]; ring
    have hsum_pt := Finset.sum_le_sum hpt_lower
    rw [Finset.sum_sub_distrib] at hsum_pt
    linarith
  -- Step 2: Bound the `s ≠ 1` error terms in absolute value.
  have hs_ne1_upper :
      |∑ s ∈ S_box.erase s₁,
        (∏ p : OffDiag k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
        ∑ v ∈ V_box.filter (fun v => CompatRS v s),
          (∏ j : Fin k, phi2 (v j)) *
            etaWeight W Z y m (fun j => v j * rowProd s j) *
            etaWeight W Z y m (fun j => v j * colProd s j)| ≤
      (((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) := by
    have herase_eq : S_box.erase s₁ = S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hmem⟩
        refine ⟨hmem, ?_⟩
        by_contra hall; push Not at hall; exact hne (funext hall)
      · rintro ⟨hmem, p, hne⟩
        exact ⟨fun heq => hne (congrFun heq p), hmem⟩
    rw [herase_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_s :
        ∀ s ∈ S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1),
          |(∏ p : OffDiag k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
            ∑ v ∈ V_box.filter (fun v => CompatRS v s),
              (∏ j : Fin k, phi2 (v j)) *
                etaWeight W Z y m (fun j => v j * rowProd s j) *
                etaWeight W Z y m (fun j => v j * colProd s j)| ≤
          (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
      intro s _
      rw [abs_mul, Finset.abs_prod]
      have hmu_le1 : (∏ p : OffDiag k, |((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)|) ≤ 1 :=
        (finset_prod_le_prod' (fun _ _ => abs_nonneg _)
          (fun _ _ => abs_moebius_le_one _)).trans_eq Finset.prod_const_one
      have hv_bound :
          |∑ v ∈ V_box.filter (fun v => CompatRS v s),
            (∏ j : Fin k, phi2 (v j)) *
              etaWeight W Z y m (fun j => v j * rowProd s j) *
              etaWeight W Z y m (fun j => v j * colProd s j)| ≤
          (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_v :
            ∀ v ∈ V_box.filter (fun v => CompatRS v s),
              |(∏ j : Fin k, phi2 (v j)) *
                etaWeight W Z y m (fun j => v j * rowProd s j) *
                etaWeight W Z y m (fun j => v j * colProd s j)| ≤
              ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * S_1d ^ 2)) *
                ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hv_box, hpw_s, hcop_vs⟩
          have hv_pi := Fintype.mem_piFinset.mp hv_box
          have hphi_nn : 0 ≤ ∏ j : Fin k, phi2 (v j) :=
            Finset.prod_nonneg (fun j _ => hphi2_nonneg (v j) (hv_pi j))
          rw [abs_mul, abs_mul, abs_of_nonneg hphi_nn]
          have hetaA := abs_etaWeight_le hw₀2 hw₀_4k hW_wheel hZ hMF hy m
            (fun j => v j * rowProd s j)
          have hetaB := abs_etaWeight_le hw₀2 hw₀_4k hW_wheel hZ hMF hy m
            (fun j => v j * colProd s j)
          have hprodA :
              (∏ j : Fin k, ((((v j * rowProd s j : ℕ) : ℝ)) /
                ((((v j * rowProd s j).totient : ℝ) ^ 2)))) =
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) := by
            have h1 : ∀ j : Fin k,
                ((((v j * rowProd s j : ℕ) : ℝ)) / ((((v j * rowProd s j).totient : ℝ) ^ 2))) =
                ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) *
                  ((rowProd s j : ℝ) / (((rowProd s j).totient : ℝ) ^ 2)) := by
              intro j
              have hc : Nat.Coprime (v j) (rowProd s j) :=
                Nat.Coprime.prod_right (fun p _ => hcop_vs j p)
              rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]
              ring
            have hrow : (∏ j : Fin k, ((rowProd s j : ℝ) / (((rowProd s j).totient : ℝ) ^ 2))) =
                ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)) := by
              rw [Finset.prod_div_distrib, prod_rowProd_eq s, Finset.prod_pow,
                totient_prod_rowProd_eq hpw_s, ← Finset.prod_pow, ← Finset.prod_div_distrib]
            rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, hrow]
          have hprodB :
              (∏ j : Fin k, ((((v j * colProd s j : ℕ) : ℝ)) /
                ((((v j * colProd s j).totient : ℝ) ^ 2)))) =
              (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) := by
            have h1 : ∀ j : Fin k,
                ((((v j * colProd s j : ℕ) : ℝ)) / ((((v j * colProd s j).totient : ℝ) ^ 2))) =
                ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)) *
                  ((colProd s j : ℝ) / (((colProd s j).totient : ℝ) ^ 2)) := by
              intro j
              have hc : Nat.Coprime (v j) (colProd s j) :=
                Nat.Coprime.prod_right (fun p _ => hcop_vs j p)
              rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]
              ring
            have hcol : (∏ j : Fin k, ((colProd s j : ℝ) / (((colProd s j).totient : ℝ) ^ 2))) =
                ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)) := by
              rw [Finset.prod_div_distrib, prod_colProd_eq s, Finset.prod_pow,
                totient_prod_colProd_eq hpw_s, ← Finset.prod_pow, ← Finset.prod_div_distrib]
            rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, hcol]
          rw [hprodA] at hetaA
          rw [hprodB] at hetaB
          have hmul_AB :
              |etaWeight W Z y m (fun j => v j * rowProd s j)| *
                |etaWeight W Z y m (fun j => v j * colProd s j)| ≤
              (2 * M_F * S_1d *
                ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)))) *
              (2 * M_F * S_1d *
                ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                  ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)))) :=
            mul_le_mul hetaA hetaB (abs_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMF) hS_nn)
                (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
                  (Finset.prod_nonneg (fun _ _ => by positivity))))
          have hcomb_v :
              (∏ j : Fin k, phi2 (v j)) *
                (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) =
              ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun _ _ => by ring)
          have hcomb_s :
              (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) *
                (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) =
              ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun _ _ => by ring)
          calc (∏ j : Fin k, phi2 (v j)) *
                |etaWeight W Z y m (fun j => v j * rowProd s j)| *
                |etaWeight W Z y m (fun j => v j * colProd s j)|
              = (∏ j : Fin k, phi2 (v j)) *
                  (|etaWeight W Z y m (fun j => v j * rowProd s j)| *
                    |etaWeight W Z y m (fun j => v j * colProd s j)|) := by ring
            _ ≤ (∏ j : Fin k, phi2 (v j)) *
                  ((2 * M_F * S_1d *
                    ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                      ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)))) *
                  (2 * M_F * S_1d *
                    ((∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                      ∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))))) :=
                mul_le_mul_of_nonneg_left hmul_AB hphi_nn
            _ = (((∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2))) *
                    (∏ p : OffDiag k, ((s p : ℝ) / (((s p).totient : ℝ) ^ 2)))) *
                  (4 * M_F ^ 2 * S_1d ^ 2)) *
                  ((∏ j : Fin k, phi2 (v j)) *
                    (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2))) *
                    (∏ j : Fin k, ((v j : ℝ) / (((v j).totient : ℝ) ^ 2)))) := by ring
            _ = ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                  (4 * M_F ^ 2 * S_1d ^ 2)) *
                  ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
                rw [hcomb_s, hcomb_v]
        calc (∑ v ∈ V_box.filter (fun v => CompatRS v s),
                |(∏ j : Fin k, phi2 (v j)) *
                  etaWeight W Z y m (fun j => v j * rowProd s j) *
                  etaWeight W Z y m (fun j => v j * colProd s j)|)
            ≤ ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * S_1d ^ 2)) *
                ∑ v ∈ V_box,
                  ∏ j : Fin k, (phi2 (v j) * ((v j : ℝ) ^ 2) / (((v j).totient : ℝ) ^ 4)) := by
              refine (Finset.sum_le_sum hper_v).trans ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun v hv _ => Finset.prod_nonneg (fun j _ =>
                    div_nonneg (mul_nonneg (hphi2_nonneg (v j) ((Fintype.mem_piFinset.mp hv) j))
                      (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4))))
                (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
                  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
          _ ≤ ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * S_1d ^ 2)) * (2 * S_1d) ^ k :=
              mul_le_mul_of_nonneg_left hphi2_sum_le
                (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
                  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
          _ = (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
                (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
              rw [mul_pow, pow_add]; ring
      calc (∏ p : OffDiag k, |((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)|) *
            |∑ v ∈ V_box.filter (fun v => CompatRS v s),
              (∏ j : Fin k, phi2 (v j)) *
                etaWeight W Z y m (fun j => v j * rowProd s j) *
                etaWeight W Z y m (fun j => v j * colProd s j)|
          ≤ 1 * ((∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
              (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2))) :=
            mul_le_mul hmu_le1 hv_bound (abs_nonneg _) zero_le_one
        _ = (∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
              (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := one_mul _
    calc (∑ s ∈ S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1),
            |(∏ p : OffDiag k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) *
              ∑ v ∈ V_box.filter (fun v => CompatRS v s),
                (∏ j : Fin k, phi2 (v j)) *
                  etaWeight W Z y m (fun j => v j * rowProd s j) *
                  etaWeight W Z y m (fun j => v j * colProd s j)|)
        ≤ (∑ s ∈ S_box.filter (fun s => ∃ p : OffDiag k, s p ≠ 1),
            ∏ p : OffDiag k, (((s p : ℝ) ^ 2) / (((s p).totient : ℝ) ^ 4))) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hper_s
      _ ≤ ((8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) *
            (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) := by
          have hw₀_card : 8 * Fintype.card (OffDiag k) ≤ w₀ :=
            le_trans (Nat.mul_le_mul_left 8 (card_offDiag_le k)) (by omega)
          have htail := sum_tuple_sq_div_totient_pow_four_ne_one_le (ι := OffDiag k)
            hw₀4 hw₀_card hW_wheel ⌊Z⌋₊
          exact mul_le_mul_of_nonneg_right htail
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity))
              (pow_nonneg hS_nn _))
      _ ≤ ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
          have hc : (Fintype.card (OffDiag k) : ℝ) ≤ (k : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast card_offDiag_le k
          have hdiv : (8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ) ≤
              (8 * (k : ℝ) ^ 2) / (w₀ : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg w₀)
          calc ((8 * (Fintype.card (OffDiag k) : ℝ)) / (w₀ : ℝ)) *
                (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2))
              ≤ ((8 * (k : ℝ) ^ 2) / (w₀ : ℝ)) *
                  (4 * M_F ^ 2 * 2 ^ k * S_1d ^ (k + 2)) :=
                mul_le_mul_of_nonneg_right hdiv
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity))
                    (pow_nonneg hS_nn _))
            _ = ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by ring
  -- Combine `hs₁_lower` and `hs_ne1_upper` using `8 * k * 2^k + 32 * k^2 * 2^k ≤ 2^(k+5) * (k^2 + k)`.
  have hneg_le := neg_le_of_abs_le hs_ne1_upper
  have hcoeff_le :
      ((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) + ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) ≤
        (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg w₀)
    rw [pow_add 2 k 5]
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  have herr_total :
      (((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) +
        (((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) ≤
      (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) := by
    calc (((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2)) +
          (((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2))
        = (((8 * (k : ℝ) * 2 ^ k) / (w₀ : ℝ)) + ((32 * (k : ℝ) ^ 2 * 2 ^ k) / (w₀ : ℝ))) *
            (M_F ^ 2 * S_1d ^ (k + 2)) := by ring
      _ ≤ (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * (M_F ^ 2 * S_1d ^ (k + 2)) :=
          mul_le_mul_of_nonneg_right hcoeff_le
            (mul_nonneg (sq_nonneg _) (pow_nonneg hS_nn _))
      _ = (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) / (w₀ : ℝ)) * M_F ^ 2 * S_1d ^ (k + 2) :=
          by ring
  linarith

end TruthMines.UnconditionalPrimeGaps
