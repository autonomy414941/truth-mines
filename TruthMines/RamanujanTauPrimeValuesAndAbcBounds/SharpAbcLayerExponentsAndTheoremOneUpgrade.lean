import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.RamanujanTauPrimeValuesAndAbcBounds.HeckePrimePowerAndCassiniCoprimality

/-!
# Halved `abc` Layer Exponents, Universal All-Layer `O_{k, η}(X^{2/9 + η})` Bounds, and Upgrade of Theorem One

This module formalizes the Masser–Oesterlé `abc` Conjecture and proves three sharp analytic
advances over Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) and Xiong (`arXiv:2311.12073v4`):

1. **Universal All-Layer `abc` Bound `S_k(X) = O_{k, η}(X^{2/9 + η})` for All `k ≥ 1`**:
   Combining functional fiber collapse (`p ↦ |τ(p^{2k})|`), exact base-value coprimality (`p ≠ ℓ`),
   the Cassini–Simson Hecke equation `ℓ^2 - τ(p^{2k-1}) τ(p^{2k+1}) = p^{22 k}` with squared
   eigenvalue divisibility `(τ p)^2 ∣ τ(p^{2k-1}) τ(p^{2k+1})`, and our universal small-eigenvalue
   Hecke floor (`k(k + 1) τ(p)^2 ≤ p^{11} → p^{11 k} ≤ 2 |τ(p^{2k})|`), the `abc` Conjecture alone
   proves `S_k(X) = O_{k, η}(X^{2/9 + η})` for **every** fixed `k ≥ 1` (upgrading `S_1(X)` from
   `O(X^{13/22})` and `E_2(X)`'s `O_η(X^{4/9 + η})`, and breaking Xiong's `O(X^{1/2})` Thue bound on
   every fixed layer `k ≥ 3`).
2. **Halved Second-Layer `abc` Bound `S_2(X) = O_η(X^{1/10 + η})`**:
   Using exact `gcd(5 p^{22}, 4 τ(p^4)) ∣ 5` on the discriminant twist
   `(2 τ(p)^2 - 3 p^{11})^2 = 5 p^{22} + 4 τ(p^4)`, the `abc` Conjecture proves
   `S_2(X) = O_η(X^{1/10 + η})` (upgrading `O(X^{6/11})` and halving `E_4(X)`'s `O_η(X^{1/5 + η})`).
3. **Upgrade of `Theorem 1` from `O(X^{13/22})` to `O(X^{1/2} log X)` (`O_ε(X^{1/2 + ε})`)**:
   Under the exact hypotheses of `Theorem 1` of `arXiv:2603.29970v3` (with `Proposition 6`
   discharged unconditionally and Xiong's `Proposition 9` needed only on tail layers `k > K`),
   `S(X) = O(X^{1/2} log X)` and `S(X) = O_ε(X^{1/2 + ε})` for every `ε > 0`, saving a full
   polynomial factor `X^{1/11} / log X` over `O(X^{13/22})`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Elementary radical `natRadical` and `intRadical` -/

/-- The finite set of prime divisors of `n : ℕ`. -/
def natPrimeDivisors (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p ↦ p.Prime ∧ p ∣ n)

/-- Radical `rad(n) = ∏_{p ∣ n, p prime} p` on `ℕ` (`natRadical 0 = 1`). -/
def natRadical (n : ℕ) : ℕ :=
  ∏ p ∈ natPrimeDivisors n, p

lemma mem_natPrimeDivisors_iff {n p : ℕ} (hn : 1 ≤ n) :
    p ∈ natPrimeDivisors n ↔ p.Prime ∧ p ∣ n := by
  unfold natPrimeDivisors
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hp, hdvd⟩
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact ⟨by omega, hp, hdvd⟩

lemma natRadical_pos (n : ℕ) : 0 < natRadical n := by
  unfold natRadical
  refine Finset.prod_pos fun p hp ↦ ?_
  unfold natPrimeDivisors at hp
  exact (Finset.mem_filter.mp hp).2.1.pos

lemma natRadical_dvd_self (n : ℕ) : natRadical n ∣ n := by
  unfold natRadical
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) → (∏ p ∈ s, p) ∣ n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a t ha ih =>
      intro hst
      rw [Finset.prod_insert ha]
      have ha_info := hst a (Finset.mem_insert_self a t)
      have ht_dvd := ih (fun p hp ↦ hst p (Finset.mem_insert_of_mem hp))
      have hcop : a.Coprime (∏ p ∈ t, p) := by
        refine Nat.Coprime.prod_right fun p hp ↦ ?_
        have hp_prime := (hst p (Finset.mem_insert_of_mem hp)).1
        have hne : a ≠ p := fun heq ↦ ha (heq ▸ hp)
        exact (Nat.coprime_primes ha_info.1 hp_prime).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd ha_info.2 ht_dvd
  exact hgen (natPrimeDivisors n) (fun p hp ↦ (Finset.mem_filter.mp hp).2)

lemma natRadical_le_self {n : ℕ} (hn : 1 ≤ n) : natRadical n ≤ n :=
  Nat.le_of_dvd (by omega) (natRadical_dvd_self n)

lemma natRadical_eq_of_same_prime_divisors {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hiff : ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ n)) :
    natRadical m = natRadical n := by
  unfold natRadical
  congr 1
  ext p
  rw [mem_natPrimeDivisors_iff hm, mem_natPrimeDivisors_iff hn]
  exact ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, (hiff p hp).mp hd⟩, fun ⟨hp, hd⟩ ↦ ⟨hp, (hiff p hp).mpr hd⟩⟩

lemma natRadical_prime {p : ℕ} (hp : p.Prime) : natRadical p = p := by
  unfold natRadical
  have hset : natPrimeDivisors p = {p} := by
    ext q
    rw [mem_natPrimeDivisors_iff hp.pos, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hdvd⟩
      exact ((hp.dvd_iff_eq hq.ne_one).mp hdvd).symm
    · rintro rfl
      exact ⟨hp, dvd_refl _⟩
  rw [hset, Finset.prod_singleton]

lemma natRadical_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    natRadical (p ^ r) = p := by
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  rw [natRadical_eq_of_same_prime_divisors hpr_pos hp.pos]
  · exact natRadical_prime hp
  · intro q hq
    exact ⟨hq.dvd_of_dvd_pow, fun hd ↦ dvd_trans hd (dvd_pow_self p (by omega))⟩

lemma natRadical_sq_mul_eq {t q : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q) :
    natRadical (t ^ 2 * q) = natRadical (t * q) := by
  have h1 : 1 ≤ t ^ 2 * q := by nlinarith
  have h2 : 1 ≤ t * q := by nlinarith
  refine natRadical_eq_of_same_prime_divisors h1 h2 fun p hp ↦ ?_
  simp only [hp.dvd_mul]
  constructor
  · rintro (hd | hd)
    · exact Or.inl (hp.dvd_of_dvd_pow hd)
    · exact Or.inr hd
  · rintro (hd | hd)
    · exact Or.inl (dvd_trans hd (dvd_pow_self t (by omega)))
    · exact Or.inr hd

/-- Squared-factor radical saving: if `t^2 ∣ m` (`1 ≤ m, 1 ≤ t`), then `rad(m) * t ≤ m`. -/
lemma natRadical_mul_le_of_sq_dvd {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hdvd : t ^ 2 ∣ m) :
    natRadical m * t ≤ m := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 1 ≤ q := by
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
    · simp at hm
    · omega
  rw [natRadical_sq_mul_eq ht hq]
  have hle : natRadical (t * q) ≤ t * q := natRadical_le_self (by nlinarith)
  calc
    natRadical (t * q) * t ≤ (t * q) * t := Nat.mul_le_mul_right t hle
    _ = t ^ 2 * q := by ring

lemma natRadical_le_of_dvd {d m : ℕ} (hm : 1 ≤ m) (hdvd : d ∣ m) :
    natRadical d ≤ natRadical m := by
  have hd : 1 ≤ d := by
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hpos
    · simp at hdvd; omega
    · omega
  unfold natRadical
  refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_
  · intro p hp
    rw [mem_natPrimeDivisors_iff hd] at hp
    rw [mem_natPrimeDivisors_iff hm]
    exact ⟨hp.1, dvd_trans hp.2 hdvd⟩
  · intro p hp _
    rw [mem_natPrimeDivisors_iff hm] at hp
    exact hp.1.pos

lemma natRadical_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    natRadical (a * b) ≤ natRadical a * natRadical b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  unfold natRadical
  have hsub : natPrimeDivisors (a * b) ⊆ natPrimeDivisors a ∪ natPrimeDivisors b := by
    intro p hp
    rw [mem_natPrimeDivisors_iff hab] at hp
    rw [Finset.mem_union, mem_natPrimeDivisors_iff ha, mem_natPrimeDivisors_iff hb]
    rcases hp.1.dvd_mul.mp hp.2 with hda | hdb
    · exact Or.inl ⟨hp.1, hda⟩
    · exact Or.inr ⟨hp.1, hdb⟩
  have hle_union :
      ∏ p ∈ natPrimeDivisors (a * b), p ≤
        ∏ p ∈ natPrimeDivisors a ∪ natPrimeDivisors b, p := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
    intro p hp _
    rw [Finset.mem_union, mem_natPrimeDivisors_iff ha, mem_natPrimeDivisors_iff hb] at hp
    rcases hp with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;> exact hp1.pos
  have hinter_pos : 0 < ∏ p ∈ natPrimeDivisors a ∩ natPrimeDivisors b, p := by
    refine Finset.prod_pos fun p hp ↦ ?_
    rw [Finset.mem_inter, mem_natPrimeDivisors_iff ha] at hp
    exact hp.1.1.pos
  have hunion_mul := Finset.prod_union_inter (s₁ := natPrimeDivisors a)
    (s₂ := natPrimeDivisors b) (f := fun p ↦ p)
  calc
    ∏ p ∈ natPrimeDivisors (a * b), p
        ≤ ∏ p ∈ natPrimeDivisors a ∪ natPrimeDivisors b, p := hle_union
    _ ≤ (∏ p ∈ natPrimeDivisors a ∪ natPrimeDivisors b, p) *
          (∏ p ∈ natPrimeDivisors a ∩ natPrimeDivisors b, p) :=
        Nat.le_mul_of_pos_right _ hinter_pos
    _ = (∏ p ∈ natPrimeDivisors a, p) * (∏ p ∈ natPrimeDivisors b, p) := hunion_mul

/-- Integer radical `rad(z) = rad(|z|)`. -/
def intRadical (z : ℤ) : ℕ :=
  natRadical z.natAbs

lemma intRadical_pos (z : ℤ) : 0 < intRadical z :=
  natRadical_pos z.natAbs

/-! ## The Masser–Oesterlé `abc` Conjecture and counting functions `S(X)`, `S_k(X)` -/

/-- The **Masser–Oesterlé `abc` Conjecture** (`arXiv:2603.29970v3`, Section 1):
For every `ε > 0`, there exists `C > 0` such that for all coprime nonzero integers `a, b, c` with
`a + b = c`, `|c| ≤ C · rad(a b c)^{1 + ε}`. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        IsCoprime a b → a + b = c →
          |(c : ℝ)| ≤ C * ((intRadical (a * b * c) : ℝ) ^ (1 + ε))

/-- Pairwise coprimality of `(a, b)` is equivalent to `(a, c)` and `(b, c)` when `a + b = c`. -/
lemma coprime_pair_iff_coprime_triple_of_add_eq {a b c : ℤ} (hadd : a + b = c) :
    IsCoprime a b ↔ (IsCoprime a c ∧ IsCoprime b c) := by
  subst hadd
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨⟨u - v, v, by linear_combination huv⟩, ⟨v - u, u, by linear_combination huv⟩⟩
  · rintro ⟨⟨u, v, huv⟩, _⟩
    exact ⟨u + v, v, by linear_combination huv⟩

/-- Finite set of primes `ℓ ≤ X` occurring as `|τ(n)| = ℓ` for some `n ≥ 1`. -/
noncomputable def tauPrimeValueFinset (τ : ℕ → ℤ) (X : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 ⌊X⌋₊).filter (fun ℓ ↦ ℓ.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ |τ n| = (ℓ : ℤ))

/-- Prime-value counting function `S(X) := #{ℓ ≤ X : ℓ prime and ∃ n ≥ 1, |τ(n)| = ℓ}`
(`(1.2)` of Angdinata, Chen, Ono et al., `arXiv:2603.29970v3`). -/
noncomputable def tauPrimeValueCount (τ : ℕ → ℤ) (X : ℝ) : ℕ :=
  (tauPrimeValueFinset τ X).card

/-- Layer-`k` prime-value finset `#{ℓ ≤ X : ℓ prime and ∃ p prime, |τ(p^{2k})| = ℓ}`
(Section 4 of `arXiv:2603.29970v3`). -/
noncomputable def tauLayerPrimeValueFinset (τ : ℕ → ℤ) (k : ℕ) (X : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 ⌊X⌋₊).filter (fun ℓ ↦ ℓ.Prime ∧ ∃ p : ℕ, p.Prime ∧ |τ (p ^ (2 * k))| = (ℓ : ℤ))

/-- Layer-`k` prime-value counting function `S_k(X)`. -/
noncomputable def tauLayerPrimeValueCount (τ : ℕ → ℤ) (k : ℕ) (X : ℝ) : ℕ :=
  (tauLayerPrimeValueFinset τ k X).card

/-- **Functional Fiber Collapse**: because `p ↦ |τ(p^{2k})|` is single-valued, any upper bound
`(p : ℝ) ≤ B` on base primes producing prime values `|τ(p^{2k})| = ℓ ≤ X` immediately bounds
`S_k(X) ≤ B`. -/
lemma layer_count_le_of_prime_base_bound {τ : ℕ → ℤ} {k : ℕ} {X B : ℝ}
    (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hbound : ∀ p ℓ : ℕ, p.Prime → ℓ.Prime → (ℓ : ℝ) ≤ X →
      |τ (p ^ (2 * k))| = (ℓ : ℤ) → (p : ℝ) ≤ B) :
    (tauLayerPrimeValueCount τ k X : ℝ) ≤ B := by
  classical
  have hsub : tauLayerPrimeValueFinset τ k X ⊆
      (Finset.Icc 1 ⌊B⌋₊).image (fun p ↦ (τ (p ^ (2 * k))).natAbs) := by
    intro ℓ hℓ_mem
    unfold tauLayerPrimeValueFinset at hℓ_mem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ_mem
    rcases hℓ_mem with ⟨⟨_, hℓ_fl⟩, hℓ_prime, p, hp_prime, hval⟩
    have hℓ_le_X : (ℓ : ℝ) ≤ X :=
      le_trans (Nat.cast_le.mpr hℓ_fl) (Nat.floor_le hX)
    have hp_le_B : (p : ℝ) ≤ B := hbound p ℓ hp_prime hℓ_prime hℓ_le_X hval
    have hp_fl : p ≤ ⌊B⌋₊ := (Nat.le_floor_iff hB).mpr hp_le_B
    rw [Finset.mem_image]
    refine ⟨p, Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_fl⟩, ?_⟩
    have hcast : ((τ (p ^ (2 * k))).natAbs : ℤ) = (ℓ : ℤ) := by
      rw [Int.natCast_natAbs, hval]
    exact_mod_cast hcast
  have hcard_nat : tauLayerPrimeValueCount τ k X ≤ ⌊B⌋₊ := by
    unfold tauLayerPrimeValueCount
    calc
      (tauLayerPrimeValueFinset τ k X).card
          ≤ ((Finset.Icc 1 ⌊B⌋₊).image (fun p ↦ (τ (p ^ (2 * k))).natAbs)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 ⌊B⌋₊).card := Finset.card_image_le
      _ = ⌊B⌋₊ := by simp
  exact le_trans (Nat.cast_le.mpr hcard_nat) (Nat.floor_le hB)

/-- Real `rpow` exponent transfer: `P^α ≤ K * X^β` with `1 ≤ P, 1 ≤ X, 0 < K, 0 < α, β/α ≤ γ`
implies `P ≤ K^{1/α} * X^γ`. -/
lemma rpow_bound_transfer {P X K α β γ : ℝ}
    (hP : 1 ≤ P) (hX : 1 ≤ X) (hK : 0 < K) (hα : 0 < α)
    (hγ : β / α ≤ γ) (hineq : P ^ α ≤ K * X ^ β) :
    P ≤ (K ^ (1 / α)) * X ^ γ := by
  have hP0 : 0 ≤ P := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hLHS_0 : 0 ≤ P ^ α := Real.rpow_nonneg hP0 α
  have hpow := Real.rpow_le_rpow hLHS_0 hineq (by positivity : 0 ≤ 1 / α)
  have hP_simp : (P ^ α) ^ (1 / α) = P := by
    rw [← Real.rpow_mul hP0, mul_one_div_cancel (ne_of_gt hα), Real.rpow_one]
  have hRHS_simp : (K * X ^ β) ^ (1 / α) = (K ^ (1 / α)) * X ^ (β / α) := by
    rw [Real.mul_rpow (le_of_lt hK) (Real.rpow_nonneg hX0 β),
      ← Real.rpow_mul hX0, ← div_eq_mul_one_div]
  rw [hP_simp, hRHS_simp] at hpow
  have hX_mono : X ^ (β / α) ≤ X ^ γ := Real.rpow_le_rpow_of_exponent_le hX hγ
  have hK_pow_nonneg : 0 ≤ K ^ (1 / α) := Real.rpow_nonneg (le_of_lt hK) (1 / α)
  calc
    P ≤ (K ^ (1 / α)) * X ^ (β / α) := hpow
    _ ≤ (K ^ (1 / α)) * X ^ γ :=
      mul_le_mul_of_nonneg_left hX_mono hK_pow_nonneg

/-! ## Universal all-layer `abc` bound `S_k(X) = O_{k, η}(X^{2/9 + η})` for every `k ≥ 1` -/

/-- **Universal All-Layer Base-Prime `abc` Bound**:
Assuming `AbcConjecture`, for any weight-twelve Hecke eigen-sequence `τ`, every layer `k ≥ 1`, and
every `η > 0`, there exists `C > 0` such that whenever `X ≥ 1`, `p` and `ℓ` are primes with
`ℓ ≤ X` and `|τ(p^{2k})| = ℓ`, one has `p ≤ C · X^{2/9 + η}`. -/
theorem abc_all_layers_base_prime_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 1 ≤ X →
        ∀ p ℓ : ℕ, p.Prime → ℓ.Prime → (ℓ : ℝ) ≤ X →
          |τ (p ^ (2 * k))| = (ℓ : ℤ) →
            (p : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η) := by
  set M : ℝ := (22 * (k : ℝ))
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM_ge : (22 : ℝ) ≤ M := by dsimp [M]; linarith
  set Q : ℝ := 1 + (1 + ((9 : ℝ) / 2) * η) * M
  have hQ_pos : 0 < Q := by dsimp [Q]; nlinarith
  set ε : ℝ := (((9 : ℝ) / 2) * η) / Q
  have hε_pos : 0 < ε := div_pos (by linarith) hQ_pos
  have hMε_lt_one : M * ε < 1 := by
    dsimp [ε]
    rw [ ← mul_div_assoc, div_lt_one hQ_pos]
    dsimp [Q]
    nlinarith
  set α : ℝ := (9 : ℝ) / 2 - (M - (9 : ℝ) / 2) * ε
  have hα_pos : 0 < α := by
    dsimp [α]
    nlinarith
  have hexp_ratio : (1 + ε) / α ≤ (2 : ℝ) / 9 + η := by
    rw [div_le_iff₀ hα_pos]
    have hεQ : ε * Q = ((9 : ℝ) / 2) * η := div_mul_cancel₀ _ (ne_of_gt hQ_pos)
    have hQ_dom : 1 + ((2 : ℝ) / 9 + η) * (M - (9 : ℝ) / 2) ≤ Q := by
      dsimp [Q]
      nlinarith
    have hmul_ε : (1 + ((2 : ℝ) / 9 + η) * (M - (9 : ℝ) / 2)) * ε ≤ ((9 : ℝ) / 2) * η := by
      calc
        (1 + ((2 : ℝ) / 9 + η) * (M - (9 : ℝ) / 2)) * ε
            ≤ Q * ε := mul_le_mul_of_nonneg_right hQ_dom (le_of_lt hε_pos)
        _ = ε * Q := mul_comm Q ε
        _ = ((9 : ℝ) / 2) * η := hεQ
    dsimp [α]
    nlinarith
  rcases hAbc ε hε_pos with ⟨C_abc, hC_abc_pos, hC_abc⟩
  set B_sq : ℝ := ((k * (k + 1) : ℕ) : ℝ)
  have hB_sq_pos : 0 < B_sq := by
    dsimp [B_sq]
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  set B_k : ℝ := B_sq ^ ((1 : ℝ) / 2)
  have hB_k_pos : 0 < B_k := Real.rpow_pos_of_pos hB_sq_pos _
  set K_abc : ℝ := C_abc * (B_k ^ (1 + ε))
  have hK_abc_pos : 0 < K_abc :=
    mul_pos hC_abc_pos (Real.rpow_pos_of_pos hB_k_pos (1 + ε))
  set C_case1 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / ((11 * k : ℕ) : ℝ))
  have hC_case1_pos : 0 < C_case1 := Real.rpow_pos_of_pos (by norm_num) _
  set C_case2 : ℝ := K_abc ^ ((1 : ℝ) / α)
  refine ⟨max C_case1 C_case2, lt_max_of_lt_left hC_case1_pos, ?_⟩
  intro X hX p ℓ hp hℓ hℓX hval
  set P : ℝ := (p : ℝ)
  have hp_ge_two : 2 ≤ p := hp.two_le
  have hP_pos : 0 < P := by dsimp [P]; exact_mod_cast hp.pos
  have hP_ge_one : 1 ≤ P := by dsimp [P]; exact_mod_cast (by omega : 1 ≤ p)
  have hX_nonneg : 0 ≤ X := by linarith
  have hrpow_nonneg : 0 ≤ X ^ ((2 : ℝ) / 9 + η) := Real.rpow_nonneg hX_nonneg _
  rcases le_or_gt ((p : ℝ) ^ (11 * k)) (2 * X) with hsmall | hlarge
  · -- Case 1: `p^{11 k} ≤ 2 X`
    have h11k_pos : (0 : ℝ) < ((11 * k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 11 * k)
    have h11k_ge : (11 : ℝ) ≤ ((11 * k : ℕ) : ℝ) := by
      push_cast; linarith
    have hratio1 : (1 : ℝ) / ((11 * k : ℕ) : ℝ) ≤ (2 : ℝ) / 9 + η := by
      have hle11 : (1 : ℝ) / ((11 * k : ℕ) : ℝ) ≤ (1 : ℝ) / 11 :=
        one_div_le_one_div_of_le (by norm_num) h11k_ge
      linarith
    have hineq1 : P ^ (((11 * k : ℕ) : ℝ)) ≤ (2 : ℝ) * (X ^ (1 : ℝ)) := by
      rw [Real.rpow_natCast, Real.rpow_one]
      exact hsmall
    have hP_bound1 := rpow_bound_transfer hP_ge_one hX (by norm_num : (0 : ℝ) < 2)
      h11k_pos hratio1 hineq1
    calc
      P ≤ C_case1 * X ^ ((2 : ℝ) / 9 + η) := hP_bound1
      _ ≤ max C_case1 C_case2 * X ^ ((2 : ℝ) / 9 + η) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nonneg
  · -- Case 2: `2 X < p^{11 k}` — apply Cassini–Simson + universal Hecke floor + `abc`
    have hbound_int : 2 * |τ (p ^ (2 * k))| < (p : ℤ) ^ (11 * k) := by
      have hreal : (2 : ℝ) * (ℓ : ℝ) < (p : ℝ) ^ (11 * k) := by linarith
      have hcast : ((2 * (ℓ : ℤ) : ℤ) : ℝ) < (((p : ℤ) ^ (11 * k) : ℤ) : ℝ) := by
        push_cast; exact hreal
      rw [hval]
      exact_mod_cast hcast
    have heigen_low := hecke_eigenvalue_sq_lower_of_even_pow_bound hH hp hk hbound_int
    set t : ℕ := (τ p).natAbs
    have ht_sq_int : ((t : ℤ) ^ 2) = (τ p) ^ 2 := Int.natAbs_sq (τ p)
    have ht_pos : 1 ≤ t := by
      rcases eq_or_lt_of_le (Nat.zero_le t) with h0 | hpos
      · exfalso
        have ht0 : (t : ℤ) = 0 := by omega
        rw [← ht_sq_int, ht0] at heigen_low
        have hp11_pos : (0 : ℤ) < (p : ℤ) ^ 11 := pow_pos (by exact_mod_cast hp.pos) 11
        norm_num at heigen_low
        linarith
      · omega
    have heigen_real : P ^ (11 : ℝ) ≤ B_sq * ((t : ℝ) ^ (2 : ℝ)) := by
      have hle_int : (p : ℤ) ^ 11 ≤ (((k * (k + 1) : ℕ) : ℤ)) * ((t : ℤ) ^ 2) := by
        rw [ht_sq_int]
        push_cast
        exact le_of_lt heigen_low
      have hle_real : (P ^ (11 : ℕ)) ≤ B_sq * ((t : ℝ) ^ (2 : ℕ)) := by
        dsimp [P, B_sq]
        exact_mod_cast hle_int
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      exact hle_real
    have heigen_half : P ^ ((11 : ℝ) / 2) ≤ B_k * (t : ℝ) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hP_pos) 11)
        heigen_real (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      have hlhs : (P ^ (11 : ℝ)) ^ ((1 : ℝ) / 2) = P ^ ((11 : ℝ) / 2) := by
        rw [← Real.rpow_mul (le_of_lt hP_pos)]
        ring_nf
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hrhs : (B_sq * ((t : ℝ) ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) = B_k * (t : ℝ) := by
        rw [Real.mul_rpow (le_of_lt hB_sq_pos) (Real.rpow_nonneg ht_nonneg 2),
          ← Real.rpow_mul ht_nonneg]
        dsimp [B_k]
        norm_num
      rwa [hlhs, hrhs] at hpow
    -- Set up the Cassini–Simson `abc` triple `a + b = c`
    set a : ℤ := (ℓ : ℤ) ^ 2
    set b : ℤ := - (τ (p ^ (2 * k - 1)) * τ (p ^ (2 * k + 1)))
    set c : ℤ := (p : ℤ) ^ (22 * k)
    have hcassini : a + b = c := by
      have hcs := hecke_cassini_simson_identity hH hp (2 * k - 1)
      have i1 : (2 * k - 1) + 1 = 2 * k := by omega
      have i2 : (2 * k - 1) + 2 = 2 * k + 1 := by omega
      have i3 : 11 * (2 * k) = 22 * k := by ring
      rw [i1, i2, i3] at hcs
      have htau_sq : (τ (p ^ (2 * k))) ^ 2 = (ℓ : ℤ) ^ 2 := by
        rw [← sq_abs, hval]
      dsimp [a, b, c]
      linarith
    have hℓ_lt_pk : (ℓ : ℤ) < (p : ℤ) ^ (11 * k) := by
      have hreal : (ℓ : ℝ) < (p : ℝ) ^ (11 * k) := by linarith
      exact_mod_cast hreal
    have ha_pos : 0 < a := by
      dsimp [a]
      exact pow_pos (by exact_mod_cast hℓ.pos) 2
    have ha_lt_c : a < c := by
      have h0 : (0 : ℤ) ≤ (ℓ : ℤ) := by positivity
      have hsq : (ℓ : ℤ) ^ 2 < ((p : ℤ) ^ (11 * k)) ^ 2 :=
        pow_lt_pow_left₀ hℓ_lt_pk h0 (by omega)
      have hpow22 : ((p : ℤ) ^ (11 * k)) ^ 2 = (p : ℤ) ^ (22 * k) := by
        rw [← pow_mul]; ring_nf
      dsimp [a, c]
      linarith
    have hb_pos : 0 < b := by linarith
    have hb_lt_c : b < c := by linarith
    have hc_pos : 0 < c := lt_trans ha_pos ha_lt_c
    have hcop_ca : IsCoprime c a :=
      (hecke_coprime_prime_pow_and_prime_value hH hp hℓ (by omega : 2 ≤ 2 * k) hval (22 * k) 2).1
    have hcop_ab : IsCoprime a b := by
      rcases hcop_ca.symm with ⟨u, v, huv⟩
      refine ⟨u + v, v, ?_⟩
      have hb_eq : b = c - a := by linarith
      rw [hb_eq]
      linear_combination huv
    -- Bound `intRadical (a * b * c)` using `t^2 ∣ b.natAbs`
    have ha_nat : a.natAbs = ℓ ^ 2 := by
      dsimp [a]
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    have hc_nat : c.natAbs = p ^ (22 * k) := by
      dsimp [c]
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    have hb_nat_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr (ne_of_gt hb_pos)
    have hb_nat_lt : b.natAbs < p ^ (22 * k) := by
      have : ((b.natAbs : ℕ) : ℤ) < ((p ^ (22 * k) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_pos hb_pos]
        push_cast
        exact hb_lt_c
      exact_mod_cast this
    have ht_sq_dvd_b : t ^ 2 ∣ b.natAbs := by
      have hdvd_neg := hecke_tau_prime_sq_dvd_cassini_neighbor_prod hH hp hk
      have hdvd_b : (τ p) ^ 2 ∣ b := by
        dsimp [b]
        exact dvd_neg.mpr hdvd_neg
      have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_b
      simpa [t, Int.natAbs_pow] using hnat
    have hrad_b_mul : natRadical b.natAbs * t ≤ p ^ (22 * k) :=
      le_trans (natRadical_mul_le_of_sq_dvd hb_nat_pos ht_pos ht_sq_dvd_b) (le_of_lt hb_nat_lt)
    have hrad_abc_nat : intRadical (a * b * c) ≤ (ℓ * p) * natRadical b.natAbs := by
      unfold intRadical
      rw [Int.natAbs_mul, Int.natAbs_mul, ha_nat, hc_nat]
      have h1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow 2 ℓ hℓ.pos
      have h2 : 1 ≤ p ^ (22 * k) := Nat.one_le_pow _ p hp.pos
      calc
        natRadical (ℓ ^ 2 * b.natAbs * p ^ (22 * k))
            ≤ natRadical (ℓ ^ 2 * b.natAbs) * natRadical (p ^ (22 * k)) :=
              natRadical_mul_le (Nat.mul_pos h1 hb_nat_pos) h2
        _ ≤ (natRadical (ℓ ^ 2) * natRadical b.natAbs) * natRadical (p ^ (22 * k)) :=
              Nat.mul_le_mul_right _ (natRadical_mul_le h1 hb_nat_pos)
        _ = (ℓ * natRadical b.natAbs) * p := by
              rw [natRadical_prime_pow hℓ (by omega), natRadical_prime_pow hp (by omega)]
        _ = (ℓ * p) * natRadical b.natAbs := by ring
    have hM_eq : (((22 * k : ℕ) : ℝ)) = M := by dsimp [M]; push_cast; ring
    have hrad_b_real : (natRadical b.natAbs : ℝ) ≤ B_k * (P ^ (M - (11 : ℝ) / 2)) := by
      have hP11_pos : 0 < P ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hP_pos _
      apply le_of_mul_le_mul_right _ hP11_pos
      have hprod_le : ((natRadical b.natAbs : ℝ) * (t : ℝ)) ≤ P ^ M := by
        rw [← hM_eq, Real.rpow_natCast]
        dsimp [P]
        exact_mod_cast hrad_b_mul
      calc
        (natRadical b.natAbs : ℝ) * (P ^ ((11 : ℝ) / 2))
            ≤ (natRadical b.natAbs : ℝ) * (B_k * (t : ℝ)) :=
              mul_le_mul_of_nonneg_left heigen_half (by positivity)
        _ = B_k * ((natRadical b.natAbs : ℝ) * (t : ℝ)) := by ring
        _ ≤ B_k * (P ^ M) := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hB_k_pos)
        _ = (B_k * (P ^ (M - (11 : ℝ) / 2))) * (P ^ ((11 : ℝ) / 2)) := by
              rw [mul_assoc, ← Real.rpow_add hP_pos]
              congr 2
              ring
    have hrad_real : (intRadical (a * b * c) : ℝ) ≤ B_k * X * (P ^ (M - (9 : ℝ) / 2)) := by
      have hlp_le : ((ℓ : ℝ) * P) ≤ X * P :=
        mul_le_mul_of_nonneg_right hℓX (le_of_lt hP_pos)
      calc
        (intRadical (a * b * c) : ℝ)
            ≤ ((ℓ : ℝ) * P) * (natRadical b.natAbs : ℝ) := by
              dsimp [P]; exact_mod_cast hrad_abc_nat
        _ ≤ (X * P) * (B_k * (P ^ (M - (11 : ℝ) / 2))) :=
              mul_le_mul hlp_le hrad_b_real (by positivity) (mul_nonneg hX_nonneg (le_of_lt hP_pos))
        _ = B_k * X * (P ^ (1 : ℝ) * P ^ (M - (11 : ℝ) / 2)) := by
              rw [Real.rpow_one]; ring
        _ = B_k * X * (P ^ (M - (9 : ℝ) / 2)) := by
              rw [← Real.rpow_add hP_pos]
              congr 2
              ring
    -- Apply `AbcConjecture`
    have habc_ineq := hC_abc a b c (ne_of_gt ha_pos) (ne_of_gt hb_pos) (ne_of_gt hc_pos)
      hcop_ab hcassini
    have hc_real : |(c : ℝ)| = P ^ M := by
      have hc_cast : (c : ℝ) = P ^ (22 * k) := by dsimp [c, P]; push_cast; rfl
      rw [hc_cast, abs_of_pos (pow_pos hP_pos _), ← Real.rpow_natCast, hM_eq]
    rw [hc_real] at habc_ineq
    have hpow_rad :
        ((intRadical (a * b * c) : ℝ) ^ (1 + ε)) ≤
          (B_k ^ (1 + ε)) * (X ^ (1 + ε)) * (P ^ ((M - (9 : ℝ) / 2) * (1 + ε))) := by
      have h1 := Real.rpow_le_rpow (by positivity) hrad_real (by linarith : 0 ≤ 1 + ε)
      have hmul1 : (B_k * X * (P ^ (M - (9 : ℝ) / 2))) ^ (1 + ε) =
          ((B_k * X) ^ (1 + ε)) * ((P ^ (M - (9 : ℝ) / 2)) ^ (1 + ε)) :=
        Real.mul_rpow (mul_nonneg (le_of_lt hB_k_pos) hX_nonneg)
          (Real.rpow_nonneg (le_of_lt hP_pos) _)
      have hmul2 : (B_k * X) ^ (1 + ε) = (B_k ^ (1 + ε)) * (X ^ (1 + ε)) :=
        Real.mul_rpow (le_of_lt hB_k_pos) hX_nonneg
      have hmul3 : (P ^ (M - (9 : ℝ) / 2)) ^ (1 + ε) = P ^ ((M - (9 : ℝ) / 2) * (1 + ε)) := by
        rw [← Real.rpow_mul (le_of_lt hP_pos)]
      rwa [hmul1, hmul2, hmul3] at h1
    have hP_alpha : P ^ α ≤ K_abc * (X ^ (1 + ε)) := by
      set E_sub : ℝ := (M - (9 : ℝ) / 2) * (1 + ε)
      have hPE_pos : 0 < P ^ E_sub := Real.rpow_pos_of_pos hP_pos E_sub
      apply le_of_mul_le_mul_right _ hPE_pos
      have hsplitM : P ^ α * P ^ E_sub = P ^ M := by
        rw [← Real.rpow_add hP_pos]
        congr 1
        dsimp [α, E_sub]
        ring
      rw [hsplitM]
      calc
        P ^ M ≤ C_abc * ((intRadical (a * b * c) : ℝ) ^ (1 + ε)) := habc_ineq
        _ ≤ C_abc * ((B_k ^ (1 + ε)) * (X ^ (1 + ε)) * (P ^ E_sub)) :=
              mul_le_mul_of_nonneg_left hpow_rad (le_of_lt hC_abc_pos)
        _ = (K_abc * (X ^ (1 + ε))) * (P ^ E_sub) := by dsimp [K_abc]; ring
    have hP_bound2 := rpow_bound_transfer hP_ge_one hX hK_abc_pos hα_pos
      hexp_ratio hP_alpha
    calc
      P ≤ C_case2 * X ^ ((2 : ℝ) / 9 + η) := hP_bound2
      _ ≤ max C_case1 C_case2 * X ^ ((2 : ℝ) / 9 + η) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nonneg

/-- **Universal All-Layer Prime-Value Counting Bound `S_k(X) = O_{k, η}(X^{2/9 + η})`**:
Assuming `AbcConjecture` alone, for **every** fixed layer `k ≥ 1` and every `η > 0`, there exists
`C > 0` such that for all `X ≥ 1`, `S_k(X) ≤ C · X^{2/9 + η}`. -/
theorem abc_all_layers_prime_value_count_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 1 ≤ X →
        (tauLayerPrimeValueCount τ k X : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η) := by
  rcases abc_all_layers_base_prime_bound hAbc hH k hk η hη with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hB0 : 0 ≤ C * X ^ ((2 : ℝ) / 9 + η) :=
    mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg hX0 _)
  exact layer_count_le_of_prime_base_bound hX0 hB0 (hC X hX)

/-- First-layer (`k = 1`, `τ(p^2)`) `abc` bound `S_1(X) = O_η(X^{2/9 + η})`, upgrading both
`O(X^{13/22})` (`Lemma 11`) and `E_2(X) = O_η(X^{4/9 + η})` (`Lemma 5(i)` of `arXiv:2603.29970v3`). -/
theorem abc_first_layer_prime_value_count_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 1 ≤ X →
        (tauLayerPrimeValueCount τ 1 X : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η) :=
  abc_all_layers_prime_value_count_bound hAbc hH 1 (le_refl 1) η hη

/-- Third-layer (`k = 3`, `τ(p^6)`) `abc` bound `S_3(X) = O_η(X^{2/9 + η})`, breaking Xiong's
`O(X^{1/2})` Thue-equation bound (`Proposition 9` of `arXiv:2603.29970v3`) at `k = 3`. -/
theorem abc_third_layer_prime_value_count_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 1 ≤ X →
        (tauLayerPrimeValueCount τ 3 X : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η) :=
  abc_all_layers_prime_value_count_bound hAbc hH 3 (by omega) η hη

/-! ## Sharpened second-layer (`k = 2`, `τ(p^4)`) `abc` bound `S_2(X) = O_η(X^{1/10 + η})` -/

/-- **Second-Layer Base-Prime `abc` Bound (`p ≪_η X^{1/10 + η}`)**:
Using `gcd(5 p^{22}, 4 τ(p^4)) ∣ 5` on `(2 τ(p)^2 - 3 p^{11})^2 = 5 p^{22} + 4 τ(p^4)`, the `abc`
Conjecture proves `p ≤ C · X^{1/10 + η}` whenever `|τ(p^4)| = ℓ ≤ X` (`X ≥ 1`), halving the
exponent `1/5 + η` of `Lemma 5(ii)` of `arXiv:2603.29970v3`. -/
theorem abc_second_layer_base_prime_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 1 ≤ X →
        ∀ p ℓ : ℕ, p.Prime → ℓ.Prime → (ℓ : ℝ) ≤ X →
          |τ (p ^ 4)| = (ℓ : ℤ) →
            (p : ℝ) ≤ C * X ^ ((1 : ℝ) / 10 + η) := by
  set Q : ℝ := 1 + 12 * (1 + 10 * η)
  have hQ_pos : 0 < Q := by dsimp [Q]; linarith
  set ε : ℝ := (10 * η) / Q
  have hε_pos : 0 < ε := div_pos (by linarith) hQ_pos
  have h12ε_lt_one : 12 * ε < 1 := by
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_one hQ_pos]
    dsimp [Q]
    linarith
  have hε_lt_one : ε < 1 := by linarith
  set α : ℝ := (10 : ℝ) - 12 * ε
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hexp_ratio : (1 + ε) / α ≤ (1 : ℝ) / 10 + η := by
    rw [div_le_iff₀ hα_pos]
    have hεQ : ε * Q = 10 * η := div_mul_cancel₀ _ (ne_of_gt hQ_pos)
    have hQ_dom : 1 + 12 * ((1 : ℝ) / 10 + η) ≤ Q := by dsimp [Q]; linarith
    have hmul_ε : (1 + 12 * ((1 : ℝ) / 10 + η)) * ε ≤ 10 * η := by
      calc
        (1 + 12 * ((1 : ℝ) / 10 + η)) * ε ≤ Q * ε :=
          mul_le_mul_of_nonneg_right hQ_dom (le_of_lt hε_pos)
        _ = ε * Q := mul_comm Q ε
        _ = 10 * η := hεQ
    dsimp [α]
    nlinarith
  rcases hAbc ε hε_pos with ⟨C_abc, hC_abc_pos, hC_abc⟩
  set K_abc : ℝ := 5 * C_abc * ((20 : ℝ) ^ (1 + ε))
  have hK_abc_pos : 0 < K_abc :=
    mul_pos (mul_pos (by norm_num) hC_abc_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  set C_case2 : ℝ := K_abc ^ ((1 : ℝ) / α)
  refine ⟨max 4 C_case2, lt_max_of_lt_left (by norm_num), ?_⟩
  intro X hX p ℓ hp hℓ hℓX hval
  set P : ℝ := (p : ℝ)
  have hP_pos : 0 < P := by dsimp [P]; exact_mod_cast hp.pos
  have hP_ge_one : 1 ≤ P := by dsimp [P]; exact_mod_cast hp.pos
  have hX_nonneg : 0 ≤ X := by linarith
  have hrpow_nonneg : 0 ≤ X ^ ((1 : ℝ) / 10 + η) := Real.rpow_nonneg hX_nonneg _
  have hrpow_ge_one : 1 ≤ X ^ ((1 : ℝ) / 10 + η) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX (by linarith : (0 : ℝ) ≤ (1 : ℝ) / 10 + η)
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · -- `p = 2`
    calc
      ((2 : ℕ) : ℝ) ≤ 4 * 1 := by norm_num
      _ ≤ 4 * X ^ ((1 : ℝ) / 10 + η) := mul_le_mul_of_nonneg_left hrpow_ge_one (by norm_num)
      _ ≤ max 4 C_case2 * X ^ ((1 : ℝ) / 10 + η) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nonneg
  · -- `Odd p`
    rcases le_or_gt ((p : ℝ) ^ (22 : ℕ)) (4 * X) with hsmall | hlarge
    · -- Case 1: `p^{22} ≤ 4 X`
      have hineq1 : P ^ (22 : ℝ) ≤ (4 : ℝ) * (X ^ (1 : ℝ)) := by
        rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
        exact hsmall
      have hP_b1 := rpow_bound_transfer hP_ge_one hX (by norm_num : (0 : ℝ) < 4)
        (by norm_num) (by linarith : (1 : ℝ) / 22 ≤ (1 : ℝ) / 10 + η) hineq1
      have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 22) ≤ 4 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by norm_num : (1 : ℝ) / 22 ≤ 1)
      calc
        P ≤ ((4 : ℝ) ^ ((1 : ℝ) / 22)) * X ^ ((1 : ℝ) / 10 + η) := hP_b1
        _ ≤ 4 * X ^ ((1 : ℝ) / 10 + η) := mul_le_mul_of_nonneg_right h4_le hrpow_nonneg
        _ ≤ max 4 C_case2 * X ^ ((1 : ℝ) / 10 + η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nonneg
    · -- Case 2: `4 X < p^{22}` with `Odd p`
      set A : ℤ := 5 * (p : ℤ) ^ 22
      set B : ℤ := 4 * τ (p ^ 4)
      set u : ℤ := 2 * (τ p) ^ 2 - 3 * (p : ℤ) ^ 11
      set C_val : ℤ := u ^ 2
      have hdisc : A + B = C_val :=
        (hecke_fourth_discriminant_identity hH hp).symm
      have hB_abs : |B| = 4 * (ℓ : ℤ) := by
        dsimp [B]
        rw [abs_mul, hval]
        norm_num
      have hB_lt_p22 : |B| < (p : ℤ) ^ 22 := by
        have hreal : (4 : ℝ) * (ℓ : ℝ) < (p : ℝ) ^ (22 : ℕ) := by linarith
        rw [hB_abs]
        exact_mod_cast hreal
      have hB_ge : - ((p : ℤ) ^ 22) < B := (abs_lt.mp hB_lt_p22).1
      have hu_sq_ge : 4 * (p : ℤ) ^ 22 ≤ u ^ 2 := by
        have : C_val = 5 * (p : ℤ) ^ 22 + B := by dsimp [A] at hdisc; linarith
        dsimp [C_val] at this
        linarith
      have hA_pos : 0 < A := by
        dsimp [A]
        exact mul_pos (by norm_num) (pow_pos (by exact_mod_cast hp.pos) 22)
      have hB_ne : B ≠ 0 := by
        intro hB0
        rw [hB0] at hB_abs
        norm_num at hB_abs
        have : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ.pos
        linarith
      have hC_pos : 0 < C_val := by
        dsimp [C_val]
        have hp22_pos : (0 : ℤ) < (p : ℤ) ^ 22 := pow_pos (by exact_mod_cast hp.pos) 22
        linarith
      set d : ℕ := Int.gcd A B
      have hd_dvd_five : d ∣ 5 :=
        hecke_fourth_layer_gcd_dvd_five hH hp hp_odd hℓ hval
      have hd_pos : 1 ≤ d :=
        Nat.pos_of_dvd_of_pos hd_dvd_five (by omega)
      have hd_le_five : d ≤ 5 := Nat.le_of_dvd (by omega) hd_dvd_five
      have hd_int_ne : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hdA : (d : ℤ) ∣ A := Int.gcd_dvd_left A B
      have hdB : (d : ℤ) ∣ B := Int.gcd_dvd_right A B
      have hdC : (d : ℤ) ∣ C_val := by rw [← hdisc]; exact dvd_add hdA hdB
      set a : ℤ := A / (d : ℤ)
      set b : ℤ := B / (d : ℤ)
      set c : ℤ := C_val / (d : ℤ)
      have ha_mul : (d : ℤ) * a = A := Int.mul_ediv_cancel' hdA
      have hb_mul : (d : ℤ) * b = B := Int.mul_ediv_cancel' hdB
      have hc_mul : (d : ℤ) * c = C_val := Int.mul_ediv_cancel' hdC
      have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ha_mul; linarith
      have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hb_mul; exact hB_ne hb_mul.symm
      have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc_mul; linarith
      have habc_add : a + b = c := by
        apply mul_left_cancel₀ hd_int_ne
        rw [mul_add, ha_mul, hb_mul, hc_mul, hdisc]
      have hcop_ab : IsCoprime a b := by
        apply Int.isCoprime_iff_gcd_eq_one.mpr
        dsimp [a, b, d]
        rw [Int.gcd_div (Int.gcd_dvd_left A B) (Int.gcd_dvd_right A B), Int.natAbs_natCast]
        exact Nat.div_self hd_pos
      -- Bound `intRadical (a * b * c) ≤ 20 * p * ℓ * u.natAbs`
      set U_nat : ℕ := u.natAbs
      have hU_pos : 1 ≤ U_nat := by
        rcases eq_or_lt_of_le (Nat.zero_le U_nat) with h0 | hpos
        · exfalso
          have hu0 : u = 0 := Int.natAbs_eq_zero.mp h0.symm
          dsimp [C_val] at hC_pos
          rw [hu0] at hC_pos
          norm_num at hC_pos
        · omega
      have hdiv_abc : (a * b * c).natAbs ∣ (5 * p ^ 22) * (4 * ℓ) * (U_nat ^ 2) := by
        have hint_dvd : a * b * c ∣ A * B * C_val := by
          refine ⟨(d : ℤ) ^ 3, ?_⟩
          calc
            A * B * C_val = ((d : ℤ) * a) * ((d : ℤ) * b) * ((d : ℤ) * c) := by
              rw [ha_mul, hb_mul, hc_mul]
            _ = (a * b * c) * (d : ℤ) ^ 3 := by ring
        have hnat_dvd := Int.natAbs_dvd_natAbs.mpr hint_dvd
        have hABC_nat : (A * B * C_val).natAbs = (5 * p ^ 22) * (4 * ℓ) * (U_nat ^ 2) := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          have hA_n : A.natAbs = 5 * p ^ 22 := by
            dsimp [A]
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            rfl
          have hB_n : B.natAbs = 4 * ℓ := by
            have : ((B.natAbs : ℕ) : ℤ) = ((4 * ℓ : ℕ) : ℤ) := by
              rw [Int.natCast_natAbs, hB_abs, Nat.cast_mul]
              rfl
            exact Int.ofNat.inj this
          have hC_n : C_val.natAbs = U_nat ^ 2 := by
            dsimp [C_val, U_nat]
            exact Int.natAbs_pow u 2
          rw [hA_n, hB_n, hC_n]
        rwa [hABC_nat] at hnat_dvd
      have hrad_abc : intRadical (a * b * c) ≤ 20 * p * ℓ * U_nat := by
        unfold intRadical
        have hM1 : 1 ≤ 5 * p ^ 22 := by
          have := Nat.one_le_pow 22 p hp.pos; omega
        have hM2 : 1 ≤ 4 * ℓ := by have := hℓ.pos; omega
        have hM3 : 1 ≤ U_nat ^ 2 := Nat.one_le_pow 2 U_nat hU_pos
        have hle_big := natRadical_le_of_dvd (Nat.mul_pos (Nat.mul_pos hM1 hM2) hM3) hdiv_abc
        have hr1 : natRadical (5 * p ^ 22) ≤ 5 * p := by
          calc
            natRadical (5 * p ^ 22) ≤ natRadical 5 * natRadical (p ^ 22) :=
              natRadical_mul_le (by omega) (Nat.one_le_pow 22 p hp.pos)
            _ ≤ 5 * p := by
              rw [natRadical_prime_pow hp (by omega)]
              exact Nat.mul_le_mul_right p (natRadical_le_self (by omega))
        have hr2 : natRadical (4 * ℓ) ≤ 4 * ℓ := by
          calc
            natRadical (4 * ℓ) ≤ natRadical 4 * natRadical ℓ :=
              natRadical_mul_le (by omega) hℓ.pos
            _ ≤ 4 * ℓ := by
              rw [natRadical_prime hℓ]
              exact Nat.mul_le_mul_right ℓ (natRadical_le_self (by omega))
        have hr3 : natRadical (U_nat ^ 2) ≤ U_nat := by
          have heq : natRadical (U_nat ^ 2 * 1) = natRadical (U_nat * 1) :=
            natRadical_sq_mul_eq hU_pos (by omega)
          simp only [mul_one] at heq
          rw [heq]
          exact natRadical_le_self hU_pos
        calc
          natRadical (a * b * c).natAbs
              ≤ natRadical ((5 * p ^ 22) * (4 * ℓ) * (U_nat ^ 2)) := hle_big
          _ ≤ natRadical ((5 * p ^ 22) * (4 * ℓ)) * natRadical (U_nat ^ 2) :=
                natRadical_mul_le (Nat.mul_pos hM1 hM2) hM3
          _ ≤ (natRadical (5 * p ^ 22) * natRadical (4 * ℓ)) * natRadical (U_nat ^ 2) :=
                Nat.mul_le_mul_right _ (natRadical_mul_le hM1 hM2)
          _ ≤ ((5 * p) * (4 * ℓ)) * U_nat :=
                Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3
          _ = 20 * p * ℓ * U_nat := by ring
      -- Combine with `AbcConjecture`
      have habc_ineq := hC_abc a b c ha_ne hb_ne hc_ne hcop_ab habc_add
      set U : ℝ := (U_nat : ℝ)
      have hU_real_pos : 0 < U := by dsimp [U]; exact_mod_cast hU_pos
      have hU_sq_eq : (C_val : ℝ) = U ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hC_int : C_val = ((U_nat : ℤ) ^ 2) := (Int.natAbs_sq u).symm
        dsimp [U]
        rw [hC_int]
        push_cast
        rfl
      have hc_lower : (U ^ (2 : ℝ)) ≤ 5 * |(c : ℝ)| := by
        have hmul_real : (d : ℝ) * (c : ℝ) = U ^ (2 : ℝ) := by
          rw [← hU_sq_eq]
          exact_mod_cast hc_mul
        have hc_pos_real : 0 < (c : ℝ) := by
          have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          have hU2_pos : 0 < U ^ (2 : ℝ) := Real.rpow_pos_of_pos hU_real_pos 2
          nlinarith
        rw [abs_of_pos hc_pos_real]
        have hd5_r : (d : ℝ) ≤ 5 := by exact_mod_cast hd_le_five
        calc
          U ^ (2 : ℝ) = (d : ℝ) * (c : ℝ) := hmul_real.symm
          _ ≤ 5 * (c : ℝ) := mul_le_mul_of_nonneg_right hd5_r (le_of_lt hc_pos_real)
      have hrad_real : (intRadical (a * b * c) : ℝ) ≤ (20 * P * X) * U := by
        calc
          (intRadical (a * b * c) : ℝ) ≤ 20 * P * (ℓ : ℝ) * U := by
            dsimp [P, U]; exact_mod_cast hrad_abc
          _ ≤ (20 * P * X) * U := by
            have : 0 ≤ 20 * P := by positivity
            have h1 : (20 * P) * (ℓ : ℝ) ≤ (20 * P) * X := mul_le_mul_of_nonneg_left hℓX this
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt hU_real_pos)
      have hrad_pow :
          ((intRadical (a * b * c) : ℝ) ^ (1 + ε)) ≤
            ((20 : ℝ) ^ (1 + ε)) * (X ^ (1 + ε)) * (P ^ (1 + ε)) * (U ^ (1 + ε)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hrad_real (by linarith : 0 ≤ 1 + ε)
        have hm1 : ((20 * P * X) * U) ^ (1 + ε) =
            ((20 * P * X) ^ (1 + ε)) * (U ^ (1 + ε)) :=
          Real.mul_rpow (by positivity) (le_of_lt hU_real_pos)
        have hm2 : (20 * P * X) ^ (1 + ε) = ((20 * P) ^ (1 + ε)) * (X ^ (1 + ε)) :=
          Real.mul_rpow (by positivity) hX_nonneg
        have hm3 : (20 * P) ^ (1 + ε) = ((20 : ℝ) ^ (1 + ε)) * (P ^ (1 + ε)) :=
          Real.mul_rpow (by norm_num) (le_of_lt hP_pos)
        rw [hm1, hm2, hm3] at h1
        linarith
      have hU_one_sub : U ^ (1 - ε) ≤ K_abc * (X ^ (1 + ε)) * (P ^ (1 + ε)) := by
        have hU_pow_pos : 0 < U ^ (1 + ε) := Real.rpow_pos_of_pos hU_real_pos _
        apply le_of_mul_le_mul_right _ hU_pow_pos
        have hU_split : U ^ (1 - ε) * U ^ (1 + ε) = U ^ (2 : ℝ) := by
          rw [← Real.rpow_add hU_real_pos]; congr 1; ring
        rw [hU_split]
        calc
          U ^ (2 : ℝ) ≤ 5 * |(c : ℝ)| := hc_lower
          _ ≤ 5 * (C_abc * ((intRadical (a * b * c) : ℝ) ^ (1 + ε))) :=
                mul_le_mul_of_nonneg_left habc_ineq (by norm_num)
          _ ≤ 5 * (C_abc * (((20 : ℝ) ^ (1 + ε)) * (X ^ (1 + ε)) * (P ^ (1 + ε)) *
                (U ^ (1 + ε)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrad_pow (le_of_lt hC_abc_pos)) (by norm_num)
          _ = (K_abc * (X ^ (1 + ε)) * (P ^ (1 + ε))) * (U ^ (1 + ε)) := by
                dsimp [K_abc]; ring
      have hP11_le_U : P ^ (11 : ℝ) ≤ U := by
        have hp22_le_u2 : (p : ℤ) ^ 22 ≤ (U_nat : ℤ) ^ 2 := by
          have : ((U_nat : ℤ) ^ 2) = u ^ 2 := Int.natAbs_sq u
          rw [this]
          have hp22_pos : (0 : ℤ) < (p : ℤ) ^ 22 := pow_pos (by exact_mod_cast hp.pos) 22
          linarith
        have hnat_sq : (p ^ 11) ^ 2 ≤ U_nat ^ 2 := by
          have : p ^ 22 = (p ^ 11) ^ 2 := by ring
          rw [← this]
          exact_mod_cast hp22_le_u2
        have hnat_le : p ^ 11 ≤ U_nat := by nlinarith
        rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp [P, U]
        exact_mod_cast hnat_le
      have hP_eleven_sub : P ^ (11 * (1 - ε)) ≤ U ^ (1 - ε) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hP_pos) 11)
          hP11_le_U (by linarith : 0 ≤ 1 - ε)
        rwa [← Real.rpow_mul (le_of_lt hP_pos)] at h1
      have hP_alpha : P ^ α ≤ K_abc * (X ^ (1 + ε)) := by
        have hP_pow_pos : 0 < P ^ (1 + ε) := Real.rpow_pos_of_pos hP_pos _
        apply le_of_mul_le_mul_right _ hP_pow_pos
        have hP_split : P ^ α * P ^ (1 + ε) = P ^ (11 * (1 - ε)) := by
          rw [← Real.rpow_add hP_pos]; congr 1; dsimp [α]; ring
        rw [hP_split]
        exact le_trans hP_eleven_sub hU_one_sub
      have hP_b2 := rpow_bound_transfer hP_ge_one hX hK_abc_pos hα_pos
        hexp_ratio hP_alpha
      calc
        P ≤ C_case2 * X ^ ((1 : ℝ) / 10 + η) := hP_b2
        _ ≤ max 4 C_case2 * X ^ ((1 : ℝ) / 10 + η) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nonneg

/-- **Sharpened Second-Layer Prime-Value Counting Bound `S_2(X) = O_η(X^{1/10 + η})`**:
Assuming `AbcConjecture` alone, for every `η > 0`, there exists `C > 0` such that for all `X ≥ 1`,
`S_2(X) ≤ C · X^{1/10 + η}`, upgrading `O(X^{6/11})` (`Lemma 12`) and halving `E_4(X) = O_η(X^{1/5 + η})`
(`Lemma 5(ii)` of `arXiv:2603.29970v3`). -/
theorem abc_second_layer_prime_value_count_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 1 ≤ X →
        (tauLayerPrimeValueCount τ 2 X : ℝ) ≤ C * X ^ ((1 : ℝ) / 10 + η) := by
  rcases abc_second_layer_base_prime_bound hAbc hH η hη with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hB0 : 0 ≤ C * X ^ ((1 : ℝ) / 10 + η) :=
    mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg hX0 _)
  exact layer_count_le_of_prime_base_bound hX0 hB0 (hC X hX)

/-! ## Upgrade of `Theorem 1` (`S(X) = O(X^{1/2} log X)` and `O_ε(X^{1/2 + ε})`) -/

/-- Asymptotic tail bound on layers `k > K` with logarithmic layer cutoff `log X / (2 log 2)`. -/
def XiongHigherLayerBound (τ : ℕ → ℤ) (K : ℕ) (θ : ℝ) : Prop :=
  ∃ X_min C_tail : ℝ, 2 ≤ X_min ∧ 0 < C_tail ∧
    ∀ X : ℝ, X_min ≤ X →
      (∀ k : ℕ, K < k → (tauLayerPrimeValueCount τ k X : ℝ) ≤ C_tail * X ^ θ) ∧
      (∀ k : ℕ, Real.log X / (2 * Real.log 2) ≤ (k : ℝ) →
        tauLayerPrimeValueCount τ k X = 0)

/-- `Proposition 9` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) / Xiong (`arXiv:2311.12073v4`,
`Proposition 5.4`): `O(X^{1/2})` on layers `k ≥ 3` with vanishing above `log X / (2 log 2)`. -/
abbrev XiongPropositionNine (τ : ℕ → ℤ) : Prop :=
  XiongHigherLayerBound τ 2 ((1 : ℝ) / 2)

/-- Requiring Xiong's bound only above a higher cutoff `K₂ ≥ K₁` is strictly weaker. -/
lemma xiongHigherLayerBound_mono_cutoff {τ : ℕ → ℤ} {K_low K_high : ℕ} {θ : ℝ}
    (hK : K_low ≤ K_high) (h : XiongHigherLayerBound τ K_low θ) :
    XiongHigherLayerBound τ K_high θ := by
  rcases h with ⟨X_min, C_tail, hX_min, hC_tail, hbound⟩
  refine ⟨X_min, C_tail, hX_min, hC_tail, fun X hX ↦ ?_⟩
  rcases hbound X hX with ⟨hlayer, hvanish⟩
  exact ⟨fun k hk ↦ hlayer k (lt_of_le_of_lt hK hk), hvanish⟩

private lemma exists_low_layers_sum_bound
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (K : ℕ) {θ : ℝ} (hθ : (2 : ℝ) / 9 < θ) :
    ∃ C_low : ℝ, 0 < C_low ∧
      ∀ X : ℝ, 1 ≤ X →
        (∑ k ∈ Finset.Icc 1 K, (tauLayerPrimeValueCount τ k X : ℝ)) ≤ C_low * X ^ θ := by
  induction K with
  | zero =>
    refine ⟨1, by norm_num, fun X hX ↦ ?_⟩
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) θ)
  | succ K ih =>
    rcases ih with ⟨C_prev, hC_prev_pos, hC_prev⟩
    set η : ℝ := (θ - (2 : ℝ) / 9) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hexp_le : (2 : ℝ) / 9 + η ≤ θ := by dsimp [η]; linarith
    rcases abc_all_layers_prime_value_count_bound hAbc hH (K + 1) (by omega) η hη_pos
      with ⟨C_cur, hC_cur_pos, hC_cur⟩
    refine ⟨C_prev + C_cur, add_pos hC_prev_pos hC_cur_pos, fun X hX ↦ ?_⟩
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hcur_le : (tauLayerPrimeValueCount τ (K + 1) X : ℝ) ≤ C_cur * X ^ θ := by
      calc
        (tauLayerPrimeValueCount τ (K + 1) X : ℝ)
            ≤ C_cur * X ^ ((2 : ℝ) / 9 + η) := hC_cur X hX
        _ ≤ C_cur * X ^ θ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX hexp_le) (le_of_lt hC_cur_pos)
    have hprev_le := hC_prev X hX
    linarith

/-- **General Cutoff-`K` Exponent-Transfer Theorem**:
Because `AbcConjecture` alone bounds every fixed layer `1 ≤ k ≤ K` by `O_{k, η}(X^{2/9 + η})`, any
tail bound `O(X^θ)` (`θ > 2/9`) on layers `k > K` transfers directly to
`S(X) ≤ C · X^θ · log X`. -/
theorem tauPrimeValueCount_upper_of_abc_and_tail
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    (hPar : IsOddSquareParitySeq τ)
    (hNoUnit : NoUnitValuesAfterOne τ)
    (K : ℕ) {θ : ℝ} (hθ : (2 : ℝ) / 9 < θ)
    (hTail : XiongHigherLayerBound τ K θ) :
    ∃ X_start C_total : ℝ, 2 ≤ X_start ∧ 0 < C_total ∧
      ∀ X : ℝ, X_start ≤ X →
        (tauPrimeValueCount τ X : ℝ) ≤ C_total * X ^ θ * Real.log X := by
  classical
  rcases exists_low_layers_sum_bound hAbc hH K hθ with ⟨C_low, hC_low_pos, hC_low⟩
  rcases hTail with ⟨X_min, C_tail, hX_min, hC_tail_pos, hTail_bound⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_total : ℝ :=
    (1 + C_low + C_tail) / Real.log 2 + C_tail / (2 * Real.log 2)
  have hC_total_pos : 0 < C_total := by
    dsimp [C_total]
    positivity
  refine ⟨X_min, C_total, hX_min, hC_total_pos, fun X hX ↦ ?_⟩
  have hX_ge_two : 2 ≤ X := le_trans hX_min hX
  have hX_ge_one : 1 ≤ X := by linarith
  have hlogX_ge : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) hX_ge_two
  have hlog_ratio_ge_one : 1 ≤ Real.log X / Real.log 2 :=
    (one_le_div hlog2_pos).mpr hlogX_ge
  have hXθ_ge_one : 1 ≤ X ^ θ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX_ge_one (by linarith : (0 : ℝ) ≤ θ)
  rcases hTail_bound X hX with ⟨hlayer_tail, hvanish_tail⟩
  set L : ℝ := Real.log X / (2 * Real.log 2)
  have hL_pos : 0 < L := div_pos (lt_of_lt_of_le hlog2_pos hlogX_ge) (by linarith)
  set M : ℕ := ⌊L⌋₊ + 1
  -- Every prime `ℓ ∈ tauPrimeValueFinset τ X` is either `2` or in some layer `1 ≤ k ≤ max K M`.
  have hsub : tauPrimeValueFinset τ X ⊆
      insert 2 ((Finset.Icc 1 (max K M)).biUnion (fun k ↦ tauLayerPrimeValueFinset τ k X)) := by
    intro ℓ hℓ_mem
    unfold tauPrimeValueFinset at hℓ_mem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ_mem
    rcases hℓ_mem with ⟨⟨hℓ1, hℓ_fl⟩, hℓ_prime, n, hn1, hval⟩
    rcases hℓ_prime.eq_two_or_odd' with rfl | hℓ_odd
    · exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rcases prime_value_implies_odd_prime_even_pow hH hPar hNoUnit hn1 hℓ_prime hℓ_odd hval
        with ⟨p, k, hp_prime, _, hk1, rfl⟩
      have hℓ_in_k : ℓ ∈ tauLayerPrimeValueFinset τ k X := by
        unfold tauLayerPrimeValueFinset
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hℓ1, hℓ_fl⟩, hℓ_prime, p, hp_prime, hval⟩
      have hcount_pos : 0 < tauLayerPrimeValueCount τ k X :=
        Finset.card_pos.mpr ⟨ℓ, hℓ_in_k⟩
      have hk_lt_L : (k : ℝ) < L := by
        by_contra hge
        have h0 := hvanish_tail k (le_of_not_gt hge)
        omega
      have hk_le_M : k ≤ M := by
        have hM_gt : L < (M : ℝ) := by
          dsimp [M]
          push_cast
          exact Nat.lt_floor_add_one L
        have hlt_nat : (k : ℝ) < (M : ℝ) := lt_trans hk_lt_L hM_gt
        exact le_of_lt (by exact_mod_cast hlt_nat)
      rw [Finset.mem_biUnion]
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_trans hk_le_M (le_max_right K M)⟩, hℓ_in_k⟩
  have hcard_split :
      tauPrimeValueCount τ X ≤
        1 + (∑ k ∈ Finset.Icc 1 K, tauLayerPrimeValueCount τ k X) +
          (∑ k ∈ Finset.Icc (K + 1) (max K M), tauLayerPrimeValueCount τ k X) := by
    have hc1 : tauPrimeValueCount τ X ≤
        1 + ∑ k ∈ Finset.Icc 1 (max K M), tauLayerPrimeValueCount τ k X := by
      unfold tauPrimeValueCount tauLayerPrimeValueCount
      calc
        (tauPrimeValueFinset τ X).card
            ≤ (insert 2 ((Finset.Icc 1 (max K M)).biUnion
                (fun k ↦ tauLayerPrimeValueFinset τ k X))).card :=
              Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 (max K M)).biUnion
              (fun k ↦ tauLayerPrimeValueFinset τ k X)).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ (∑ k ∈ Finset.Icc 1 (max K M), (tauLayerPrimeValueFinset τ k X).card) + 1 :=
              Nat.add_le_add_right Finset.card_biUnion_le 1
        _ = 1 + ∑ k ∈ Finset.Icc 1 (max K M), (tauLayerPrimeValueFinset τ k X).card :=
              Nat.add_comm _ 1
    have hunion : Finset.Icc 1 (max K M) =
        Finset.Icc 1 K ∪ Finset.Icc (K + 1) (max K M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (max K M)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    rw [hunion, Finset.sum_union hdisj] at hc1
    omega
  -- Bound the tail sum in `ℝ`
  have htail_sum :
      (∑ k ∈ Finset.Icc (K + 1) (max K M), (tauLayerPrimeValueCount τ k X : ℝ)) ≤
        (L + 1) * (C_tail * X ^ θ) := by
    have hterm_le :
        ∀ k ∈ Finset.Icc (K + 1) (max K M),
          (tauLayerPrimeValueCount τ k X : ℝ) ≤ C_tail * X ^ θ := by
      intro k hk
      exact hlayer_tail k (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hcard_tail : ((Finset.Icc (K + 1) (max K M)).card : ℝ) ≤ L + 1 := by
      have hc_nat : (Finset.Icc (K + 1) (max K M)).card ≤ M := by
        simp only [Nat.card_Icc]
        omega
      calc
        ((Finset.Icc (K + 1) (max K M)).card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hc_nat
        _ = (⌊L⌋₊ : ℝ) + 1 := by dsimp [M]; push_cast; rfl
        _ ≤ L + 1 := by linarith [Nat.floor_le (le_of_lt hL_pos)]
    calc
      (∑ k ∈ Finset.Icc (K + 1) (max K M), (tauLayerPrimeValueCount τ k X : ℝ))
          ≤ ∑ _k ∈ Finset.Icc (K + 1) (max K M), (C_tail * X ^ θ) :=
            Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc (K + 1) (max K M)).card : ℝ) * (C_tail * X ^ θ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L + 1) * (C_tail * X ^ θ) :=
            mul_le_mul_of_nonneg_right hcard_tail
              (mul_nonneg (le_of_lt hC_tail_pos) (by linarith))
  have hlow_sum := hC_low X hX_ge_one
  have hcast_split :
      (tauPrimeValueCount τ X : ℝ) ≤
        1 + (∑ k ∈ Finset.Icc 1 K, (tauLayerPrimeValueCount τ k X : ℝ)) +
          (∑ k ∈ Finset.Icc (K + 1) (max K M), (tauLayerPrimeValueCount τ k X : ℝ)) := by
    exact_mod_cast hcard_split
  have h1_bound : (1 : ℝ) ≤ (1 / Real.log 2) * X ^ θ * Real.log X := by
    have : (1 : ℝ) ≤ X ^ θ * (Real.log X / Real.log 2) :=
      one_le_mul_of_one_le_of_one_le hXθ_ge_one hlog_ratio_ge_one
    calc
      (1 : ℝ) ≤ X ^ θ * (Real.log X / Real.log 2) := this
      _ = (1 / Real.log 2) * X ^ θ * Real.log X := by ring
  have hlow_log : C_low * X ^ θ ≤ (C_low / Real.log 2) * X ^ θ * Real.log X := by
    calc
      C_low * X ^ θ = (C_low * X ^ θ) * 1 := by ring
      _ ≤ (C_low * X ^ θ) * (Real.log X / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_ratio_ge_one (by positivity)
      _ = (C_low / Real.log 2) * X ^ θ * Real.log X := by ring
  have htail_log : (L + 1) * (C_tail * X ^ θ) ≤
      (C_tail / Real.log 2 + C_tail / (2 * Real.log 2)) * X ^ θ * Real.log X := by
    have h1 : 1 * (C_tail * X ^ θ) ≤ (C_tail / Real.log 2) * X ^ θ * Real.log X := by
      calc
        1 * (C_tail * X ^ θ) = (C_tail * X ^ θ) * 1 := by ring
        _ ≤ (C_tail * X ^ θ) * (Real.log X / Real.log 2) :=
              mul_le_mul_of_nonneg_left hlog_ratio_ge_one (by positivity)
        _ = (C_tail / Real.log 2) * X ^ θ * Real.log X := by ring
    have h2 : L * (C_tail * X ^ θ) = (C_tail / (2 * Real.log 2)) * X ^ θ * Real.log X := by
      dsimp [L]
      ring
    linarith
  calc
    (tauPrimeValueCount τ X : ℝ)
        ≤ 1 + C_low * X ^ θ + (L + 1) * (C_tail * X ^ θ) := by linarith
    _ ≤ (1 / Real.log 2) * X ^ θ * Real.log X +
          (C_low / Real.log 2) * X ^ θ * Real.log X +
          (C_tail / Real.log 2 + C_tail / (2 * Real.log 2)) * X ^ θ * Real.log X := by
          linarith
    _ = C_total * X ^ θ * Real.log X := by
          dsimp [C_total]
          ring

/-- **Upgraded Theorem One for `ramanujanTau` (`S(X) = O(X^{1/2} log X)`)**:
Under the hypotheses of `Theorem 1` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) — with
`Proposition 6` discharged unconditionally on canonical `ramanujanTau` and `Proposition 9` used
only on layers `k ≥ 4` — `S(X) = O(X^{1/2} log X)`. -/
theorem ramanujanTau_theorem_one_log_upgrade
    (hAbc : AbcConjecture)
    (hH : IsWeightTwelveHeckeEigenSeq ramanujanTau)
    (hNoUnit : NoUnitValuesAfterOne ramanujanTau)
    (hXiong : XiongPropositionNine ramanujanTau) :
    ∃ X_start C_total : ℝ, 2 ≤ X_start ∧ 0 < C_total ∧
      ∀ X : ℝ, X_start ≤ X →
        (tauPrimeValueCount ramanujanTau X : ℝ) ≤
          C_total * X ^ ((1 : ℝ) / 2) * Real.log X := by
  have hTail3 : XiongHigherLayerBound ramanujanTau 3 ((1 : ℝ) / 2) :=
    xiongHigherLayerBound_mono_cutoff (by omega : 2 ≤ 3) hXiong
  exact tauPrimeValueCount_upper_of_abc_and_tail hAbc hH isOddSquareParitySeq_ramanujanTau
    hNoUnit 3 (by norm_num : (2 : ℝ) / 9 < (1 : ℝ) / 2) hTail3

/-- **Upgraded Theorem One Pure-Power Bound (`S(X) = O_ε(X^{1/2 + ε})`, Strictly Beating `O(X^{13/22})`)**:
Under the hypotheses of `Theorem 1` of `arXiv:2603.29970v3`, for every `ε > 0` (for example
`ε = 1/22` giving `O(X^{6/11})`, or any `0 < ε < 1/11`), `S(X) = O_ε(X^{1/2 + ε})`. -/
theorem ramanujanTau_theorem_one_rpow_upgrade
    (hAbc : AbcConjecture)
    (hH : IsWeightTwelveHeckeEigenSeq ramanujanTau)
    (hNoUnit : NoUnitValuesAfterOne ramanujanTau)
    (hXiong : XiongPropositionNine ramanujanTau)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X_start C_pow : ℝ, 2 ≤ X_start ∧ 0 < C_pow ∧
      ∀ X : ℝ, X_start ≤ X →
        (tauPrimeValueCount ramanujanTau X : ℝ) ≤
          C_pow * X ^ ((1 : ℝ) / 2 + ε) := by
  rcases ramanujanTau_theorem_one_log_upgrade hAbc hH hNoUnit hXiong
    with ⟨X_start, C_total, hX_start, hC_total, hbound⟩
  refine ⟨X_start, C_total / ε, hX_start, div_pos hC_total hε, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (le_trans hX_start hX)
  have hlog_le : Real.log X ≤ (1 / ε) * (X ^ ε) := by
    have hXε_pos : 0 < X ^ ε := Real.rpow_pos_of_pos hX_pos ε
    have h1 : Real.log (X ^ ε) ≤ X ^ ε - 1 := Real.log_le_sub_one_of_pos hXε_pos
    rw [Real.log_rpow hX_pos ε] at h1
    have h2 : Real.log X * ε ≤ X ^ ε := by linarith
    exact (le_div_iff₀ hε).mpr h2 |>.trans_eq (by ring)
  calc
    (tauPrimeValueCount ramanujanTau X : ℝ)
        ≤ C_total * X ^ ((1 : ℝ) / 2) * Real.log X := hbound X hX
    _ ≤ C_total * X ^ ((1 : ℝ) / 2) * ((1 / ε) * (X ^ ε)) :=
          mul_le_mul_of_nonneg_left hlog_le
            (mul_nonneg (le_of_lt hC_total) (Real.rpow_nonneg (le_of_lt hX_pos) _))
    _ = (C_total / ε) * (X ^ ((1 : ℝ) / 2) * X ^ ε) := by ring
    _ = (C_total / ε) * X ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add hX_pos]

end TruthMines.RamanujanTauPrimeValuesAndAbcBounds
