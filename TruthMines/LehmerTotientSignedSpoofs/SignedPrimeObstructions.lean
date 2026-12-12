import TruthMines.LehmerTotientSignedSpoofs.Defs

/-!
# Universal Index Positivity, Oddness, and the Signed Lieuwens Mod-3 Dichotomy

Molnar and Singh (`arXiv:2409.17076v2`, November 17, 2025, Section 5) asked whether there exists any
`k`-Lehmer factorization `k · ∏_{x ∈ F} (x - 1) = (∏_{x ∈ F} x) - 1` consisting of distinct signed
primes `x ∈ {±p : p prime}` with `k ≠ 1`.

This module establishes the universal arithmetic and modular obstructions governing any such
signed-prime `k`-Lehmer factorization `(F, k)` (`k ≠ 1`):

* **Exclusion of `±2` (`distinctSignedPrimeLehmer_odd_and_ge_three`)**:
  Neither `2` nor `-2` can occur in `F`; every base `x ∈ F` is an odd signed prime (`3 ≤ x.natAbs`,
  `x.natAbs % 2 = 1`).
* **Pairwise Base-Shift Coprimality (`distinctSignedPrimeLehmer_not_dvd_sub_one`)**:
  For all `x, y ∈ F`, `¬ ((x.natAbs : ℤ) ∣ (y - 1))`; in particular, the positive prime bases
  `posPrimes F` form a mutual C-sequence (`∀ p ∈ posPrimes F, ∀ q ∈ posPrimes F, ¬ (p ∣ q - 1)`).
* **Universal Index Positivity (`distinctSignedPrimeLehmer_index_ge_two`)**:
  Because `x` and `x - 1` share the same strict sign for every integer `|x| ≥ 3`, `k ≤ 0` is
  universally impossible across all cardinalities `|F| ≥ 1`, forcing `2 ≤ k` and `k * Q_abs ≤
  P_abs + 1` (with `k * Q_abs = P_abs - 1` when `|negPrimes F|` is even).
* **Signed Lieuwens Mod-3 Dichotomy (`distinctSignedPrimeLehmer_mod_three_dichotomy`)**:
  Whenever `3 ∈ F` or `-3 ∈ F`, every base `x ∈ F` with `x.natAbs ≠ 3` satisfies `x % 3 = 2`
  (`(x - 1) % 3 = 1`). Consequently:
  1. If **exactly one** of `+3, -3` lies in `F`, then `k % 3 = 1` and hence `4 ≤ k` (extending
     Lieuwens's 1970 theorem from positive Lehmer numbers to arbitrary signed-prime factorizations).
  2. If **both** `+3 ∈ F` and `-3 ∈ F`, then `k % 3 = 2` (excluding `k = 3`, while collapsing their
     combined Euler factor to `9 / 8`).
-/

set_option autoImplicit false

namespace TruthMines.LehmerTotientSignedSpoofs

/-- Positive prime bases `{ p ∈ ℕ | (p : ℤ) ∈ F }` of a signed-prime set `F`. -/
def posPrimes (F : Finset ℤ) : Finset ℕ :=
  (F.filter (fun x => 0 < x)).image Int.natAbs

/-- Negative prime base magnitudes `{ q ∈ ℕ | -(q : ℤ) ∈ F }` of a signed-prime set `F`. -/
def negPrimes (F : Finset ℤ) : Finset ℕ :=
  (F.filter (fun x => x < 0)).image Int.natAbs

/-- Unsigned base product `(∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, q)`. -/
def absBaseProd (F : Finset ℤ) : ℕ :=
  (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, q)

/-- Unsigned shifted product `(∏ p ∈ posPrimes F, (p - 1)) * (∏ q ∈ negPrimes F, (q + 1))`. -/
def absShiftProd (F : Finset ℤ) : ℕ :=
  (∏ p ∈ posPrimes F, (p - 1)) * (∏ q ∈ negPrimes F, (q + 1))

/-- **Exclusion of `±2`**:
In any distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`, every base `x ∈ F`
has odd prime magnitude `3 ≤ x.natAbs` (`x.natAbs % 2 = 1`). -/
theorem distinctSignedPrimeLehmer_odd_and_ge_three {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) (hk : k ≠ 1) :
    ∀ x ∈ F, 3 ≤ x.natAbs ∧ x.natAbs % 2 = 1 := by
  obtain ⟨hne, hprimes, heq⟩ := hL
  have hno2 : ∀ x₀ ∈ F, x₀.natAbs ≠ 2 := by
    intro x₀ hx₀ h2
    have hx₀_dvd : (2 : ℤ) ∣ ∏ x ∈ F, x := by
      have hcases : x₀ = 2 ∨ x₀ = -2 := by omega
      have h1 : (2 : ℤ) ∣ x₀ := by
        rcases hcases with rfl | rfl
        · exact ⟨1, by ring⟩
        · exact ⟨-1, by ring⟩
      exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hx₀)
    have hrhs_odd : ((∏ x ∈ F, x) - 1) % 2 ≠ 0 := by
      rcases hx₀_dvd with ⟨m, hm⟩; omega
    have hall_sub_odd : ∀ y ∈ F, (y - 1) % 2 ≠ 0 := by
      intro y hy hmod0
      have hd1 : (2 : ℤ) ∣ (y - 1) := Int.dvd_of_emod_eq_zero hmod0
      have hd2 : (2 : ℤ) ∣ k * (∏ x ∈ F, (x - 1)) :=
        dvd_mul_of_dvd_right (dvd_trans hd1 (Finset.dvd_prod_of_mem (fun x => x - 1) hy)) k
      rw [heq] at hd2
      rcases hd2 with ⟨m, hm⟩
      omega
    have hsub_pm2 : F ⊆ {2, -2} := by
      intro y hy
      have hy_even_abs : 2 ∣ y.natAbs := by
        have h1 := hall_sub_odd y hy
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hy_prime : y.natAbs.Prime := hprimes y hy
      have hy_abs2 : y.natAbs = 2 :=
        (((Nat.dvd_prime hy_prime).mp hy_even_abs).resolve_left (by decide)).symm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    by_cases hpos2 : (2 : ℤ) ∈ F <;> by_cases hneg2 : (-2 : ℤ) ∈ F
    · have hF_eq : F = {2, -2} := by
        apply Finset.Subset.antisymm hsub_pm2
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      subst hF_eq
      rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide)] at heq
      omega
    · have hF_eq : F = {2} := by
        ext z
        simp only [Finset.mem_singleton]
        constructor
        · intro hz
          have h := hsub_pm2 hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · rfl
          · exact False.elim (hneg2 hz)
        · rintro rfl; exact hpos2
      subst hF_eq
      simp at heq
      exact hk heq
    · have hF_eq : F = {-2} := by
        ext z
        simp only [Finset.mem_singleton]
        constructor
        · intro hz
          have h := hsub_pm2 hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact False.elim (hpos2 hz)
          · rfl
        · rintro rfl; exact hneg2
      subst hF_eq
      simp at heq
      omega
    · rcases hne with ⟨z, hz⟩
      have h := hsub_pm2 hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hpos2 hz
      · exact hneg2 hz
  intro x hx
  have hp : x.natAbs.Prime := hprimes x hx
  have hne2 : x.natAbs ≠ 2 := hno2 x hx
  have hge2 : 2 ≤ x.natAbs := hp.two_le
  have hodd : x.natAbs % 2 = 1 := by
    by_contra hev
    have hd2 : 2 ∣ x.natAbs := Nat.dvd_of_mod_eq_zero (by omega)
    have heq2 : 2 = x.natAbs := ((Nat.dvd_prime hp).mp hd2).resolve_left (by decide)
    exact hne2 heq2.symm
  exact ⟨by omega, hodd⟩

/-- **Pairwise Base-Shift Coprimality**:
In any signed-prime `k`-Lehmer factorization `(F, k)`, no base magnitude `x.natAbs` divides `y - 1`
for any `x, y ∈ F`. -/
theorem distinctSignedPrimeLehmer_not_dvd_sub_one {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) {x y : ℤ} (hx : x ∈ F) (hy : y ∈ F) :
    ¬ ((x.natAbs : ℤ) ∣ (y - 1)) := by
  intro hdvd
  obtain ⟨_, hprimes, heq⟩ := hL
  have hp : x.natAbs.Prime := hprimes x hx
  have hd_prod : (x.natAbs : ℤ) ∣ ∏ z ∈ F, z := by
    have h1 : (x.natAbs : ℤ) ∣ x := by
      rcases Int.natAbs_eq x with hx_eq | hx_eq
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hx)
  have hd_sub : (x.natAbs : ℤ) ∣ (∏ z ∈ F, z) - 1 := by
    rw [← heq]
    exact dvd_mul_of_dvd_right (dvd_trans hdvd (Finset.dvd_prod_of_mem (fun z => z - 1) hy)) k
  have hd_one : (x.natAbs : ℤ) ∣ 1 := by
    have hdiff := dvd_sub hd_prod hd_sub
    simpa using hdiff
  rcases hd_one with ⟨c, hc⟩
  have hmul : x.natAbs * c.natAbs = 1 := by
    have h := congrArg Int.natAbs hc
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at h
    exact h.symm
  exact hp.not_dvd_one ⟨c.natAbs, hmul.symm⟩

theorem mem_posPrimes_iff {F : Finset ℤ} {p : ℕ} :
    p ∈ posPrimes F ↔ 0 < p ∧ (p : ℤ) ∈ F := by
  unfold posPrimes
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxF, hx_pos⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (le_of_lt hx_pos)
    rwa [hx_eq]
  · rintro ⟨hp_pos, hpF⟩
    exact ⟨(p : ℤ), ⟨hpF, by omega⟩, Int.natAbs_natCast p⟩

theorem mem_negPrimes_iff {F : Finset ℤ} {q : ℕ} :
    q ∈ negPrimes F ↔ 0 < q ∧ -(q : ℤ) ∈ F := by
  unfold negPrimes
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxF, hx_neg⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have hx_eq : -(x.natAbs : ℤ) = x := by omega
    rwa [hx_eq]
  · rintro ⟨hq_pos, hqF⟩
    exact ⟨-(q : ℤ), ⟨hqF, by omega⟩, by simp⟩

/-- Exact cardinality and signed product decomposition of `F` into `posPrimes F` and `negPrimes F`. -/
theorem signed_partition_card_and_prods {F : Finset ℤ} (hno0 : ∀ x ∈ F, x ≠ 0) :
    F.card = (posPrimes F).card + (negPrimes F).card ∧
      (∏ x ∈ F, x) = (-1 : ℤ) ^ (negPrimes F).card * (absBaseProd F : ℤ) ∧
      (∏ x ∈ F, (x - 1)) = (-1 : ℤ) ^ (negPrimes F).card * (absShiftProd F : ℤ) := by
  let Fp := F.filter (fun x => 0 < x)
  let Fn := F.filter (fun x => x < 0)
  have hdisj : Disjoint Fp Fn := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; omega
  have hunion : F = Fp ∪ Fn := by
    ext x
    simp only [Fp, Fn, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hnz := hno0 x hx
      by_cases hp : 0 < x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hinj_p : Set.InjOn Int.natAbs (Fp : Set ℤ) := by
    intro x hx y hy hEq
    have hx_pos : 0 < x := (Finset.mem_filter.mp hx).2
    have hy_pos : 0 < y := (Finset.mem_filter.mp hy).2
    omega
  have hinj_n : Set.InjOn Int.natAbs (Fn : Set ℤ) := by
    intro x hx y hy hEq
    have hx_neg : x < 0 := (Finset.mem_filter.mp hx).2
    have hy_neg : y < 0 := (Finset.mem_filter.mp hy).2
    omega
  have hcard : F.card = (posPrimes F).card + (negPrimes F).card := by
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj]
    unfold posPrimes negPrimes
    rw [Finset.card_image_of_injOn hinj_p, Finset.card_image_of_injOn hinj_n]
  have hprod_p1 : (∏ x ∈ Fp, x) = ((∏ p ∈ posPrimes F, p : ℕ) : ℤ) := by
    unfold posPrimes
    rw [Nat.cast_prod, Finset.prod_image hinj_p]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hpos : 0 < x := (Finset.mem_filter.mp hx).2
    omega
  have hprod_p2 : (∏ x ∈ Fp, (x - 1)) = ((∏ p ∈ posPrimes F, (p - 1) : ℕ) : ℤ) := by
    unfold posPrimes
    rw [Nat.cast_prod, Finset.prod_image hinj_p]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hpos : 0 < x := (Finset.mem_filter.mp hx).2
    omega
  have hprod_n1 : (∏ x ∈ Fn, x) =
      (-1 : ℤ) ^ (negPrimes F).card * ((∏ q ∈ negPrimes F, q : ℕ) : ℤ) := by
    unfold negPrimes
    rw [Finset.card_image_of_injOn hinj_n, Nat.cast_prod, Finset.prod_image hinj_n]
    have h1 : ∀ x ∈ Fn, x = (-1 : ℤ) * (x.natAbs : ℤ) := by
      intro x hx
      have hneg : x < 0 := (Finset.mem_filter.mp hx).2
      omega
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_n2 : (∏ x ∈ Fn, (x - 1)) =
      (-1 : ℤ) ^ (negPrimes F).card * ((∏ q ∈ negPrimes F, (q + 1) : ℕ) : ℤ) := by
    unfold negPrimes
    rw [Finset.card_image_of_injOn hinj_n, Nat.cast_prod, Finset.prod_image hinj_n]
    have h1 : ∀ x ∈ Fn, x - 1 = (-1 : ℤ) * ((x.natAbs + 1 : ℕ) : ℤ) := by
      intro x hx
      have hneg : x < 0 := (Finset.mem_filter.mp hx).2
      have habs : (x.natAbs : ℤ) = -x := by omega
      rw [Nat.cast_add, Nat.cast_one, habs]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨hcard, ?_, ?_⟩
  · conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj, hprod_p1, hprod_n1]
    unfold absBaseProd
    push_cast
    ring
  · conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj, hprod_p2, hprod_n2]
    unfold absShiftProd
    push_cast
    ring

/-- **Universal Index Positivity (`2 ≤ k`) and Absolute Euler Inequality**:
In any distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`, `2 ≤ k` holds
unconditionally (`k ≤ 0` has zero solutions for all `|F| ≥ 1`), and
`k * (absShiftProd F : ℤ) ≤ (absBaseProd F : ℤ) + 1` (with equality `k * absShiftProd F =
absBaseProd F - 1` whenever `(negPrimes F).card` is even). -/
theorem distinctSignedPrimeLehmer_index_ge_two {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) (hk : k ≠ 1) :
    2 ≤ k ∧
      k * (absShiftProd F : ℤ) ≤ (absBaseProd F : ℤ) + 1 ∧
      (Even (negPrimes F).card → k * (absShiftProd F : ℤ) = (absBaseProd F : ℤ) - 1) ∧
      (Odd (negPrimes F).card → k * (absShiftProd F : ℤ) = (absBaseProd F : ℤ) + 1) := by
  have hodd := distinctSignedPrimeLehmer_odd_and_ge_three hL hk
  have hno0 : ∀ x ∈ F, x ≠ 0 := by
    intro x hx; have := (hodd x hx).1; omega
  obtain ⟨hcard, hp_prod, hq_prod⟩ := signed_partition_card_and_prods hno0
  have hP_ge3 : 3 ≤ absBaseProd F := by
    rcases hL.1 with ⟨x₀, hx₀⟩
    have hx₀_ge3 : 3 ≤ x₀.natAbs := (hodd x₀ hx₀).1
    have hP_pos : 1 ≤ absBaseProd F := by
      unfold absBaseProd
      refine Nat.mul_pos ?_ ?_
      · exact Finset.prod_pos fun p hp => (mem_posPrimes_iff.mp hp).1
      · exact Finset.prod_pos fun q hq => (mem_negPrimes_iff.mp hq).1
    by_cases hx_pos : 0 < x₀
    · have hmem : x₀.natAbs ∈ posPrimes F :=
        mem_posPrimes_iff.mpr ⟨by omega, by rwa [Int.natAbs_of_nonneg (le_of_lt hx_pos)]⟩
      have hdvd : x₀.natAbs ∣ absBaseProd F :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hmem) _
      exact le_trans hx₀_ge3 (Nat.le_of_dvd (by omega) hdvd)
    · have hEq : -(x₀.natAbs : ℤ) = x₀ := by omega
      have hmem : x₀.natAbs ∈ negPrimes F :=
        mem_negPrimes_iff.mpr ⟨by omega, by rwa [hEq]⟩
      have hdvd : x₀.natAbs ∣ absBaseProd F :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) _
      exact le_trans hx₀_ge3 (Nat.le_of_dvd (by omega) hdvd)
  have hQ_ge2 : 2 ≤ absShiftProd F := by
    rcases hL.1 with ⟨x₀, hx₀⟩
    have hx₀_ge3 : 3 ≤ x₀.natAbs := (hodd x₀ hx₀).1
    have hQ_pos : 1 ≤ absShiftProd F := by
      unfold absShiftProd
      refine Nat.mul_pos ?_ ?_
      · refine Finset.prod_pos fun p hp => ?_
        have hpF := (mem_posPrimes_iff.mp hp).2
        have h3 := (hodd (p : ℤ) hpF).1
        simp only [Int.natAbs_natCast] at h3; omega
      · exact Finset.prod_pos fun q _ => by omega
    by_cases hx_pos : 0 < x₀
    · have hmem : x₀.natAbs ∈ posPrimes F :=
        mem_posPrimes_iff.mpr ⟨by omega, by rwa [Int.natAbs_of_nonneg (le_of_lt hx_pos)]⟩
      have hdvd : (x₀.natAbs - 1) ∣ absShiftProd F :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun p => p - 1) hmem) _
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hEq : -(x₀.natAbs : ℤ) = x₀ := by omega
      have hmem : x₀.natAbs ∈ negPrimes F :=
        mem_negPrimes_iff.mpr ⟨by omega, by rwa [hEq]⟩
      have hdvd : (x₀.natAbs + 1) ∣ absShiftProd F :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q + 1) hmem) _
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have heq := hL.2.2
  rw [hp_prod, hq_prod] at heq
  rcases Nat.even_or_odd (negPrimes F).card with hev | hod
  · have hs : (-1 : ℤ) ^ (negPrimes F).card = 1 := hev.neg_one_pow
    rw [hs, one_mul, one_mul] at heq
    have hk_pos : 1 ≤ k := by
      by_contra hle0
      have hk0 : k ≤ 0 := by omega
      have h1 : k * (absShiftProd F : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk0 (by omega)
      omega
    refine ⟨by omega, by omega, fun _ => heq, fun ho => False.elim ((Nat.not_odd_iff_even.mpr hev) ho)⟩
  · have hs : (-1 : ℤ) ^ (negPrimes F).card = -1 := hod.neg_one_pow
    rw [hs] at heq
    have heq' : k * (absShiftProd F : ℤ) = (absBaseProd F : ℤ) + 1 := by linarith
    have hk_pos : 1 ≤ k := by
      by_contra hle0
      have hk0 : k ≤ 0 := by omega
      have h1 : k * (absShiftProd F : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk0 (by omega)
      omega
    refine ⟨by omega, by omega, fun he => False.elim ((Nat.not_odd_iff_even.mpr he) hod), fun _ => heq'⟩

private theorem finset_prod_emod_eq_one {α : Type*} (s : Finset α) (f : α → ℤ)
    (m : ℤ) (hm : 1 < m) (h1 : ∀ a ∈ s, f a % m = 1) :
    (∏ a ∈ s, f a) % m = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Int.emod_eq_of_lt zero_le_one hm
  | @insert x s hnot ih =>
    rw [Finset.prod_insert hnot, Int.mul_emod]
    rw [h1 x (Finset.mem_insert_self x s), ih (fun a ha => h1 a (Finset.mem_insert_of_mem ha))]
    simp only [one_mul]
    exact Int.emod_eq_of_lt zero_le_one hm

/-- **Signed Lieuwens Mod-3 Dichotomy**:
In any distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`, if `(3 : ℤ) ∈ F` or
`(-3 : ℤ) ∈ F`, then:
1. Every base `x ∈ F` with `x.natAbs ≠ 3` satisfies `x % 3 = 2` (so `(x - 1) % 3 = 1`; positive
   primes `p ≠ 3` satisfy `p % 3 = 2`, while negative primes `-q ≠ -3` satisfy `q % 3 = 1`).
2. If **exactly one** of `(3 : ℤ), (-3 : ℤ)` lies in `F`, then `k % 3 = 1` and hence **`4 ≤ k`**.
3. If **both** `(3 : ℤ) ∈ F` and `(-3 : ℤ) ∈ F`, then **`k % 3 = 2`**. -/
theorem distinctSignedPrimeLehmer_mod_three_dichotomy {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) (hk : k ≠ 1)
    (h3 : (3 : ℤ) ∈ F ∨ (-3 : ℤ) ∈ F) :
    (∀ x ∈ F, x.natAbs ≠ 3 → x % 3 = 2 ∧ (x - 1) % 3 = 1) ∧
    (((3 : ℤ) ∈ F ↔ ¬ (-3 : ℤ) ∈ F) → k % 3 = 1 ∧ 4 ≤ k) ∧
    ((3 : ℤ) ∈ F ∧ (-3 : ℤ) ∈ F → k % 3 = 2) := by
  classical
  have hk_ge2 := (distinctSignedPrimeLehmer_index_ge_two hL hk).1
  have hrhs_mod : ((∏ x ∈ F, x) - 1) % 3 = 2 := by
    have hdvd3 : (3 : ℤ) ∣ ∏ x ∈ F, x := by
      rcases h3 with hp3 | hn3
      · exact Finset.dvd_prod_of_mem _ hp3
      · have h1 : (3 : ℤ) ∣ (-3 : ℤ) := ⟨-1, by norm_num⟩
        exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hn3)
    rcases hdvd3 with ⟨m, hm⟩
    omega
  have hother : ∀ x ∈ F, x.natAbs ≠ 3 → x % 3 = 2 ∧ (x - 1) % 3 = 1 := by
    intro x hx hne3
    have hp : x.natAbs.Prime := hL.2.1 x hx
    have hnot_dvd_x : ¬ ((3 : ℤ) ∣ x) := by
      intro hd
      rcases hd with ⟨c, hc⟩
      have hmul := congrArg Int.natAbs hc
      simp only [Int.natAbs_mul] at hmul
      have hd_nat : 3 ∣ x.natAbs := ⟨c.natAbs, hmul⟩
      have h3_eq : 3 = x.natAbs :=
        ((Nat.dvd_prime hp).mp hd_nat).resolve_left (by decide)
      exact hne3 h3_eq.symm
    have hnot_dvd_sub : ¬ ((3 : ℤ) ∣ (x - 1)) := by
      rcases h3 with hp3 | hn3
      · simpa using distinctSignedPrimeLehmer_not_dvd_sub_one hL hp3 hx
      · simpa using distinctSignedPrimeLehmer_not_dvd_sub_one hL hn3 hx
    have hxm0 : x % 3 ≠ 0 := fun h0 => hnot_dvd_x (Int.dvd_of_emod_eq_zero h0)
    have hxm1 : (x - 1) % 3 ≠ 0 := fun h0 => hnot_dvd_sub (Int.dvd_of_emod_eq_zero h0)
    omega
  refine ⟨hother, ?_, ?_⟩
  · intro hxor
    have hQ_mod : (∏ x ∈ F, (x - 1)) % 3 = 2 := by
      rcases h3 with hp3 | hn3
      · have hnot_n3 : (-3 : ℤ) ∉ F := hxor.mp hp3
        rw [← Finset.mul_prod_erase F (fun x => x - 1) hp3, Int.mul_emod]
        have herase : ∀ x ∈ F.erase 3, (x - 1) % 3 = 1 := by
          intro x hx
          obtain ⟨hxne, hxF⟩ := Finset.mem_erase.mp hx
          have hne_abs : x.natAbs ≠ 3 := by
            intro habs
            have hcases : x = 3 ∨ x = -3 := by omega
            rcases hcases with rfl | rfl
            · exact hxne rfl
            · exact hnot_n3 hxF
          exact (hother x hxF hne_abs).2
        rw [finset_prod_emod_eq_one _ _ 3 (by decide) herase]
        decide
      · have hnot_p3 : (3 : ℤ) ∉ F := fun hp3 => (hxor.mp hp3) hn3
        rw [← Finset.mul_prod_erase F (fun x => x - 1) hn3, Int.mul_emod]
        have herase : ∀ x ∈ F.erase (-3), (x - 1) % 3 = 1 := by
          intro x hx
          obtain ⟨hxne, hxF⟩ := Finset.mem_erase.mp hx
          have hne_abs : x.natAbs ≠ 3 := by
            intro habs
            have hcases : x = 3 ∨ x = -3 := by omega
            rcases hcases with rfl | rfl
            · exact hnot_p3 hxF
            · exact hxne rfl
          exact (hother x hxF hne_abs).2
        rw [finset_prod_emod_eq_one _ _ 3 (by decide) herase]
        decide
    have hmod_eq : (k * (∏ x ∈ F, (x - 1))) % 3 = ((∏ x ∈ F, x) - 1) % 3 :=
      congrArg (· % 3) hL.2.2
    rw [Int.mul_emod, hQ_mod, hrhs_mod] at hmod_eq
    exact ⟨by omega, by omega⟩
  · rintro ⟨hp3, hn3⟩
    have hQ_mod : (∏ x ∈ F, (x - 1)) % 3 = 1 := by
      rw [← Finset.mul_prod_erase F (fun x => x - 1) hp3]
      have hn3_er : (-3 : ℤ) ∈ F.erase 3 :=
        Finset.mem_erase.mpr ⟨by decide, hn3⟩
      rw [← Finset.mul_prod_erase (F.erase 3) (fun x => x - 1) hn3_er]
      have herase2 : ∀ x ∈ (F.erase 3).erase (-3), (x - 1) % 3 = 1 := by
        intro x hx
        obtain ⟨hxne_n, hx1⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxne_p, hxF⟩ := Finset.mem_erase.mp hx1
        have hne_abs : x.natAbs ≠ 3 := by omega
        exact (hother x hxF hne_abs).2
      rw [← mul_assoc, Int.mul_emod, finset_prod_emod_eq_one _ _ 3 (by decide) herase2]
      decide
    have hmod_eq : (k * (∏ x ∈ F, (x - 1))) % 3 = ((∏ x ∈ F, x) - 1) % 3 :=
      congrArg (· % 3) hL.2.2
    rw [Int.mul_emod, hQ_mod, hrhs_mod] at hmod_eq
    omega

end TruthMines.LehmerTotientSignedSpoofs
