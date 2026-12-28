module

public import TruthMines.Results.QuinticDelPezzoOneThreeManin.CuspTruncation

/-!
# Outer 2D Congruence Sublattices, `τ₃` Divisor Sums, and Shaved Pentagon Strip Bounds

Building on `CuspTruncation.lean`, this module establishes the outer `z_out` arithmetic and
geometric estimates required to assemble the Manin–Peyre asymptotic in `LatticeSieve.lean`:

1. **Uniform submultiplicativity of `nuCubic` (`exists_nuCubic_mul_le`)**:
   `nuCubic c (a * b) ≤ C_sub * nuCubic c a * nuCubic c b` for all `a, b ≥ 1`.
2. **Exact root-fiber partition of primitive cubic divisibility (`card_filter_dvd_evalCubic_eq_sum`)**:
   For every `M ≥ 1` and primitive `z ∈ ℤ²`, `(M : ℤ) ∣ evalCubic c z.1 z.2` partitions uniquely
   into the `nuCubic c M` congruence sublattices `z.1 ≡ t * z.2 (mod M)` (`0 ≤ t < M`,
   `(M : ℤ) ∣ evalCubic c t 1`).
3. **Lagrange-Gauss 2D congruence basis reduction and `NoRatRoot` shortest-vector floor
   (`abs_card_shifted_square_congruence_sub_le`)**:
   Every root congruence sublattice `L_{M, t}` admits a reduced `ℤ`-basis `(e₁, e₂)` with
   `det2 e₁ e₂ = M`, `(M : ℝ) ≤ coeffSum c * (height2 e₁ : ℝ) ^ 3`, and
   `3 * normSq2 e₁ * normSq2 e₂ ≤ 4 * M ^ 2`, yielding
   `|#(Q ∩ L_{M, t}) - s² / M| ≤ 1 + C_lat * s / M^{1/3}` on every shifted square
   `Q = [a, a + s] × [b, b + s]` (`s > 0`), and implying
   `∑_{height2 z ≤ Z, IsPrim2 z} τ₃(|f_c(z)|) ≤ C_τ3 * Z² * (1 + log Z)²`.
-/

open Finset Filter MeasureTheory Set
open scoped Classical Topology ENNReal

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Uniform Submultiplicativity of `nuCubic` and Exact Root-Fiber Partition -/

private lemma nuCubic_prod_primeFactors_ol (c : CubicCoeffs) {m : ℕ} (hm : m ≠ 0) :
    nuCubic c m = ∏ p ∈ m.primeFactors, nuCubic c (p ^ (m.factorization p)) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hm rfl).elim
  | one => simp
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := zero_lt_one.trans ha
    have hb_pos : 0 < b := zero_lt_one.trans hb
    have ha0 : a ≠ 0 := ha_pos.ne'
    have hb0 : b ≠ 0 := hb_pos.ne'
    rw [nuCubic_mul_of_coprime c ha_pos hb_pos hcop, iha ha0, ihb hb0,
      Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
      Nat.factorization_mul ha0 hb0]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnb : p ∉ b.primeFactors :=
        Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors hcop) hp
      have hfb0 : b.factorization p = 0 := by
        by_contra hne
        exact hnb (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfb0]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hna : p ∉ a.primeFactors :=
        Finset.disjoint_right.mp (Nat.Coprime.disjoint_primeFactors hcop) hp
      have hfa0 : a.factorization p = 0 := by
        by_contra hne
        exact hna (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfa0]

private lemma nuCubic_prime_pow_pos_of_add_pos (c : CubicCoeffs) {p e₁ e₂ : ℕ}
    (hp : p.Prime) (hpos : 0 < nuCubic c (p ^ (e₁ + e₂))) :
    1 ≤ nuCubic c (p ^ e₁) ∧ 1 ≤ nuCubic c (p ^ e₂) := by
  have : NeZero (p ^ (e₁ + e₂)) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ e₁) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have : NeZero (p ^ e₂) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  rw [nuCubic_eq_card] at hpos ⊢
  rw [nuCubic_eq_card]
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  have hroot := (Finset.mem_filter.mp ht).2
  let π₁ := ZMod.castHom (pow_dvd_pow p (Nat.le_add_right e₁ e₂)) (ZMod (p ^ e₁))
  let π₂ := ZMod.castHom (pow_dvd_pow p (Nat.le_add_left e₂ e₁)) (ZMod (p ^ e₂))
  have hr₁ : evalCubicRing (ZMod (p ^ e₁)) c (π₁ t) = 0 := by
    rw [← map_evalCubicRing π₁ c t, hroot, map_zero]
  have hr₂ : evalCubicRing (ZMod (p ^ e₂)) c (π₂ t) = 0 := by
    rw [← map_evalCubicRing π₂ c t, hroot, map_zero]
  exact ⟨Finset.card_pos.mpr ⟨π₁ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩,
    Finset.card_pos.mpr ⟨π₂ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂⟩⟩⟩

/-- **Uniform Submultiplicativity of `nuCubic`**:
When `NoRatRoot c`, there exists `C_sub ≥ 1` (built from the finitely many bad primes dividing
`discCubic c`) such that `nuCubic c (a * b) ≤ C_sub * nuCubic c a * nuCubic c b` for all
`a, b ≥ 1`. -/
theorem exists_nuCubic_mul_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_sub : ℕ, 1 ≤ C_sub ∧
      ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
        nuCubic c (a * b) ≤ C_sub * nuCubic c a * nuCubic c b := by
  let badFactor (p : ℕ) : ℕ := p ^ (2 * padicValNat p (discCubic c).natAbs + 1)
  let S_bad : Finset ℕ := (discCubic c).natAbs.primeFactors
  let C_sub : ℕ := ∏ p ∈ S_bad, badFactor p
  have hbf_pos : ∀ p ∈ S_bad, 1 ≤ badFactor p := fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hC_pos : 1 ≤ C_sub := Finset.one_le_prod hbf_pos
  refine ⟨C_sub, hC_pos, fun {a b} ha hb => ?_⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  rw [nuCubic_prod_primeFactors_ol c hab0, nuCubic_prod_primeFactors_ol c ha0,
    nuCubic_prod_primeFactors_ol c hb0]
  let P : Finset ℕ := (a * b).primeFactors ∪ S_bad
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.prime_of_mem_primeFactors h1
    · exact Nat.prime_of_mem_primeFactors h2
  have hprod_ext : ∀ {m : ℕ} (hsub : m.primeFactors ⊆ P),
      (∏ p ∈ m.primeFactors, nuCubic c (p ^ (m.factorization p))) =
        ∏ p ∈ P, nuCubic c (p ^ (m.factorization p)) := by
    intro m hsub
    refine Finset.prod_subset hsub fun p _ hp_not => ?_
    have hf0 : m.factorization p = 0 := by
      by_contra hne
      exact hp_not (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
    rw [hf0, pow_zero, nuCubic_one]
  have hsub_ab : (a * b).primeFactors ⊆ P := Finset.subset_union_left
  have hsub_a : a.primeFactors ⊆ P :=
    (Nat.primeFactors_mono (Nat.dvd_mul_right a b) hab0).trans hsub_ab
  have hsub_b : b.primeFactors ⊆ P :=
    (Nat.primeFactors_mono (Nat.dvd_mul_left b a) hab0).trans hsub_ab
  have hC_ext : C_sub = ∏ p ∈ P, (if p ∈ S_bad then badFactor p else 1) := by
    dsimp [C_sub]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, P, Finset.mem_union]
    exact ⟨fun hp => ⟨Or.inr hp, hp⟩, fun h => h.2⟩
  rw [hprod_ext hsub_ab, hprod_ext hsub_a, hprod_ext hsub_b, hC_ext,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Nat.factorization_mul ha0 hb0]
  have hprod_le : ∀ (T : Finset ℕ) (f₁ f₂ : ℕ → ℕ),
      (∀ p ∈ T, f₁ p ≤ f₂ p) → ∏ p ∈ T, f₁ p ≤ ∏ p ∈ T, f₂ p := by
    intro T f₁ f₂ h; induction T using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact Nat.mul_le_mul (h a (Finset.mem_cons_self a s))
        (ih fun p hp => h p (Finset.mem_cons_of_mem hp))
  refine hprod_le P _ _ fun p hp => ?_
  have hp_pr : p.Prime := hP_prime p hp
  dsimp only [Finsupp.coe_add, Pi.add_apply]
  set e₁ : ℕ := a.factorization p
  set e₂ : ℕ := b.factorization p
  have hc_ge1 : 1 ≤ (if p ∈ S_bad then badFactor p else 1) := by
    split_ifs with hbad
    · exact hbf_pos p hbad
    · exact le_rfl
  by_cases he1 : e₁ = 0
  · rw [he1, zero_add, pow_zero, nuCubic_one, mul_one]
    exact Nat.le_mul_of_pos_left _ hc_ge1
  · by_cases he2 : e₂ = 0
    · rw [he2, add_zero, pow_zero, nuCubic_one, mul_one]
      exact Nat.le_mul_of_pos_left _ hc_ge1
    · by_cases hnu0 : nuCubic c (p ^ (e₁ + e₂)) = 0
      · rw [hnu0]; exact Nat.zero_le _
      · obtain ⟨h1, h2⟩ := nuCubic_prime_pow_pos_of_add_pos c hp_pr (Nat.pos_of_ne_zero hnu0)
        by_cases hbad : p ∈ S_bad
        · rw [ite_eq_left hbad]
          calc nuCubic c (p ^ (e₁ + e₂))
              ≤ badFactor p := nuCubic_prime_pow_le hc hp_pr (e₁ + e₂)
            _ = badFactor p * 1 * 1 := by ring
            _ ≤ badFactor p * nuCubic c (p ^ e₁) * nuCubic c (p ^ e₂) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        · rw [ite_eq_right hbad, one_mul]
          have hdisc_ne : (discCubic c).natAbs ≠ 0 :=
            Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc)
          have hnot_dvd : ¬ p ∣ (discCubic c).natAbs := fun hdv =>
            hbad (Nat.mem_primeFactors.mpr ⟨hp_pr, hdv, hdisc_ne⟩)
          have hcop : Nat.Coprime p (discCubic c).natAbs :=
            hp_pr.coprime_iff_not_dvd.mpr hnot_dvd
          have h2_p : 1 ≤ nuCubic c p := by
            rwa [nuCubic_prime_pow_of_coprime_disc c hp_pr hcop (by omega : 1 ≤ e₂)] at h2
          rw [nuCubic_prime_pow_of_coprime_disc c hp_pr hcop (by omega : 1 ≤ e₁ + e₂),
            nuCubic_prime_pow_of_coprime_disc c hp_pr hcop (by omega : 1 ≤ e₁),
            nuCubic_prime_pow_of_coprime_disc c hp_pr hcop (by omega : 1 ≤ e₂)]
          exact Nat.le_mul_of_pos_right _ h2_p

/-- Finite set of polynomial roots `t ∈ {0, ..., M - 1}` of `f_c(t, 1) ≡ 0 (mod M)`. -/
def cubicRootsModFinset (c : CubicCoeffs) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun t => (M : ℤ) ∣ evalCubic c (t : ℤ) 1

lemma card_cubicRootsModFinset (c : CubicCoeffs) {M : ℕ} (hM : 1 ≤ M) :
    #(cubicRootsModFinset c M) = nuCubic c M := by
  have : NeZero M := ⟨by omega⟩
  rw [nuCubic_eq_card]
  unfold cubicRootsModFinset
  refine Finset.card_bij (fun t _ => (t : ZMod M)) (fun t ht => ?_)
    (fun t₁ ht₁ t₂ ht₂ heq => ?_) (fun x hx => ?_)
  · have hdv := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((evalCubic c (t : ℤ) 1 : ℤ) : ZMod M) =
        evalCubicRing (ZMod M) c (t : ZMod M) := by
      rw [← evalCubicRing_int c (t : ℤ), intCast_evalCubicRing (ZMod M) c (t : ℤ)]; simp
    rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdv
  · have h1 : t₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
    have h2 : t₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
    rw [← ZMod.val_natCast_of_lt h1, ← ZMod.val_natCast_of_lt h2, heq]
  · have hroot := (Finset.mem_filter.mp hx).2
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩,
      ZMod.natCast_zmod_val x⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← evalCubicRing_int c (x.val : ℤ),
      intCast_evalCubicRing (ZMod M) c (x.val : ℤ)]
    simpa [ZMod.natCast_zmod_val] using hroot

lemma evalCubic_congr_of_dvd_sub (c : CubicCoeffs) {M : ℕ} {t : ℤ} {z : ℤ × ℤ}
    (hcong : (M : ℤ) ∣ (z.1 - t * z.2)) :
    (M : ℤ) ∣ (evalCubic c z.1 z.2 - z.2 ^ 3 * evalCubic c t 1) := by
  rcases hcong with ⟨k, hk⟩
  have hz1 : z.1 = t * z.2 + (M : ℤ) * k := by linarith
  rw [hz1]
  refine ⟨k * (3 * t ^ 2 * z.2 ^ 2 + 3 * t * z.2 * ((M : ℤ) * k) + ((M : ℤ) * k) ^ 2 +
    c.a1 * z.2 * (2 * t * z.2 + (M : ℤ) * k) + c.a2 * z.2 ^ 2), ?_⟩
  unfold evalCubic; ring

private lemma isCoprime_int_of_coprime_natAbs {x : ℤ} {M : ℕ} (h : Nat.Coprime x.natAbs M) :
    IsCoprime x (M : ℤ) := by
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx]; exact h.isCoprime
  · rw [hx]; exact h.isCoprime.neg_left

/-- For every `M ≥ 1` and primitive pair `z ∈ ℤ²`, `(M : ℤ) ∣ evalCubic c z.1 z.2` holds if and only
if there exists a **unique** `t ∈ cubicRootsModFinset c M` such that `(M : ℤ) ∣ (z.1 - t * z.2)`. -/
theorem prim_dvd_evalCubic_iff_existsUnique_root (c : CubicCoeffs) {M : ℕ} (hM : 1 ≤ M)
    {z : ℤ × ℤ} (hz : IsPrim2 z) :
    ((M : ℤ) ∣ evalCubic c z.1 z.2 ↔
      ∃ t ∈ cubicRootsModFinset c M, (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) ∧
    (∀ t₁ ∈ cubicRootsModFinset c M, ∀ t₂ ∈ cubicRootsModFinset c M,
      (M : ℤ) ∣ (z.1 - (t₁ : ℤ) * z.2) → (M : ℤ) ∣ (z.1 - (t₂ : ℤ) * z.2) → t₁ = t₂) := by
  have hcop_z2 : (M : ℤ) ∣ evalCubic c z.1 z.2 → Nat.Coprime z.2.natAbs M := by
    intro hdv
    by_contra hnc
    obtain ⟨p, hp, hp_z2, hp_M⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_z2_i : (p : ℤ) ∣ z.2 :=
      (Int.natCast_dvd_natCast.mpr hp_z2).trans Int.natAbs_dvd_self
    have hp_M_i : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hp_M
    have hp_ev : (p : ℤ) ∣ evalCubic c z.1 z.2 := hp_M_i.trans hdv
    have hp_z1_3 : (p : ℤ) ∣ z.1 ^ 3 := by
      have hid : z.1 ^ 3 = evalCubic c z.1 z.2 -
          z.2 * (c.a1 * z.1 ^ 2 + c.a2 * z.1 * z.2 + c.a3 * z.2 ^ 2) := by
        unfold evalCubic; ring
      rw [hid]; exact dvd_sub hp_ev (dvd_mul_of_dvd_left hp_z2_i _)
    have hp_z1 : (p : ℤ) ∣ z.1 := Int.Prime.dvd_pow' hp hp_z1_3
    have hp_gcd : p ∣ Nat.gcd z.1.natAbs z.2.natAbs :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hp_z1) hp_z2
    rw [hz] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  constructor
  · constructor
    · intro hdv
      have hcop := hcop_z2 hdv
      have : NeZero M := ⟨by omega⟩
      have hz2_unit : IsUnit (z.2 : ZMod M) := by
        rcases isCoprime_int_of_coprime_natAbs hcop with ⟨a, b, hab⟩
        refine isUnit_iff_exists_inv.mpr ⟨(a : ZMod M), ?_⟩
        have h1 : (((a * z.2 + b * (M : ℤ) : ℤ)) : ZMod M) = 1 := by rw [hab]; simp
        push_cast at h1
        rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at h1
        exact h1
      obtain ⟨uz, huz⟩ := hz2_unit
      let t_z : ZMod M := (z.1 : ZMod M) * ↑(uz⁻¹)
      have htz_mul : t_z * (z.2 : ZMod M) = (z.1 : ZMod M) := by
        dsimp [t_z]; rw [mul_assoc, ← huz, Units.inv_mul, mul_one]
      have hcong : (M : ℤ) ∣ (z.1 - (t_z.val : ℤ) * z.2) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [ZMod.natCast_zmod_val, htz_mul, sub_self]
      have hdiff := evalCubic_congr_of_dvd_sub c hcong
      have hprod_dvd : (M : ℤ) ∣ z.2 ^ 3 * evalCubic c (t_z.val : ℤ) 1 := by
        have : z.2 ^ 3 * evalCubic c (t_z.val : ℤ) 1 =
            evalCubic c z.1 z.2 - (evalCubic c z.1 z.2 - z.2 ^ 3 * evalCubic c (t_z.val : ℤ) 1) := by
          ring
        rw [this]; exact dvd_sub hdv hdiff
      have hcop3 : IsCoprime (M : ℤ) (z.2 ^ 3) :=
        (isCoprime_int_of_coprime_natAbs hcop).symm.pow_right
      have hrt_dvd : (M : ℤ) ∣ evalCubic c (t_z.val : ℤ) 1 :=
        hcop3.dvd_of_dvd_mul_left hprod_dvd
      exact ⟨t_z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t_z.val_lt, hrt_dvd⟩, hcong⟩
    · rintro ⟨t, ht, hcong⟩
      have hrt := (Finset.mem_filter.mp ht).2
      have hdiff := evalCubic_congr_of_dvd_sub c hcong
      have : evalCubic c z.1 z.2 =
          (evalCubic c z.1 z.2 - z.2 ^ 3 * evalCubic c (t : ℤ) 1) +
            z.2 ^ 3 * evalCubic c (t : ℤ) 1 := by ring
      rw [this]; exact dvd_add hdiff (dvd_mul_of_dvd_right hrt _)
  · intro t₁ ht₁ t₂ ht₂ hc₁ hc₂
    have hdv : (M : ℤ) ∣ evalCubic c z.1 z.2 := by
      have hrt := (Finset.mem_filter.mp ht₁).2
      have hdiff := evalCubic_congr_of_dvd_sub c hc₁
      have : evalCubic c z.1 z.2 =
          (evalCubic c z.1 z.2 - z.2 ^ 3 * evalCubic c (t₁ : ℤ) 1) +
            z.2 ^ 3 * evalCubic c (t₁ : ℤ) 1 := by ring
      rw [this]; exact dvd_add hdiff (dvd_mul_of_dvd_right hrt _)
    have hcop := hcop_z2 hdv
    have hsub : (M : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) * z.2 := by
      have : ((t₂ : ℤ) - (t₁ : ℤ)) * z.2 =
          (z.1 - (t₁ : ℤ) * z.2) - (z.1 - (t₂ : ℤ) * z.2) := by ring
      rw [this]; exact dvd_sub hc₁ hc₂
    have hdvd_t : (M : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) :=
      (isCoprime_int_of_coprime_natAbs hcop).symm.dvd_of_dvd_mul_right hsub
    have h1 : t₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
    have h2 : t₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
    have habs_lt : ((t₂ : ℤ) - (t₁ : ℤ)).natAbs < M := by omega
    have hdvd_nat : M ∣ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_t
    have hzero : ((t₂ : ℤ) - (t₁ : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_nat habs_lt
    have : (t₂ : ℤ) - (t₁ : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero
    omega

/-- Exact root-fiber sum identity for any finite set `S ⊆ {z : IsPrim2 z}` and modulus `M ≥ 1`. -/
theorem card_filter_dvd_evalCubic_eq_sum (c : CubicCoeffs) {M : ℕ} (hM : 1 ≤ M)
    {S : Finset (ℤ × ℤ)} (hprim : ∀ z ∈ S, IsPrim2 z) :
    #(S.filter fun z => (M : ℤ) ∣ evalCubic c z.1 z.2) =
      ∑ t ∈ cubicRootsModFinset c M,
        #(S.filter fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) := by
  have hbiU : S.filter (fun z => (M : ℤ) ∣ evalCubic c z.1 z.2) =
      (cubicRootsModFinset c M).biUnion fun t =>
        S.filter (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hzS, hdv⟩
      obtain ⟨t, ht, hc⟩ :=
        (prim_dvd_evalCubic_iff_existsUnique_root c hM (hprim z hzS)).1.mp hdv
      exact ⟨t, ht, hzS, hc⟩
    · rintro ⟨t, ht, hzS, hc⟩
      exact ⟨hzS,
        (prim_dvd_evalCubic_iff_existsUnique_root c hM (hprim z hzS)).1.mpr ⟨t, ht, hc⟩⟩
  rw [hbiU, Finset.card_biUnion]
  intro t₁ ht₁ t₂ ht₂ hne
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨hzS, hc₁⟩ := Finset.mem_filter.mp hz₁
  obtain ⟨_, hc₂⟩ := Finset.mem_filter.mp hz₂
  exact (prim_dvd_evalCubic_iff_existsUnique_root c hM (hprim z hzS)).2 t₁ ht₁ t₂ ht₂ hc₁ hc₂

/-! ### Section 2: Lagrange-Gauss 2D Congruence Basis Reduction -/

/-- Squared Euclidean norm `z.1² + z.2²` as a natural number. -/
def normSq2 (z : ℤ × ℤ) : ℕ :=
  z.1.natAbs ^ 2 + z.2.natAbs ^ 2

lemma normSq2_intCast (z : ℤ × ℤ) :
    (normSq2 z : ℤ) = z.1 ^ 2 + z.2 ^ 2 := by
  unfold normSq2
  push_cast
  rw [sq_abs, sq_abs]

lemma normSq2_pos_iff {z : ℤ × ℤ} : 0 < normSq2 z ↔ z ≠ (0, 0) := by
  constructor
  · intro h h0; subst h0; simp [normSq2] at h
  · intro hne
    unfold normSq2
    by_contra h0
    have h1 : z.1.natAbs = 0 := by nlinarith
    have h2 : z.2.natAbs = 0 := by nlinarith
    exact hne (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))

lemma height2_sq_le_normSq2 (z : ℤ × ℤ) :
    (height2 z) ^ 2 ≤ normSq2 z ∧ normSq2 z ≤ 2 * (height2 z) ^ 2 := by
  unfold height2 normSq2
  rcases le_total z.1.natAbs z.2.natAbs with h | h
  · rw [max_eq_right h]
    have hsq : z.1.natAbs ^ 2 ≤ z.2.natAbs ^ 2 := Nat.pow_le_pow_left h 2
    omega
  · rw [max_eq_left h]
    have hsq : z.2.natAbs ^ 2 ≤ z.1.natAbs ^ 2 := Nat.pow_le_pow_left h 2
    omega

/-- Congruence sublattice predicate `z.1 ≡ t * z.2 (mod M)`. -/
def inCongLattice (M : ℕ) (t : ℤ) (z : ℤ × ℤ) : Prop :=
  (M : ℤ) ∣ (z.1 - t * z.2)

private lemma inCongLattice_linear_comb {M : ℕ} {t : ℤ} {u v : ℤ × ℤ}
    (hu : inCongLattice M t u) (hv : inCongLattice M t v) (a b : ℤ) :
    inCongLattice M t (a * u.1 + b * v.1, a * u.2 + b * v.2) := by
  unfold inCongLattice at hu hv ⊢
  dsimp
  have : (a * u.1 + b * v.1) - t * (a * u.2 + b * v.2) =
      a * (u.1 - t * u.2) + b * (v.1 - t * v.2) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b)

/-- **Lagrange-Gauss Reduced Basis Theorem for `L_{M, t}`**:
For every `M ≥ 1` and `t : ℤ`, there exist `e₁, e₂ ∈ L_{M, t}` such that:
1. `e₁ ≠ (0, 0)`, `e₂ ≠ (0, 0)`, and `det2 e₁ e₂ = (M : ℤ)`,
2. Every `z ∈ ℤ × ℤ` satisfies `inCongLattice M t z ↔ ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2)`,
3. `normSq2 e₁ ≤ normSq2 e₂` and `3 * normSq2 e₁ * normSq2 e₂ ≤ 4 * M ^ 2`,
4. If `NoRatRoot c` and `(M : ℤ) ∣ evalCubic c t 1`, then `(M : ℝ) ≤ coeffSum c * (height2 e₁ : ℝ) ^ 3`. -/
theorem exists_reduced_congruence_basis (M : ℕ) (hM : 1 ≤ M) (t : ℤ) :
    ∃ e₁ e₂ : ℤ × ℤ,
      e₁ ≠ (0, 0) ∧ e₂ ≠ (0, 0) ∧
      inCongLattice M t e₁ ∧ inCongLattice M t e₂ ∧
      det2 e₁ e₂ = (M : ℤ) ∧
      (∀ z : ℤ × ℤ, inCongLattice M t z ↔
        ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2)) ∧
      normSq2 e₁ ≤ normSq2 e₂ ∧
      3 * normSq2 e₁ * normSq2 e₂ ≤ 4 * M ^ 2 ∧
      (∀ {c : CubicCoeffs}, NoRatRoot c → (M : ℤ) ∣ evalCubic c t 1 →
        (M : ℝ) ≤ coeffSum c * (height2 e₁ : ℝ) ^ 3) := by
  -- Step 1: Opaque shortest nonzero vector e₁ in L_{M, t}
  have hex_e₁ : ∃ e₁ : ℤ × ℤ, e₁ ≠ (0, 0) ∧ inCongLattice M t e₁ ∧
      ∀ z : ℤ × ℤ, z ≠ (0, 0) → inCongLattice M t z → normSq2 e₁ ≤ normSq2 z := by
    have hex_nz : ∃ n : ℕ, ∃ z : ℤ × ℤ, z ≠ (0, 0) ∧ inCongLattice M t z ∧ normSq2 z = n := by
      refine ⟨normSq2 ((M : ℤ), 0), ((M : ℤ), 0), ?_, ?_, rfl⟩
      · intro h0; have := (Prod.mk.inj h0).1; omega
      · unfold inCongLattice; dsimp; simp
    obtain ⟨e₁, he₁_ne, he₁_mem, he₁_norm⟩ := Nat.find_spec hex_nz
    refine ⟨e₁, he₁_ne, he₁_mem, fun z hzne hzmem => ?_⟩
    rw [he₁_norm]; exact Nat.find_min' hex_nz ⟨z, hzne, hzmem, rfl⟩
  obtain ⟨e₁, he₁_ne, he₁_mem, he₁_min⟩ := hex_e₁
  -- Step 2: Opaque smallest positive det2 e₁ w₀ among w₀ ∈ L_{M, t}
  have hex_w₀ : ∃ (D : ℕ) (w₀ : ℤ × ℤ), 0 < D ∧ inCongLattice M t w₀ ∧ det2 e₁ w₀ = (D : ℤ) ∧
      ∀ z : ℤ × ℤ, inCongLattice M t z → det2 e₁ z ≠ 0 → D ≤ (det2 e₁ z).natAbs := by
    have hex_det : ∃ d : ℕ, 0 < d ∧ ∃ w : ℤ × ℤ, inCongLattice M t w ∧ (det2 e₁ w).natAbs = d := by
      have h1_mem : inCongLattice M t (t, 1) := by unfold inCongLattice; dsimp; simp
      have h2_mem : inCongLattice M t ((M : ℤ), 0) := by unfold inCongLattice; dsimp; simp
      by_cases hd1 : det2 e₁ (t, 1) ≠ 0
      · exact ⟨(det2 e₁ (t, 1)).natAbs, Int.natAbs_pos.mpr hd1, (t, 1), h1_mem, rfl⟩
      · push Not at hd1
        have hd2 : det2 e₁ ((M : ℤ), 0) ≠ 0 := by
          intro h0
          unfold det2 at hd1 h0; dsimp at hd1 h0
          rw [zero_mul, sub_zero] at h0
          have he12 : e₁.2 = 0 := (mul_eq_zero.mp h0).resolve_left (by omega)
          have he11 : e₁.1 = 0 := by rw [he12] at hd1; linarith
          exact he₁_ne (Prod.ext he11 he12)
        exact ⟨(det2 e₁ ((M : ℤ), 0)).natAbs, Int.natAbs_pos.mpr hd2, ((M : ℤ), 0), h2_mem, rfl⟩
    obtain ⟨hD_pos, w_raw, hw_raw_mem, hw_raw_det⟩ := Nat.find_spec hex_det
    let D₀ : ℕ := Nat.find hex_det
    let w₀ : ℤ × ℤ := if 0 ≤ det2 e₁ w_raw then w_raw else (-w_raw.1, -w_raw.2)
    have hw₀_mem : inCongLattice M t w₀ := by
      dsimp [w₀]; split_ifs
      · exact hw_raw_mem
      · simpa using inCongLattice_linear_comb hw_raw_mem hw_raw_mem (-1) 0
    have hw₀_det : det2 e₁ w₀ = (D₀ : ℤ) := by
      have habs : ((det2 e₁ w_raw).natAbs : ℤ) = (D₀ : ℤ) := congrArg Nat.cast hw_raw_det
      rw [Int.natCast_natAbs] at habs
      dsimp [w₀]; split_ifs with hnn
      · rw [abs_of_nonneg hnn] at habs; exact habs
      · push Not at hnn
        rw [abs_of_neg hnn] at habs
        have : det2 e₁ (-w_raw.1, -w_raw.2) = -det2 e₁ w_raw := by unfold det2; dsimp; ring
        rw [this]; linarith
    refine ⟨D₀, w₀, hD_pos, hw₀_mem, hw₀_det, fun z hzm hzd => ?_⟩
    exact Nat.find_min' hex_det ⟨Int.natAbs_pos.mpr hzd, z, hzm, rfl⟩
  obtain ⟨D, w₀, hD_pos, hw₀_mem, hw₀_det, hD_min⟩ := hex_w₀
  -- Step 3: Every z ∈ L_{M, t} is an integer linear combination of e₁ and w₀
  have hspan_w₀ : ∀ z : ℤ × ℤ, inCongLattice M t z →
      ∃ p q : ℤ, z = (p * e₁.1 + q * w₀.1, p * e₁.2 + q * w₀.2) := by
    intro z hzm
    have hD_ne : (D : ℤ) ≠ 0 := by omega
    let q : ℤ := (det2 e₁ z) / (D : ℤ)
    let r : ℤ := (det2 e₁ z) % (D : ℤ)
    let z' : ℤ × ℤ := (z.1 - q * w₀.1, z.2 - q * w₀.2)
    have hz'_mem : inCongLattice M t z' := by
      simpa [z', sub_eq_add_neg] using inCongLattice_linear_comb hzm hw₀_mem 1 (-q)
    have hz'_det : det2 e₁ z' = r := by
      have : det2 e₁ z' = det2 e₁ z - q * det2 e₁ w₀ := by dsimp [z']; unfold det2; ring
      rw [this, hw₀_det]; dsimp [q, r]
      linarith [Int.mul_ediv_add_emod (det2 e₁ z) (D : ℤ)]
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_nn : 0 ≤ r := Int.emod_nonneg _ hD_ne
      have hr_lt : r < (D : ℤ) := by
        simpa [abs_of_pos (by omega : (0 : ℤ) < (D : ℤ))] using Int.emod_lt_abs (det2 e₁ z) hD_ne
      have hge : D ≤ r.natAbs := by
        rw [← hz'_det]; exact hD_min z' hz'_mem (hz'_det ▸ hr_ne)
      have : (D : ℤ) ≤ r := by
        have h1 : (D : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast hge
        rwa [Int.natCast_natAbs, abs_of_nonneg hr_nn] at h1
      linarith
    rw [hr0] at hz'_det
    by_cases hz'_zero : z' = (0, 0)
    · refine ⟨0, q, ?_⟩
      have h1 : z.1 - q * w₀.1 = 0 := (Prod.mk.inj hz'_zero).1
      have h2 : z.2 - q * w₀.2 = 0 := (Prod.mk.inj hz'_zero).2
      ext <;> dsimp <;> linarith
    · have hex_p : ∃ p : ℤ, z' = (p * e₁.1, p * e₁.2) := by
        by_cases he11 : e₁.1 ≠ 0
        · set g : ℤ := (Int.gcd e₁.1 z'.1 : ℤ)
          have hg_pos : 0 < Int.gcd e₁.1 z'.1 :=
            Nat.pos_of_ne_zero (by intro h0; exact he11 (Int.gcd_eq_zero_iff.mp h0).1)
          have hg_pos_z : 0 < g := Int.natCast_pos.mpr hg_pos
          have hab := Int.gcd_eq_gcd_ab e₁.1 z'.1
          change g = e₁.1 * Int.gcdA e₁.1 z'.1 + z'.1 * Int.gcdB e₁.1 z'.1 at hab
          set a : ℤ := Int.gcdA e₁.1 z'.1
          set b : ℤ := Int.gcdB e₁.1 z'.1
          let v : ℤ × ℤ := (a * e₁.1 + b * z'.1, a * e₁.2 + b * z'.2)
          have hv_mem : inCongLattice M t v := inCongLattice_linear_comb he₁_mem hz'_mem a b
          have hv1 : v.1 = g := by dsimp [v]; linarith
          have hv_prop : e₁.1 * v.2 = g * e₁.2 := by
            dsimp [v]
            have hd0 : z'.1 * e₁.2 = z'.2 * e₁.1 := by unfold det2 at hz'_det; linarith
            calc e₁.1 * (a * e₁.2 + b * z'.2)
                = a * e₁.1 * e₁.2 + b * (z'.2 * e₁.1) := by ring
              _ = a * e₁.1 * e₁.2 + b * (z'.1 * e₁.2) := by rw [hd0]
              _ = (e₁.1 * a + z'.1 * b) * e₁.2 := by ring
              _ = g * e₁.2 := by rw [← hab]
          have hv_ne : v ≠ (0, 0) := fun h0 => by
            have h01 : v.1 = 0 := congrArg Prod.fst h0
            rw [hv1] at h01; omega
          have hnorm_ge : normSq2 e₁ ≤ normSq2 v := he₁_min v hv_ne hv_mem
          have hscale : e₁.1 ^ 2 * (normSq2 v : ℤ) = g ^ 2 * (normSq2 e₁ : ℤ) := by
            rw [normSq2_intCast, normSq2_intCast]
            calc e₁.1 ^ 2 * (v.1 ^ 2 + v.2 ^ 2)
                = e₁.1 ^ 2 * v.1 ^ 2 + (e₁.1 * v.2) ^ 2 := by ring
              _ = e₁.1 ^ 2 * g ^ 2 + (g * e₁.2) ^ 2 := by rw [hv1, hv_prop]
              _ = g ^ 2 * (e₁.1 ^ 2 + e₁.2 ^ 2) := by ring
          have hge_z : (normSq2 e₁ : ℤ) ≤ (normSq2 v : ℤ) := by exact_mod_cast hnorm_ge
          have he1_norm_pos : (0 : ℤ) < (normSq2 e₁ : ℤ) :=
            Int.natCast_pos.mpr (normSq2_pos_iff.mpr he₁_ne)
          have he11_le_g : e₁.1 ^ 2 ≤ g ^ 2 := by
            have : e₁.1 ^ 2 * (normSq2 e₁ : ℤ) ≤ g ^ 2 * (normSq2 e₁ : ℤ) := by
              calc e₁.1 ^ 2 * (normSq2 e₁ : ℤ) ≤ e₁.1 ^ 2 * (normSq2 v : ℤ) :=
                    mul_le_mul_of_nonneg_left hge_z (sq_nonneg _)
                _ = g ^ 2 * (normSq2 e₁ : ℤ) := hscale
            exact le_of_mul_le_mul_right this he1_norm_pos
          have hg_dvd : g ∣ e₁.1 := Int.gcd_dvd_left e₁.1 z'.1
          have hg_dvd_z : g ∣ z'.1 := Int.gcd_dvd_right e₁.1 z'.1
          have he11_dvd_g : e₁.1 ∣ g := by
            rcases hg_dvd with ⟨k, hk⟩
            have hk2 : g ^ 2 * k ^ 2 ≤ g ^ 2 * 1 := by
              calc g ^ 2 * k ^ 2 = e₁.1 ^ 2 := by rw [hk]; ring
                _ ≤ g ^ 2 * 1 := by linarith
            have hk2_le1 : k ^ 2 ≤ 1 := le_of_mul_le_mul_left hk2 (sq_pos_of_pos hg_pos_z)
            have hk_ne0 : k ≠ 0 := fun h0 => he11 (by rw [hk, h0, mul_zero])
            rcases (show k = 1 ∨ k = -1 by
              by_cases hk_pos : 0 < k
              · left; nlinarith
              · right; have : k < 0 := lt_of_le_of_ne (not_lt.mp hk_pos) hk_ne0; nlinarith) with rfl | rfl
            · exact ⟨1, by linarith⟩
            · exact ⟨-1, by linarith⟩
          rcases he11_dvd_g.trans hg_dvd_z with ⟨p, hp⟩
          refine ⟨p, Prod.ext (by linarith) ?_⟩
          have hd0 : z'.1 * e₁.2 = z'.2 * e₁.1 := by unfold det2 at hz'_det; linarith
          rw [hp] at hd0
          have : e₁.1 * (z'.2 - p * e₁.2) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_left he11
          linarith
        · push Not at he11
          have he12 : e₁.2 ≠ 0 := fun h2 => he₁_ne (Prod.ext he11 h2)
          have hz'1 : z'.1 = 0 := by
            unfold det2 at hz'_det; rw [he11, mul_zero, sub_zero] at hz'_det
            exact (mul_eq_zero.mp hz'_det).resolve_right he12
          set g : ℤ := (Int.gcd e₁.2 z'.2 : ℤ)
          have hg_pos : 0 < Int.gcd e₁.2 z'.2 :=
            Nat.pos_of_ne_zero (by intro h0; exact he12 (Int.gcd_eq_zero_iff.mp h0).1)
          have hg_pos_z : 0 < g := Int.natCast_pos.mpr hg_pos
          have hab := Int.gcd_eq_gcd_ab e₁.2 z'.2
          change g = e₁.2 * Int.gcdA e₁.2 z'.2 + z'.2 * Int.gcdB e₁.2 z'.2 at hab
          set a : ℤ := Int.gcdA e₁.2 z'.2
          set b : ℤ := Int.gcdB e₁.2 z'.2
          let v : ℤ × ℤ := (0, g)
          have hv_eq : v = (a * e₁.1 + b * z'.1, a * e₁.2 + b * z'.2) := by
            ext <;> dsimp [v] <;> [simp [he11, hz'1]; linarith]
          have hv_mem : inCongLattice M t v := hv_eq ▸ inCongLattice_linear_comb he₁_mem hz'_mem a b
          have hv_ne : v ≠ (0, 0) := fun h0 => by
            have h02 : v.2 = 0 := congrArg Prod.snd h0
            dsimp [v] at h02; omega
          have hge_z : (normSq2 e₁ : ℤ) ≤ (normSq2 v : ℤ) :=
            by exact_mod_cast he₁_min v hv_ne hv_mem
          rw [normSq2_intCast, normSq2_intCast] at hge_z
          dsimp [v] at hge_z
          rw [he11] at hge_z
          have hg_dvd : g ∣ e₁.2 := Int.gcd_dvd_left e₁.2 z'.2
          have hg_dvd_z : g ∣ z'.2 := Int.gcd_dvd_right e₁.2 z'.2
          have he12_dvd_g : e₁.2 ∣ g := by
            rcases hg_dvd with ⟨k, hk⟩
            have hk2 : g ^ 2 * k ^ 2 ≤ g ^ 2 * 1 := by
              calc g ^ 2 * k ^ 2 = e₁.2 ^ 2 := by rw [hk]; ring
                _ ≤ g ^ 2 * 1 := by linarith
            have hk2_le1 : k ^ 2 ≤ 1 := le_of_mul_le_mul_left hk2 (sq_pos_of_pos hg_pos_z)
            have hk_ne0 : k ≠ 0 := fun h0 => he12 (by rw [hk, h0, mul_zero])
            rcases (show k = 1 ∨ k = -1 by
              by_cases hk_pos : 0 < k
              · left; nlinarith
              · right; have : k < 0 := lt_of_le_of_ne (not_lt.mp hk_pos) hk_ne0; nlinarith) with rfl | rfl
            · exact ⟨1, by linarith⟩
            · exact ⟨-1, by linarith⟩
          rcases he12_dvd_g.trans hg_dvd_z with ⟨p, hp⟩
          exact ⟨p, Prod.ext (by simp [hz'1, he11]) (by linarith)⟩
      rcases hex_p with ⟨p, hp⟩
      refine ⟨p, q, ?_⟩
      have h1 : z.1 - q * w₀.1 = p * e₁.1 := congrArg Prod.fst hp
      have h2 : z.2 - q * w₀.2 = p * e₁.2 := congrArg Prod.snd hp
      ext <;> dsimp <;> linarith
  -- Step 4: D = M
  have hD_eq_M : D = M := by
    apply Nat.dvd_antisymm
    · obtain ⟨p₁, q₁, h1⟩ := hspan_w₀ (t, 1) (by unfold inCongLattice; dsimp; simp)
      obtain ⟨p₂, q₂, h2⟩ := hspan_w₀ ((M : ℤ), 0) (by unfold inCongLattice; dsimp; simp)
      have hdet_rel : (M : ℤ) = (p₁ * q₂ - p₂ * q₁) * det2 e₁ w₀ := by
        have h1a : t = p₁ * e₁.1 + q₁ * w₀.1 := congrArg Prod.fst h1
        have h1b : (1 : ℤ) = p₁ * e₁.2 + q₁ * w₀.2 := congrArg Prod.snd h1
        have h2a : (M : ℤ) = p₂ * e₁.1 + q₂ * w₀.1 := congrArg Prod.fst h2
        have h2b : (0 : ℤ) = p₂ * e₁.2 + q₂ * w₀.2 := congrArg Prod.snd h2
        unfold det2
        calc (M : ℤ) = (M : ℤ) * 1 - 0 * t := by ring
          _ = (p₂ * e₁.1 + q₂ * w₀.1) * (p₁ * e₁.2 + q₁ * w₀.2) -
                (p₂ * e₁.2 + q₂ * w₀.2) * (p₁ * e₁.1 + q₁ * w₀.1) := by
              rw [← h1a, ← h1b, ← h2a, ← h2b]
          _ = (p₁ * q₂ - p₂ * q₁) * (w₀.1 * e₁.2 - w₀.2 * e₁.1) := by ring
      rw [hw₀_det, mul_comm] at hdet_rel
      have hdvd_abs := Int.natAbs_dvd_natAbs.mpr ⟨p₁ * q₂ - p₂ * q₁, hdet_rel⟩
      simpa using hdvd_abs
    · rcases he₁_mem with ⟨k₁, hk₁⟩
      rcases hw₀_mem with ⟨k₂, hk₂⟩
      have he1a : e₁.1 = t * e₁.2 + (M : ℤ) * k₁ := by linarith
      have hw0a : w₀.1 = t * w₀.2 + (M : ℤ) * k₂ := by linarith
      have hdet_M : (D : ℤ) = (M : ℤ) * (k₂ * e₁.2 - k₁ * w₀.2) := by
        rw [← hw₀_det]; unfold det2; rw [he1a, hw0a]; ring
      have hdvd_abs := Int.natAbs_dvd_natAbs.mpr ⟨k₂ * e₁.2 - k₁ * w₀.2, hdet_M⟩
      simpa using hdvd_abs
  -- Step 5: Nearest-integer Lagrange-Gauss shift e₂
  let k_sh : ℤ := (2 * (e₁.1 * w₀.1 + e₁.2 * w₀.2) + (normSq2 e₁ : ℤ)) / (2 * (normSq2 e₁ : ℤ))
  have hex_e₂ : ∃ e₂ : ℤ × ℤ, e₂ = (w₀.1 - k_sh * e₁.1, w₀.2 - k_sh * e₁.2) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂_def⟩ := hex_e₂
  have he₂_mem : inCongLattice M t e₂ := by
    rw [he₂_def]
    simpa [sub_eq_add_neg] using inCongLattice_linear_comb hw₀_mem he₁_mem 1 (-k_sh)
  have he₂_det : det2 e₁ e₂ = (M : ℤ) := by
    have : det2 e₁ e₂ = det2 e₁ w₀ := by rw [he₂_def]; unfold det2; dsimp; ring
    rw [this, hw₀_det, hD_eq_M]
  have he₂_ne : e₂ ≠ (0, 0) := fun h0 => by
    have : det2 e₁ e₂ = 0 := by rw [h0]; unfold det2; simp
    rw [he₂_det] at this; omega
  have hnorm_12 : normSq2 e₁ ≤ normSq2 e₂ := he₁_min e₂ he₂_ne he₂_mem
  have hdot_le : 2 * |e₁.1 * e₂.1 + e₁.2 * e₂.2| ≤ (normSq2 e₁ : ℤ) := by
    set N1 : ℤ := (normSq2 e₁ : ℤ)
    have hN1_pos : 0 < N1 := Int.natCast_pos.mpr (normSq2_pos_iff.mpr he₁_ne)
    set dot0 : ℤ := e₁.1 * w₀.1 + e₁.2 * w₀.2
    have hdot_eq : e₁.1 * e₂.1 + e₁.2 * e₂.2 = dot0 - k_sh * N1 := by
      rw [he₂_def]; dsimp [dot0, N1]; rw [normSq2_intCast]; ring
    rw [hdot_eq]
    have h2N1_ne : 2 * N1 ≠ 0 := by omega
    have hdiv_mod : (2 * N1) * k_sh + (2 * dot0 + N1) % (2 * N1) = 2 * dot0 + N1 :=
      Int.mul_ediv_add_emod (2 * dot0 + N1) (2 * N1)
    set rem : ℤ := (2 * dot0 + N1) % (2 * N1)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ h2N1_ne
    have hrem_lt : rem < 2 * N1 := by
      simpa [abs_of_pos (by omega : 0 < 2 * N1)] using Int.emod_lt_abs (2 * dot0 + N1) h2N1_ne
    have hid2 : 2 * (dot0 - k_sh * N1) = rem - N1 := by linarith
    rw [show 2 * |dot0 - k_sh * N1| = |2 * (dot0 - k_sh * N1)| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)], hid2, abs_le]
    exact ⟨by linarith, by linarith⟩
  have h34 : 3 * normSq2 e₁ * normSq2 e₂ ≤ 4 * M ^ 2 := by
    have hlagrange : (det2 e₁ e₂) ^ 2 + (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2 =
        (normSq2 e₁ : ℤ) * (normSq2 e₂ : ℤ) := by
      rw [normSq2_intCast, normSq2_intCast]; unfold det2; ring
    rw [he₂_det] at hlagrange
    have hdot_sq : 4 * (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2 ≤ (normSq2 e₁ : ℤ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hdot_le 2
      rwa [mul_pow, sq_abs, show (2 : ℤ) ^ 2 = 4 by norm_num] at this
    have hN1_le_N2 : (normSq2 e₁ : ℤ) ≤ (normSq2 e₂ : ℤ) := by exact_mod_cast hnorm_12
    have hN1_sq : (normSq2 e₁ : ℤ) ^ 2 ≤ (normSq2 e₁ : ℤ) * (normSq2 e₂ : ℤ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hN1_le_N2 (Nat.cast_nonneg _)
    have h4_z : 3 * (normSq2 e₁ : ℤ) * (normSq2 e₂ : ℤ) ≤ 4 * (M : ℤ) ^ 2 := by linarith
    exact_mod_cast h4_z
  refine ⟨e₁, e₂, he₁_ne, he₂_ne, he₁_mem, he₂_mem, he₂_det, ?_, hnorm_12, h34, ?_⟩
  · intro z
    constructor
    · intro hzm
      obtain ⟨p, q, hpq⟩ := hspan_w₀ z hzm
      refine ⟨p + q * k_sh, q, ?_⟩
      have h1 : z.1 = p * e₁.1 + q * w₀.1 := congrArg Prod.fst hpq
      have h2 : z.2 = p * e₁.2 + q * w₀.2 := congrArg Prod.snd hpq
      have he2a : e₂.1 = w₀.1 - k_sh * e₁.1 := congrArg Prod.fst he₂_def
      have he2b : e₂.2 = w₀.2 - k_sh * e₁.2 := congrArg Prod.snd he₂_def
      ext
      · dsimp; rw [h1, he2a]; ring
      · dsimp; rw [h2, he2b]; ring
    · rintro ⟨p, q, rfl⟩
      exact inCongLattice_linear_comb he₁_mem he₂_mem p q
  · intro c hc hrt
    have hdiff := evalCubic_congr_of_dvd_sub c he₁_mem
    have he1_dvd : (M : ℤ) ∣ evalCubic c e₁.1 e₁.2 := by
      have : evalCubic c e₁.1 e₁.2 =
          (evalCubic c e₁.1 e₁.2 - e₁.2 ^ 3 * evalCubic c t 1) +
            e₁.2 ^ 3 * evalCubic c t 1 := by ring
      rw [this]; exact dvd_add hdiff (dvd_mul_of_dvd_right hrt _)
    have hev_ne := evalCubic_ne_zero_of_noRatRoot hc he₁_ne
    have hM_le_ev : M ≤ (evalCubic c e₁.1 e₁.2).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hev_ne) (Int.natAbs_dvd_natAbs.mpr he1_dvd)
    have hM_le_r : (M : ℝ) ≤ |realCubic c (e₁.1 : ℝ) (e₁.2 : ℝ)| := by
      have heq : realCubic c (e₁.1 : ℝ) (e₁.2 : ℝ) = (evalCubic c e₁.1 e₁.2 : ℝ) := by
        unfold realCubic evalCubic; push_cast; ring
      rw [heq, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hM_le_ev
    exact hM_le_r.trans (by
      simpa [max_abs_intCast_eq_height2] using abs_realCubic_le c (e₁.1, e₁.2))

/-! ### Section 3: Shifted-Square 2D Congruence Counting and `τ₃(|f_c(z)|)` Summatory Bound -/

/-- Integer points in the shifted closed square `[a, a + s] × [b, b + s]`. -/
def sqBoxFinset (a b s : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (Int.ceil a) (Int.floor (a + s)) ×ˢ
    Finset.Icc (Int.ceil b) (Int.floor (b + s))

lemma mem_sqBoxFinset {a b s : ℝ} {z : ℤ × ℤ} :
    z ∈ sqBoxFinset a b s ↔
      (a ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a + s) ∧
        (b ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ b + s) := by
  unfold sqBoxFinset
  simp only [Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private lemma abs_card_Icc_ceil_floor_sub_len_le {α β : ℝ} (h : α ≤ β) :
    |((#(Finset.Icc (Int.ceil α) (Int.floor β)) : ℕ) : ℝ) - (β - α)| ≤ 1 := by
  have hc_ge : α ≤ (Int.ceil α : ℝ) := Int.le_ceil α
  have hc_lt : (Int.ceil α : ℝ) < α + 1 := Int.ceil_lt_add_one α
  have hf_le : (Int.floor β : ℝ) ≤ β := Int.floor_le β
  have hf_gt : β - 1 < (Int.floor β : ℝ) := by linarith [Int.lt_floor_add_one β]
  by_cases hle : Int.ceil α ≤ Int.floor β
  · have hcard : ((#(Finset.Icc (Int.ceil α) (Int.floor β)) : ℕ) : ℝ) =
        (Int.floor β : ℝ) - (Int.ceil α : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ Int.floor β + 1 - Int.ceil α := by omega
      have hcast : ((Int.toNat (Int.floor β + 1 - Int.ceil α) : ℕ) : ℤ) =
          Int.floor β + 1 - Int.ceil α := Int.toNat_of_nonneg hnn
      have hr : (((Int.toNat (Int.floor β + 1 - Int.ceil α) : ℕ) : ℤ) : ℝ) =
          ((Int.floor β + 1 - Int.ceil α : ℤ) : ℝ) := congrArg Int.cast hcast
      push_cast at hr ⊢
      linarith
    rw [hcard, abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at hle
    have hcard0 : #(Finset.Icc (Int.ceil α) (Int.floor β)) = 0 :=
      Finset.card_eq_zero.mpr (Finset.Icc_eq_empty_of_lt hle)
    have hgap : (Int.floor β : ℝ) + 1 ≤ (Int.ceil α : ℝ) := by
      have : Int.floor β + 1 ≤ Int.ceil α := by omega
      exact_mod_cast this
    rw [hcard0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- Unimodal unit-step Riemann-sum discrepancy: if `g : ℝ → ℝ` satisfies `0 ≤ g x ≤ L`,
is `MonotoneOn` on `(-∞, x₀]`, `AntitoneOn` on `[x₀, ∞)`, `Integrable g`, and `g x = 0` outside
`[-(N - 1), N]`, then `|(∑ q ∈ Icc (-N) N, g q) - ∫ x, g x| ≤ 3 * L`. -/
private lemma abs_sum_sub_integral_of_unimodal {g : ℝ → ℝ} {L x₀ : ℝ} {N : ℤ}
    (hL : 0 ≤ L) (hN : 1 ≤ N) (hlo_g : ∀ x : ℝ, 0 ≤ g x) (hhi_g : ∀ x : ℝ, g x ≤ L)
    (hsupp : ∀ x : ℝ, x ≤ -(N : ℝ) + 1 ∨ (N : ℝ) ≤ x → g x = 0)
    (hmono : MonotoneOn g (Set.Iic x₀)) (hanti : AntitoneOn g (Set.Ici x₀))
    (hint : Integrable g) :
    |(∑ q ∈ Finset.Icc (-N) N, g (q : ℝ)) - ∫ x : ℝ, g x| ≤ 3 * L := by
  -- Clamp peak into [-N, N] (if x₀ < -N or x₀ > N, g is identically 0 or monotone on [-N, N+1])
  set p₀ : ℝ := max (-(N : ℝ)) (min x₀ (N : ℝ))
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ N)
  have hp₀_lo : -(N : ℝ) ≤ p₀ := le_max_left _ _
  have hp₀_hi : p₀ ≤ (N : ℝ) := max_le (by linarith) (min_le_right _ _)
  have hmono_p : MonotoneOn g (Set.Iic p₀) := by
    intro a ha b hb hab
    dsimp [p₀] at hb
    by_cases hx_lo : x₀ < -(N : ℝ)
    · have hb_le : b ≤ -(N : ℝ) := by
        have : min x₀ (N : ℝ) = x₀ := min_eq_left (by linarith)
        rw [this, max_eq_left hx_lo.le] at hb; exact hb
      have ha0 : g a = 0 := hsupp a (Or.inl (by linarith))
      rw [ha0]; exact hlo_g b
    · push Not at hx_lo
      have hb_x0 : b ≤ x₀ := by
        by_cases hx_hi : x₀ ≤ (N : ℝ)
        · rw [min_eq_left hx_hi, max_eq_right hx_lo] at hb; exact hb
        · push Not at hx_hi
          rw [min_eq_right hx_hi.le, max_eq_right (by linarith)] at hb
          exact hb.trans hx_hi.le
      exact hmono (hab.trans hb_x0) hb_x0 hab
  have hanti_p : AntitoneOn g (Set.Ici p₀) := by
    intro a ha b hb hab
    dsimp [p₀] at ha
    by_cases hx_hi : (N : ℝ) < x₀
    · have ha_ge : (N : ℝ) ≤ a := by
        rw [min_eq_right hx_hi.le, max_eq_right (by
          have : (0 : ℝ) ≤ N := by exact_mod_cast (by omega : 0 ≤ N)
          linarith)] at ha
        exact ha
      have hb0 : g b = 0 := hsupp b (Or.inr (ha_ge.trans hab))
      rw [hb0]; exact hlo_g a
    · push Not at hx_hi
      have ha_x0 : x₀ ≤ a := by
        by_cases hx_lo : -(N : ℝ) ≤ x₀
        · rw [min_eq_left hx_hi, max_eq_right hx_lo] at ha; exact ha
        · push Not at hx_lo
          rw [min_eq_left hx_hi, max_eq_left hx_lo.le] at ha
          exact hx_lo.le.trans ha
      exact hanti ha_x0 (ha_x0.trans hab) hab
  -- Integral over ℝ equals integral over Ico (-N) (N + 1), which splits over q ∈ Icc (-N) N
  let I_q (q : ℤ) : Set ℝ := Set.Ico (q : ℝ) ((q : ℝ) + 1)
  have hint_eq_sum : (∫ x : ℝ, g x) = ∑ q ∈ Finset.Icc (-N) N, ∫ x in I_q q, g x := by
    have hsupp_sub : Function.support g ⊆ Set.Ico ((-N : ℤ) : ℝ) (((N + 1 : ℤ)) : ℝ) := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      rw [Set.mem_Ico, not_and_or] at hnot
      apply hx; apply hsupp x
      push_cast at hnot
      rcases hnot with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      Function.notMem_support.mp fun hm => hx (hsupp_sub hm))]
    have hbig : Set.Ico ((-N : ℤ) : ℝ) (((N + 1 : ℤ)) : ℝ) =
        ⋃ q ∈ Finset.Icc (-N) N, I_q q := by
      ext x; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_Icc, I_q]
      constructor
      · intro ⟨h1, h2⟩
        set q : ℤ := Int.floor x
        have hq1 : (q : ℝ) ≤ x := Int.floor_le x
        have hq2 : x < (q : ℝ) + 1 := Int.lt_floor_add_one x
        have hlo : -N ≤ q := by
          have h1' : -(N : ℝ) ≤ x := by simpa [Int.cast_neg] using h1
          have : ((-N : ℤ) : ℝ) < ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
          have : -N < q + 1 := by exact_mod_cast this
          omega
        have hhi : q ≤ N := by
          have h2' : x < (N : ℝ) + 1 := by simpa [Int.cast_add] using h2
          have : (q : ℝ) < (((N + 1 : ℤ)) : ℝ) := by push_cast; linarith
          have : q < N + 1 := by exact_mod_cast this
          omega
        exact ⟨q, ⟨hlo, hhi⟩, hq1, hq2⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, hx1, hx2⟩
        have h1 : ((-N : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have h2 : (q : ℝ) + 1 ≤ (((N + 1 : ℤ)) : ℝ) := by
          have : q + 1 ≤ N + 1 := by omega
          exact_mod_cast this
        exact ⟨h1.trans hx1, hx2.trans_le h2⟩
    have hdisj : Pairwise fun q₁ q₂ : ℤ => Disjoint (I_q q₁) (I_q q₂) := by
      intro q₁ q₂ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      rw [Set.mem_Ico] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by
          have : q₁ + 1 ≤ q₂ := by omega
          exact_mod_cast this
        linarith
      · have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by
          have : q₂ + 1 ≤ q₁ := by omega
          exact_mod_cast this
        linarith
    rw [hbig, integral_biUnion_finset (Finset.Icc (-N) N) (fun _ _ => measurableSet_Ico)
      (fun a _ b _ h => hdisj h) (fun _ _ => hint.integrableOn)]
  rw [hint_eq_sum, ← Finset.sum_sub_distrib]
  -- Bound each term |g q - ∫_{I_q q} g| using q₀ := Int.floor p₀ ∈ Icc (-N) N
  set q₀ : ℤ := Int.floor p₀
  have hq₀_lo : -N ≤ q₀ := Int.le_floor.mpr (by push_cast; exact hp₀_lo)
  have hq₀_hi : q₀ ≤ N := by
    have : (q₀ : ℝ) ≤ (N : ℝ) := (Int.floor_le p₀).trans hp₀_hi
    exact_mod_cast this
  have hvol_Iq : ∀ q : ℤ, (volume (I_q q)).toReal = 1 := fun q => by
    dsimp [I_q]; rw [Real.volume_Ico]; simp
  have hfin_Iq : ∀ q : ℤ, volume (I_q q) ≠ ⊤ := fun q => by
    dsimp [I_q]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hterm_bd : ∀ q ∈ Finset.Icc (-N) N,
      |g (q : ℝ) - ∫ x in I_q q, g x| ≤
        if q < q₀ then g (((q + 1 : ℤ)) : ℝ) - g (q : ℝ)
        else if q = q₀ then L
        else g (q : ℝ) - g (((q + 1 : ℤ)) : ℝ) := by
    intro q _
    split_ifs with hlt heq
    · have hq1_le_p0 : (((q + 1 : ℤ)) : ℝ) ≤ p₀ := by
        have h1 : q + 1 ≤ q₀ := by omega
        exact (by exact_mod_cast h1 : (((q + 1 : ℤ)) : ℝ) ≤ (q₀ : ℝ)).trans (Int.floor_le p₀)
      have hlo_int : g (q : ℝ) ≤ ∫ x in I_q q, g x := by
        have hc : g (q : ℝ) = ∫ _x in I_q q, g (q : ℝ) := by
          rw [setIntegral_const, Measure.real_def, hvol_Iq q, one_smul]
        rw [hc]
        refine setIntegral_mono_on (integrableOn_const (hfin_Iq q)) hint.integrableOn
          measurableSet_Ico fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Set.mem_Ico.mp hx
        have hxp : x ≤ p₀ := hx2.le.trans (by push_cast at hq1_le_p0; exact hq1_le_p0)
        exact hmono_p (hx1.trans hxp) hxp hx1
      have hhi_int : (∫ x in I_q q, g x) ≤ g (((q + 1 : ℤ)) : ℝ) := by
        have hc : g (((q + 1 : ℤ)) : ℝ) = ∫ _x in I_q q, g (((q + 1 : ℤ)) : ℝ) := by
          rw [setIntegral_const, Measure.real_def, hvol_Iq q, one_smul]
        rw [hc]
        refine setIntegral_mono_on hint.integrableOn (integrableOn_const (hfin_Iq q))
          measurableSet_Ico fun x hx => ?_
        obtain ⟨_, hx2⟩ := Set.mem_Ico.mp hx
        have hx_le : x ≤ (((q + 1 : ℤ)) : ℝ) := by push_cast; exact hx2.le
        exact hmono_p (hx_le.trans hq1_le_p0) hq1_le_p0 hx_le
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hint_nn : 0 ≤ ∫ x in I_q q, g x := setIntegral_nonneg measurableSet_Ico fun x _ => hlo_g x
      have hint_le_L : (∫ x in I_q q, g x) ≤ L := by
        calc (∫ x in I_q q, g x) ≤ ∫ _x in I_q q, L :=
              setIntegral_mono_on hint.integrableOn (integrableOn_const (hfin_Iq q))
                measurableSet_Ico fun x _ => hhi_g x
          _ = L := by rw [setIntegral_const, Measure.real_def, hvol_Iq q, one_smul]
      have hgq0 : 0 ≤ g (q : ℝ) := hlo_g _
      have hgqL : g (q : ℝ) ≤ L := hhi_g _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hgt : q₀ < q := by omega
      have hp0_le_q : p₀ ≤ (q : ℝ) :=
        (Int.lt_floor_add_one p₀).le.trans (by
          have : q₀ + 1 ≤ q := by omega
          exact_mod_cast this)
      have hhi_int : (∫ x in I_q q, g x) ≤ g (q : ℝ) := by
        have hc : g (q : ℝ) = ∫ _x in I_q q, g (q : ℝ) := by
          rw [setIntegral_const, Measure.real_def, hvol_Iq q, one_smul]
        rw [hc]
        refine setIntegral_mono_on hint.integrableOn (integrableOn_const (hfin_Iq q))
          measurableSet_Ico fun x hx => ?_
        obtain ⟨hx1, _⟩ := Set.mem_Ico.mp hx
        exact hanti_p hp0_le_q (hp0_le_q.trans hx1) hx1
      have hlo_int : g (((q + 1 : ℤ)) : ℝ) ≤ ∫ x in I_q q, g x := by
        have hc : g (((q + 1 : ℤ)) : ℝ) = ∫ _x in I_q q, g (((q + 1 : ℤ)) : ℝ) := by
          rw [setIntegral_const, Measure.real_def, hvol_Iq q, one_smul]
        rw [hc]
        refine setIntegral_mono_on (integrableOn_const (hfin_Iq q)) hint.integrableOn
          measurableSet_Ico fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Set.mem_Ico.mp hx
        have hx_le : x ≤ (((q + 1 : ℤ)) : ℝ) := by push_cast; exact hx2.le
        exact hanti_p (hp0_le_q.trans hx1) ((hp0_le_q.trans hx1).trans hx_le) hx_le
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  -- Telescope the 3 pieces of Finset.Icc (-N) N around q₀
  have htel_left : ∀ m : ℕ,
      ∑ j ∈ Finset.range m,
        (g (((-N + (j : ℤ) + 1 : ℤ)) : ℝ) - g (((-N + (j : ℤ) : ℤ)) : ℝ)) =
      g (((-N + (m : ℤ) : ℤ)) : ℝ) - g ((-N : ℤ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (-N + ((m + 1 : ℕ) : ℤ) : ℤ) = (-N + (m : ℤ) + 1 : ℤ) := by omega
      rw [h1]; ring
  have htel_right : ∀ m : ℕ,
      ∑ j ∈ Finset.range m,
        (g (((q₀ + 1 + (j : ℤ) : ℤ)) : ℝ) - g (((q₀ + 1 + (j : ℤ) + 1 : ℤ)) : ℝ)) =
      g (((q₀ + 1 : ℤ)) : ℝ) - g (((q₀ + 1 + (m : ℤ) : ℤ)) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (q₀ + 1 + ((m + 1 : ℕ) : ℤ) : ℤ) = (q₀ + 1 + (m : ℤ) + 1 : ℤ) := by omega
      rw [h1]; ring
  have hleft_sum :
      ∑ q ∈ Finset.Ico (-N) q₀, (g (((q + 1 : ℤ)) : ℝ) - g (q : ℝ)) ≤ L := by
    set m : ℕ := (q₀ - (-N)).toNat
    have hm_eq : (-N + (m : ℤ) : ℤ) = q₀ := by
      have : ((q₀ - (-N)).toNat : ℤ) = q₀ - (-N) := Int.toNat_of_nonneg (by omega)
      omega
    have hbij_l : ∑ q ∈ Finset.Ico (-N) q₀, (g (((q + 1 : ℤ)) : ℝ) - g (q : ℝ)) =
        ∑ j ∈ Finset.range m,
          (g (((-N + (j : ℤ) + 1 : ℤ)) : ℝ) - g (((-N + (j : ℤ) : ℤ)) : ℝ)) := by
      symm
      refine Finset.sum_bij (fun j _ => -N + (j : ℤ)) (fun j hj => ?_)
        (fun j₁ _ j₂ _ h => by omega) (fun q hq => ?_) (fun _ _ => rfl)
      · have hj_lt : j < m := Finset.mem_range.mp hj
        have : (j : ℤ) < q₀ - (-N) := by
          have hm_z : (m : ℤ) = q₀ - (-N) := Int.toNat_of_nonneg (by omega)
          omega
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hq
        refine ⟨(q - (-N)).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]
          have : ((q - (-N)).toNat : ℤ) < (m : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega
          exact_mod_cast this
        · have : ((q - (-N)).toNat : ℤ) = q - (-N) := Int.toNat_of_nonneg (by omega)
          omega
    rw [hbij_l, htel_left, hm_eq]
    linarith [hhi_g (q₀ : ℝ), hlo_g ((-N : ℤ) : ℝ)]
  have hright_sum :
      ∑ q ∈ Finset.Icc (q₀ + 1) N, (g (q : ℝ) - g (((q + 1 : ℤ)) : ℝ)) ≤ L := by
    by_cases hqN : q₀ = N
    · rw [hqN, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]; exact hL
    · have hltN : q₀ < N := lt_of_le_of_ne hq₀_hi hqN
      set m : ℕ := (N - q₀).toNat
      have hbij_r : ∑ q ∈ Finset.Icc (q₀ + 1) N, (g (q : ℝ) - g (((q + 1 : ℤ)) : ℝ)) =
          ∑ j ∈ Finset.range m,
            (g (((q₀ + 1 + (j : ℤ) : ℤ)) : ℝ) - g (((q₀ + 1 + (j : ℤ) + 1 : ℤ)) : ℝ)) := by
        symm
        refine Finset.sum_bij (fun j _ => q₀ + 1 + (j : ℤ)) (fun j hj => ?_)
          (fun j₁ _ j₂ _ h => by omega) (fun q hq => ?_) (fun _ _ => rfl)
        · have hj_lt : j < m := Finset.mem_range.mp hj
          have hm_z : (m : ℤ) = N - q₀ := Int.toNat_of_nonneg (by omega)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
          refine ⟨(q - (q₀ + 1)).toNat, ?_, ?_⟩
          · rw [Finset.mem_range]
            have : ((q - (q₀ + 1)).toNat : ℤ) < (m : ℤ) := by
              rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega
            exact_mod_cast this
          · have : ((q - (q₀ + 1)).toNat : ℤ) = q - (q₀ + 1) := Int.toNat_of_nonneg (by omega)
            omega
      rw [hbij_r, htel_right]
      linarith [hhi_g (((q₀ + 1 : ℤ)) : ℝ), hlo_g (((q₀ + 1 + (m : ℤ) : ℤ)) : ℝ)]
  have hpart : Finset.Icc (-N) N =
      (Finset.Ico (-N) q₀ ∪ {q₀}) ∪ Finset.Icc (q₀ + 1) N := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hd_l0 : Disjoint (Finset.Ico (-N) q₀) ({q₀} : Finset ℤ) := by simp
  have hd_lr : Disjoint (Finset.Ico (-N) q₀ ∪ {q₀}) (Finset.Icc (q₀ + 1) N) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    have hge := (Finset.mem_Icc.mp h2).1
    rcases Finset.mem_union.mp h1 with hl | h0
    · have := (Finset.mem_Ico.mp hl).2; omega
    · have := Finset.mem_singleton.mp h0; omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_bd).trans ?_)
  rw [hpart, Finset.sum_union hd_lr, Finset.sum_union hd_l0, Finset.sum_singleton]
  have hs1 : ∑ x ∈ Finset.Ico (-N) q₀,
      (if x < q₀ then g (((x + 1 : ℤ)) : ℝ) - g (x : ℝ)
        else if x = q₀ then L else g (x : ℝ) - g (((x + 1 : ℤ)) : ℝ)) =
      ∑ x ∈ Finset.Ico (-N) q₀, (g (((x + 1 : ℤ)) : ℝ) - g (x : ℝ)) :=
    Finset.sum_congr rfl fun x hx => by
      have hlt := (Finset.mem_Ico.mp hx).2
      simp [hlt]
  have hs2 : (if q₀ < q₀ then g (((q₀ + 1 : ℤ)) : ℝ) - g (q₀ : ℝ)
      else if q₀ = q₀ then L else g (q₀ : ℝ) - g (((q₀ + 1 : ℤ)) : ℝ)) = L := by simp
  have hs3 : ∑ x ∈ Finset.Icc (q₀ + 1) N,
      (if x < q₀ then g (((x + 1 : ℤ)) : ℝ) - g (x : ℝ)
        else if x = q₀ then L else g (x : ℝ) - g (((x + 1 : ℤ)) : ℝ)) =
      ∑ x ∈ Finset.Icc (q₀ + 1) N, (g (x : ℝ) - g (((x + 1 : ℤ)) : ℝ)) :=
    Finset.sum_congr rfl fun x hx => by
      have hge := (Finset.mem_Icc.mp hx).1
      have h1 : ¬ (x < q₀) := by omega
      have h2 : ¬ (x = q₀) := by omega
      simp [h1, h2]
  rw [hs1, hs2, hs3]
  linarith

private lemma abs_card_Icc_ceil_floor_sub_max_le (α β : ℝ) :
    |((#(Finset.Icc (Int.ceil α) (Int.floor β)) : ℕ) : ℝ) - max 0 (β - α)| ≤ 1 := by
  by_cases h : α ≤ β
  · rw [max_eq_right (sub_nonneg.mpr h)]
    exact abs_card_Icc_ceil_floor_sub_len_le h
  · push Not at h
    rw [max_eq_left (by linarith : β - α ≤ 0)]
    have hlt_r : (Int.floor β : ℝ) < (Int.ceil α : ℝ) :=
      (Int.floor_le β).trans_lt (h.trans_le (Int.le_ceil α))
    have hlt : Int.floor β < Int.ceil α := by exact_mod_cast hlt_r
    rw [Finset.card_eq_zero.mpr (Finset.Icc_eq_empty_of_lt hlt)]
    norm_num

private lemma rpow_div_rpow_bounds {v1 Mr K : ℝ} (hv1 : 1 ≤ v1) (hMr : 1 ≤ Mr) (hK : 1 ≤ K)
    (h4 : v1 ^ 4 ≤ 4 * Mr ^ 2) (h3 : Mr ≤ K * v1 ^ 3) :
    v1 / Mr ≤ 2 / Mr ^ (1 / 3 : ℝ) ∧ 1 / v1 ≤ K ^ (1 / 3 : ℝ) / Mr ^ (1 / 3 : ℝ) := by
  have hv1_pos : 0 < v1 := zero_lt_one.trans_le hv1
  have hMr_pos : 0 < Mr := zero_lt_one.trans_le hMr
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hM13_pos : 0 < Mr ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hMr_pos _
  have hK13_pos : 0 < K ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hK_pos _
  have hM13_cube : (Mr ^ (1 / 3 : ℝ)) ^ 3 = Mr := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMr_pos.le]
    norm_num
  have hK13_cube : (K ^ (1 / 3 : ℝ)) ^ 3 = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
    norm_num
  constructor
  · have hv1_sq : v1 ^ 2 ≤ 2 * Mr := by nlinarith
    have hpow6 : (v1 / Mr) ^ 6 ≤ (2 / Mr ^ (1 / 3 : ℝ)) ^ 6 := by
      rw [div_pow, div_pow, show (Mr ^ (1 / 3 : ℝ)) ^ 6 = ((Mr ^ (1 / 3 : ℝ)) ^ 3) ^ 2 by ring,
        hM13_cube]
      rw [div_le_div_iff₀ (pow_pos hMr_pos 6) (pow_pos hMr_pos 2)]
      have h6 : v1 ^ 6 ≤ 8 * Mr ^ 3 := by
        calc v1 ^ 6 = (v1 ^ 2) ^ 3 := by ring
          _ ≤ (2 * Mr) ^ 3 := pow_le_pow_left₀ (sq_nonneg v1) hv1_sq 3
          _ = 8 * Mr ^ 3 := by ring
      have hMr3_le4 : Mr ^ 3 ≤ Mr ^ 4 := by
        calc Mr ^ 3 = Mr ^ 3 * 1 := (mul_one _).symm
          _ ≤ Mr ^ 3 * Mr := mul_le_mul_of_nonneg_left hMr (pow_nonneg hMr_pos.le 3)
          _ = Mr ^ 4 := by ring
      nlinarith [pow_nonneg hMr_pos.le 2]
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) hpow6
  · have hpow3 : (1 / v1) ^ 3 ≤ (K ^ (1 / 3 : ℝ) / Mr ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [div_pow, div_pow, one_pow, hK13_cube, hM13_cube]
      rw [div_le_div_iff₀ (pow_pos hv1_pos 3) hMr_pos]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow3

private lemma unimodal_of_two_lines (L c₂ A₀ B₀ μ : ℝ) (hμ : 0 < μ) :
    MonotoneOn (fun q => max 0 (min (min L c₂) (min (A₀ + μ * q) (B₀ - μ * q))))
      (Set.Iic ((B₀ - A₀) / (2 * μ))) ∧
    AntitoneOn (fun q => max 0 (min (min L c₂) (min (A₀ + μ * q) (B₀ - μ * q))))
      (Set.Ici ((B₀ - A₀) / (2 * μ))) := by
  have hx0_eq : B₀ - A₀ = 2 * μ * ((B₀ - A₀) / (2 * μ)) := by field_simp [hμ.ne']
  constructor
  · intro q₁ hq₁ q₂ hq₂ h12
    rw [Set.mem_Iic] at hq₁ hq₂
    dsimp only
    rw [min_eq_left (show A₀ + μ * q₁ ≤ B₀ - μ * q₁ by nlinarith),
      min_eq_left (show A₀ + μ * q₂ ≤ B₀ - μ * q₂ by nlinarith)]
    exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))
  · intro q₁ hq₁ q₂ hq₂ h12
    rw [Set.mem_Ici] at hq₁ hq₂
    dsimp only
    rw [min_eq_right (show B₀ - μ * q₁ ≤ A₀ + μ * q₁ by nlinarith),
      min_eq_right (show B₀ - μ * q₂ ≤ A₀ + μ * q₂ by nlinarith)]
    exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))

private lemma integral_shear_slice {a b s v1 v2 u1 u2 Mr : ℝ}
    (hs : 0 < s) (hMr : 0 < Mr) (hd : v1 * u2 - v2 * u1 = Mr)
    {α β : ℝ → ℝ}
    (hmem_p : ∀ p q : ℝ,
      (a ≤ p * v1 + q * u1 ∧ p * v1 + q * u1 ≤ a + s ∧
        b ≤ p * v2 + q * u2 ∧ p * v2 + q * u2 ≤ b + s) ↔
      (α q ≤ p ∧ p ≤ β q))
    (hcont_g : Continuous (fun q => max 0 (β q - α q)))
    {N : ℤ} (hsupp : ∀ x : ℝ, x ≤ -(N : ℝ) + 1 ∨ (N : ℝ) ≤ x → max 0 (β x - α x) = 0) :
    (∫ q : ℝ, max 0 (β q - α q)) = s ^ 2 / Mr := by
  let g : ℝ → ℝ := fun q => max 0 (β q - α q)
  have hg_lo : ∀ q : ℝ, 0 ≤ g q := fun _ => le_max_left _ _
  let Q_set : Set (ℝ × ℝ) := Set.Icc a (a + s) ×ˢ Set.Icc b (b + s)
  have hQ_meas : MeasurableSet Q_set := measurableSet_Icc.prod measurableSet_Icc
  have hQ_vol : volume Q_set = ENNReal.ofReal (s ^ 2) := by
    dsimp [Q_set]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have ha1 : a + s - a = s := by ring
    have hb1 : b + s - b = s := by ring
    rw [ha1, hb1, ← ENNReal.ofReal_mul hs.le, sq]
  have hdet1 : v1 * (u2 / Mr) - v2 * (u1 / Mr) = 1 := by
    field_simp [hMr.ne']; linarith [hd]
  let Pre : Set (ℝ × ℝ) :=
    {pu : ℝ × ℝ | (pu.1 * v1 + pu.2 * (u1 / Mr), pu.1 * v2 + pu.2 * (u2 / Mr)) ∈ Q_set}
  have hPre_meas : MeasurableSet Pre := by
    have hm : Measurable (fun pu : ℝ × ℝ =>
        (pu.1 * v1 + pu.2 * (u1 / Mr), pu.1 * v2 + pu.2 * (u2 / Mr))) := by fun_prop
    exact hm hQ_meas
  have hPre_vol : volume Pre = ENNReal.ofReal (s ^ 2) :=
    (volume_sl2_shear_eq hdet1 hQ_meas).trans hQ_vol
  have hPre_lint : volume Pre = ∫⁻ u : ℝ, ENNReal.ofReal (g (u / Mr)) := by
    rw [← lintegral_indicator_one hPre_meas,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod_symm _ (measurable_one.indicator hPre_meas).aemeasurable]
    refine lintegral_congr fun u => ?_
    have hslice : (fun p : ℝ => Pre.indicator (1 : ℝ × ℝ → ENNReal) (p, u)) =
        (Set.Icc (α (u / Mr)) (β (u / Mr))).indicator (1 : ℝ → ENNReal) := by
      ext p
      have hiff : (p, u) ∈ Pre ↔ p ∈ Set.Icc (α (u / Mr)) (β (u / Mr)) := by
        dsimp [Pre, Q_set]
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]
        have hmul1 : p * v1 + u * (u1 / Mr) = p * v1 + (u / Mr) * u1 := by ring
        have hmul2 : p * v2 + u * (u2 / Mr) = p * v2 + (u / Mr) * u2 := by ring
        rw [hmul1, hmul2, ← hmem_p p (u / Mr)]
        tauto
      by_cases hp : p ∈ Set.Icc (α (u / Mr)) (β (u / Mr))
      · rw [Set.indicator_of_mem (hiff.mpr hp), Set.indicator_of_mem hp]; rfl
      · rw [Set.indicator_of_notMem (fun h => hp (hiff.mp h)), Set.indicator_of_notMem hp]
    rw [hslice, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    dsimp [g]
    by_cases hle : α (u / Mr) ≤ β (u / Mr)
    · rw [max_eq_right (sub_nonneg.mpr hle)]
    · push Not at hle
      rw [max_eq_left (by linarith : β (u / Mr) - α (u / Mr) ≤ 0),
        ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.ofReal_zero]
  have hint_comp : Integrable (fun u : ℝ => g (u / Mr)) := by
    have hc : Continuous (fun u : ℝ => g (u / Mr)) := hcont_g.comp (by fun_prop)
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (K := Set.Icc (-(N : ℝ) * Mr) ((N : ℝ) * Mr)) fun u hu => ?_
    rw [Function.mem_support] at hu
    by_contra hnot
    rw [Set.mem_Icc, not_and_or] at hnot
    apply hu; apply hsupp (u / Mr)
    rcases hnot with h1 | h2
    · push Not at h1
      have : u / Mr < -(N : ℝ) := (div_lt_iff₀ hMr).mpr h1
      exact Or.inl (by linarith)
    · push Not at h2
      have : (N : ℝ) < u / Mr := (lt_div_iff₀ hMr).mpr h2
      exact Or.inr this.le
  have hofR : ENNReal.ofReal (∫ u : ℝ, g (u / Mr)) = ENNReal.ofReal (s ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_comp
      (Filter.Eventually.of_forall fun u => hg_lo (u / Mr)), ← hPre_lint, hPre_vol]
  have hint_u : (∫ u : ℝ, g (u / Mr)) = s ^ 2 := by
    have hnn : 0 ≤ ∫ u : ℝ, g (u / Mr) := integral_nonneg fun u => hg_lo (u / Mr)
    simpa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal (sq_nonneg s)] using
      congrArg ENNReal.toReal hofR
  have hcomp_div := Measure.integral_comp_div g Mr
  rw [abs_of_pos hMr, smul_eq_mul] at hcomp_div
  rw [hcomp_div] at hint_u
  exact eq_div_iff hMr.ne' |>.mpr (by linarith)

/-- Core shifted-square lattice discrepancy for a reduced basis `(e₁, e₂)` normalized so that
`0 < e₁.1`, `|e₁.2| ≤ e₁.1`, `e₁.1 * e₂.2 - e₁.2 * e₂.1 = M`, `e₁.1⁴ ≤ 4 M²`, and `M ≤ K · e₁.1³`. -/
private lemma abs_card_shifted_square_basis_pos {a b s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    {M : ℕ} (hM : 1 ≤ M) {e₁ e₂ : ℤ × ℤ} (hd : e₁.1 * e₂.2 - e₁.2 * e₂.1 = (M : ℤ))
    (he1_pos : 0 < e₁.1) (he2_le : e₁.2.natAbs ≤ e₁.1.natAbs)
    (h4 : (e₁.1 : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2) (h3 : (M : ℝ) ≤ K * (e₁.1 : ℝ) ^ 3) :
    |((#((sqBoxFinset a b s).filter (fun z =>
          ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2))) : ℕ) : ℝ) -
        s ^ 2 / (M : ℝ)| ≤
      1 + 7 * (K ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) := by
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hMr_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hMr1
  have hv1_1 : (1 : ℝ) ≤ (e₁.1 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ e₁.1 by omega)
  have hv1_pos : (0 : ℝ) < (e₁.1 : ℝ) := zero_lt_one.trans_le hv1_1
  have hv2_abs : |(e₁.2 : ℝ)| ≤ (e₁.1 : ℝ) := by
    have h1 : |(e₁.2 : ℝ)| = (e₁.2.natAbs : ℝ) := by
      have h := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs e₁.2)
      simp only [Int.cast_abs, Int.cast_natCast] at h; exact h
    have h2 : (e₁.1.natAbs : ℝ) = (e₁.1 : ℝ) := by
      have h : (e₁.1.natAbs : ℤ) = e₁.1 := Int.natAbs_of_nonneg he1_pos.le
      exact congrArg (Int.cast : ℤ → ℝ) h
    rw [h1, ← h2]; exact Nat.cast_le.mpr he2_le
  have hd_r : (e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ) = (M : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hd
    push_cast at h; exact h
  set L : ℝ := s / (e₁.1 : ℝ)
  have hL_pos : 0 < L := div_pos hs hv1_pos
  set q_c : ℝ := ((e₁.1 : ℝ) * (b + s / 2) - (e₁.2 : ℝ) * (a + s / 2)) / (M : ℝ)
  set R_q : ℝ := (e₁.1 : ℝ) * s / (M : ℝ)
  have hRq_pos : 0 < R_q := by dsimp [R_q]; positivity
  have hcramer_q : ∀ p q : ℝ,
      a ≤ p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ) → p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ) ≤ a + s →
      b ≤ p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ) → p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ) ≤ b + s →
      q_c - R_q ≤ q ∧ q ≤ q_c + R_q := by
    intro p q hx1 hx2 hy1 hy2
    set dx : ℝ := (p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ)) - (a + s / 2)
    set dy : ℝ := (p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ)) - (b + s / 2)
    have hdx : |dx| ≤ s / 2 := abs_le.mpr ⟨by dsimp [dx]; linarith, by dsimp [dx]; linarith⟩
    have hdy : |dy| ≤ s / 2 := abs_le.mpr ⟨by dsimp [dy]; linarith, by dsimp [dy]; linarith⟩
    have hid : q * (M : ℝ) - ((e₁.1 : ℝ) * (b + s / 2) - (e₁.2 : ℝ) * (a + s / 2)) =
        (e₁.1 : ℝ) * dy - (e₁.2 : ℝ) * dx := by
      dsimp [dx, dy]; rw [← hd_r]; ring
    have habs_diff : |q * (M : ℝ) - ((e₁.1 : ℝ) * (b + s / 2) - (e₁.2 : ℝ) * (a + s / 2))| ≤
        (e₁.1 : ℝ) * s := by
      rw [hid]
      calc |(e₁.1 : ℝ) * dy - (e₁.2 : ℝ) * dx|
          ≤ |(e₁.1 : ℝ) * dy| + |(e₁.2 : ℝ) * dx| := abs_sub _ _
        _ = (e₁.1 : ℝ) * |dy| + |(e₁.2 : ℝ)| * |dx| := by
            rw [abs_mul, abs_mul, abs_of_pos hv1_pos]
        _ ≤ (e₁.1 : ℝ) * (s / 2) + (e₁.1 : ℝ) * (s / 2) := add_le_add
            (mul_le_mul_of_nonneg_left hdy hv1_pos.le)
            (mul_le_mul hv2_abs hdx (abs_nonneg _) hv1_pos.le)
        _ = (e₁.1 : ℝ) * s := by ring
    have hdiv : |q - q_c| ≤ R_q := by
      have h1 : |q - q_c| * (M : ℝ) =
          |q * (M : ℝ) - ((e₁.1 : ℝ) * (b + s / 2) - (e₁.2 : ℝ) * (a + s / 2))| := by
        have hsub_eq : (q - q_c) * (M : ℝ) =
            q * (M : ℝ) - ((e₁.1 : ℝ) * (b + s / 2) - (e₁.2 : ℝ) * (a + s / 2)) := by
          dsimp [q_c]; field_simp [hMr_pos.ne']
        rw [← hsub_eq, abs_mul, abs_of_pos hMr_pos]
      dsimp [R_q]; rw [le_div_iff₀ hMr_pos]; linarith
    exact ⟨by linarith [(abs_le.mp hdiv).1], by linarith [(abs_le.mp hdiv).2]⟩
  let α₁ : ℝ → ℝ := fun q => (a - q * (e₂.1 : ℝ)) / (e₁.1 : ℝ)
  let β₁ : ℝ → ℝ := fun q => (a + s - q * (e₂.1 : ℝ)) / (e₁.1 : ℝ)
  let α : ℝ → ℝ := fun q =>
    if e₁.2 = 0 then
      (if b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s then α₁ q else β₁ q + 1)
    else
      max (α₁ q) (if 0 < (e₁.2 : ℝ) then (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
        else (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ))
  let β : ℝ → ℝ := fun q =>
    if e₁.2 = 0 then
      β₁ q
    else
      min (β₁ q) (if 0 < (e₁.2 : ℝ) then (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
        else (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ))
  have hmem_p : ∀ p q : ℝ,
      (a ≤ p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ) ∧ p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ) ≤ a + s ∧
        b ≤ p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ) ∧ p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ) ≤ b + s) ↔
      (α q ≤ p ∧ p ≤ β q) := by
    intro p q
    have h1 : (a ≤ p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ) ∧ p * (e₁.1 : ℝ) + q * (e₂.1 : ℝ) ≤ a + s) ↔
        (α₁ q ≤ p ∧ p ≤ β₁ q) := by
      dsimp [α₁, β₁]
      rw [div_le_iff₀ hv1_pos, le_div_iff₀ hv1_pos]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases he20 : e₁.2 = 0
    · dsimp [α, β]; simp only [he20, Int.cast_zero, ↓reduceIte, mul_zero, zero_add]
      by_cases hqb : b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s
      · simp only [hqb, ↓reduceIte, and_true]; exact h1
      · simp only [hqb, ↓reduceIte, and_false, false_iff]
        intro ⟨hp1, hp2⟩; linarith
    · have hv2_ne : (e₁.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr he20
      dsimp [α, β]; simp only [he20, ↓reduceIte, max_le_iff, le_min_iff]
      have h2 : (b ≤ p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ) ∧ p * (e₁.2 : ℝ) + q * (e₂.2 : ℝ) ≤ b + s) ↔
          ((if 0 < (e₁.2 : ℝ) then (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
              else (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)) ≤ p ∧
            p ≤ (if 0 < (e₁.2 : ℝ) then (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
              else (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ))) := by
        rcases lt_or_gt_of_ne hv2_ne with hv2_neg | hv2_pos
        · have hn : ¬ (0 < (e₁.2 : ℝ)) := not_lt.mpr hv2_neg.le
          simp only [hn, ↓reduceIte]
          rw [div_le_iff_of_neg hv2_neg, le_div_iff_of_neg hv2_neg]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        · simp only [hv2_pos, ↓reduceIte]
          rw [div_le_iff₀ hv2_pos, le_div_iff₀ hv2_pos]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      tauto
  let g : ℝ → ℝ := fun q => max 0 (β q - α q)
  have hg_lo : ∀ q : ℝ, 0 ≤ g q := fun _ => le_max_left _ _
  have hg_hi : ∀ q : ℝ, g q ≤ L := by
    intro q; dsimp [g]
    refine max_le hL_pos.le ?_
    have hdiff : β₁ q - α₁ q = L := by dsimp [α₁, β₁, L]; field_simp [hv1_pos.ne']; ring
    by_cases he20 : e₁.2 = 0
    · dsimp [α, β]; simp only [he20, ↓reduceIte]
      split_ifs <;> linarith [hL_pos]
    · dsimp [α, β]; simp only [he20, ↓reduceIte]
      linarith [min_le_left (β₁ q)
        (if 0 < (e₁.2 : ℝ) then (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
          else (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)),
        le_max_left (α₁ q)
        (if 0 < (e₁.2 : ℝ) then (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
          else (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ))]
  have hg_supp_cramer : ∀ q : ℝ, (q < q_c - R_q ∨ q_c + R_q < q) →
      g q = 0 ∧ #(Finset.Icc (Int.ceil (α q)) (Int.floor (β q))) = 0 := by
    intro q hq_out
    have hlt : β q < α q := by
      by_contra hge; push Not at hge
      have hmem := (hmem_p (α q) q).mpr ⟨le_rfl, hge⟩
      have hcq := hcramer_q (α q) q hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2
      rcases hq_out with h1 | h2 <;> linarith
    refine ⟨max_eq_left (by linarith), ?_⟩
    have hlt_r : (Int.floor (β q) : ℝ) < (Int.ceil (α q) : ℝ) :=
      (Int.floor_le _).trans_lt (hlt.trans_le (Int.le_ceil _))
    have hlt_z : Int.floor (β q) < Int.ceil (α q) := by exact_mod_cast hlt_r
    exact Finset.card_eq_zero.mpr (Finset.Icc_eq_empty_of_lt hlt_z)
  set N : ℤ := max 1 (Int.ceil (|q_c| + R_q) + 2)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_bound : |q_c| + R_q + 2 ≤ (N : ℝ) := by
    have h1 : |q_c| + R_q ≤ (Int.ceil (|q_c| + R_q) : ℝ) := Int.le_ceil _
    have h2 : ((Int.ceil (|q_c| + R_q) + 2 : ℤ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right 1 (Int.ceil (|q_c| + R_q) + 2))
    push_cast at h2; linarith
  have hqc_lo : -(N : ℝ) + 2 ≤ q_c - R_q := by linarith [neg_abs_le q_c]
  have hqc_hi : q_c + R_q ≤ (N : ℝ) - 2 := by linarith [le_abs_self q_c]
  have hg_suppN : ∀ x : ℝ, x ≤ -(N : ℝ) + 1 ∨ (N : ℝ) ≤ x → g x = 0 := by
    intro x hx
    refine (hg_supp_cramer x ?_).1
    rcases hx with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  set Q_act : Finset ℤ := Finset.Icc (Int.ceil (q_c - R_q)) (Int.floor (q_c + R_q))
  have hQ_sub : Q_act ⊆ Finset.Icc (-N) N := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
    have hr1 : ((-N : ℤ) : ℝ) < (q : ℝ) := by
      have hceil : q_c - R_q ≤ (q : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast h1)
      push_cast; linarith
    have hr2 : (q : ℝ) < (N : ℝ) := by
      have hfl : (q : ℝ) ≤ q_c + R_q := (by exact_mod_cast h2 : (q : ℝ) ≤ _).trans (Int.floor_le _)
      linarith
    have hz1 : -N < q := by exact_mod_cast hr1
    have hz2 : q < N := by exact_mod_cast hr2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let pSet : ℤ → Finset ℤ := fun q => Finset.Icc (Int.ceil (α (q : ℝ))) (Int.floor (β (q : ℝ)))
  have hcard_eq_sum :
      #((sqBoxFinset a b s).filter (fun z =>
          ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2))) =
        ∑ q ∈ Q_act, #(pSet q) := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun qp _ => (qp.2 * e₁.1 + qp.1 * e₂.1, qp.2 * e₁.2 + qp.1 * e₂.2))
      (fun qp hqp => ?_) (fun qp₁ _ qp₂ _ heq => ?_) (fun z hz => ?_)
    · obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hqp
      obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
      have hp_lo : α (qp.1 : ℝ) ≤ (qp.2 : ℝ) := Int.ceil_le.mp hp1
      have hp_hi : (qp.2 : ℝ) ≤ β (qp.1 : ℝ) := Int.le_floor.mp hp2
      have hm := (hmem_p (qp.2 : ℝ) (qp.1 : ℝ)).mpr ⟨hp_lo, hp_hi⟩
      rw [Finset.mem_filter, mem_sqBoxFinset]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨qp.2, qp.1, rfl⟩⟩
      · push_cast; exact hm.1
      · push_cast; exact hm.2.1
      · push_cast; exact hm.2.2.1
      · push_cast; exact hm.2.2.2
    · have h1 : qp₁.2 * e₁.1 + qp₁.1 * e₂.1 = qp₂.2 * e₁.1 + qp₂.1 * e₂.1 :=
        congrArg Prod.fst heq
      have h2 : qp₁.2 * e₁.2 + qp₁.1 * e₂.2 = qp₂.2 * e₁.2 + qp₂.1 * e₂.2 :=
        congrArg Prod.snd heq
      have hM_ne : (M : ℤ) ≠ 0 := by omega
      have hq_eq : (qp₁.1 - qp₂.1) * (M : ℤ) = 0 := by
        rw [← hd]; linear_combination e₁.1 * h2 - e₁.2 * h1
      have hp_eq : (qp₁.2 - qp₂.2) * (M : ℤ) = 0 := by
        rw [← hd]; linear_combination e₂.2 * h1 - e₂.1 * h2
      have hq12 : qp₁.1 = qp₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hq_eq).resolve_right hM_ne)
      have hp12 : qp₁.2 = qp₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hp_eq).resolve_right hM_ne)
      cases qp₁; cases qp₂; simp only [Sigma.mk.inj_iff] at *; exact ⟨hq12, heq_of_eq hp12⟩
    · obtain ⟨hz_box, ⟨p, q, rfl⟩⟩ := Finset.mem_filter.mp hz
      rw [mem_sqBoxFinset] at hz_box
      have hx1 : a ≤ (p : ℝ) * (e₁.1 : ℝ) + (q : ℝ) * (e₂.1 : ℝ) := by push_cast at hz_box; exact hz_box.1.1
      have hx2 : (p : ℝ) * (e₁.1 : ℝ) + (q : ℝ) * (e₂.1 : ℝ) ≤ a + s := by push_cast at hz_box; exact hz_box.1.2
      have hy1 : b ≤ (p : ℝ) * (e₁.2 : ℝ) + (q : ℝ) * (e₂.2 : ℝ) := by push_cast at hz_box; exact hz_box.2.1
      have hy2 : (p : ℝ) * (e₁.2 : ℝ) + (q : ℝ) * (e₂.2 : ℝ) ≤ b + s := by push_cast at hz_box; exact hz_box.2.2
      have hcq := hcramer_q (p : ℝ) (q : ℝ) hx1 hx2 hy1 hy2
      have hmp := (hmem_p (p : ℝ) (q : ℝ)).mp ⟨hx1, hx2, hy1, hy2⟩
      refine ⟨⟨q, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr hcq.1, Int.le_floor.mpr hcq.2⟩,
        Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hmp.1, Int.le_floor.mpr hmp.2⟩⟩, rfl⟩
  have hsum_g_eq : ∑ q ∈ Finset.Icc (-N) N, g (q : ℝ) = ∑ q ∈ Q_act, g (q : ℝ) := by
    symm
    refine Finset.sum_subset hQ_sub fun q _ hq_not => ?_
    rw [Finset.mem_Icc, not_and_or] at hq_not
    refine (hg_supp_cramer (q : ℝ) ?_).1
    rcases hq_not with h1 | h2
    · push Not at h1
      exact Or.inl (by
        by_contra hc; push Not at hc
        have : Int.ceil (q_c - R_q) ≤ q := Int.ceil_le.mpr hc
        omega)
    · push Not at h2
      exact Or.inr (by
        by_contra hc; push Not at hc
        have : q ≤ Int.floor (q_c + R_q) := Int.le_floor.mpr hc
        omega)
  have hstep1 :
      |((#((sqBoxFinset a b s).filter (fun z =>
          ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2))) : ℕ) : ℝ) -
        ∑ q ∈ Finset.Icc (-N) N, g (q : ℝ)| ≤ 2 * R_q + 1 := by
    rw [hcard_eq_sum, hsum_g_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have h1 : |∑ q ∈ Q_act, (((#(pSet q) : ℕ) : ℝ) - g (q : ℝ))| ≤
        ∑ _q ∈ Q_act, (1 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ => abs_card_Icc_ceil_floor_sub_max_le _ _)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hQ_card : ((#Q_act : ℕ) : ℝ) ≤ 2 * R_q + 1 := by
      have hbd := abs_card_Icc_ceil_floor_sub_len_le (by linarith : q_c - R_q ≤ q_c + R_q)
      have := (abs_le.mp hbd).2
      dsimp [Q_act]; linarith
    exact h1.trans hQ_card
  have hstep2 : |(∑ q ∈ Finset.Icc (-N) N, g (q : ℝ)) - s ^ 2 / (M : ℝ)| ≤ 3 * L := by
    by_cases he20 : e₁.2 = 0
    · have hv1u2 : (e₁.1 : ℝ) * (e₂.2 : ℝ) = (M : ℝ) := by
        simpa [he20] using hd_r
      have hu2_pos : (0 : ℝ) < (e₂.2 : ℝ) := by
        by_contra hnp; push Not at hnp
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hv1_pos.le hnp]
      let J : Set ℝ := Set.Icc (b / (e₂.2 : ℝ)) ((b + s) / (e₂.2 : ℝ))
      have hg_ind : g = J.indicator (fun _ => L) := by
        ext q
        have hiff : (b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s) ↔ q ∈ J := by
          dsimp [J]; rw [Set.mem_Icc, div_le_iff₀ hu2_pos, le_div_iff₀ hu2_pos]
        dsimp [g, α, β]; simp only [he20, ↓reduceIte]
        by_cases hqJ : q ∈ J
        · have hcond : b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s := hiff.mpr hqJ
          have hite : (if b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s then α₁ q else β₁ q + 1) =
              α₁ q := ite_eq_left_of_eq_true _ _ (eq_true hcond)
          rw [hite, Set.indicator_of_mem hqJ]
          have hd1 : β₁ q - α₁ q = L := by dsimp [α₁, β₁, L]; field_simp [hv1_pos.ne']; ring
          rw [hd1, max_eq_right hL_pos.le]
        · have hncond : ¬ (b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s) := fun h => hqJ (hiff.mp h)
          have hite : (if b ≤ q * (e₂.2 : ℝ) ∧ q * (e₂.2 : ℝ) ≤ b + s then α₁ q else β₁ q + 1) =
              β₁ q + 1 := ite_eq_right_of_eq_false _ _ (eq_false hncond)
          rw [hite, Set.indicator_of_notMem hqJ]
          exact max_eq_left (by linarith)
      have hint_g : Integrable g := by
        rw [hg_ind, integrable_indicator_iff measurableSet_Icc]
        refine integrableOn_const ?_
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hint_val : (∫ q : ℝ, g q) = s ^ 2 / (M : ℝ) := by
        rw [hg_ind, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by
            have : b / (e₂.2 : ℝ) ≤ (b + s) / (e₂.2 : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hu2_pos.le
            linarith), smul_eq_mul]
        have : ((b + s) / (e₂.2 : ℝ) - b / (e₂.2 : ℝ)) * L = s ^ 2 / ((e₁.1 : ℝ) * (e₂.2 : ℝ)) := by
          dsimp [L]; field_simp [hv1_pos.ne', hu2_pos.ne']; ring
        rw [this, hv1u2]
      have hmono : MonotoneOn g (Set.Iic (b / (e₂.2 : ℝ))) := by
        intro x hx y hy hxy
        rw [hg_ind]
        by_cases hx_eq : x = b / (e₂.2 : ℝ)
        · have hy_eq : y = b / (e₂.2 : ℝ) := le_antisymm hy (hx_eq ▸ hxy)
          rw [hx_eq, hy_eq]
        · have hx_lt : x < b / (e₂.2 : ℝ) := lt_of_le_of_ne hx hx_eq
          have hx_not : x ∉ J := fun hm => not_le.mpr hx_lt hm.1
          rw [Set.indicator_of_notMem hx_not, ← hg_ind]
          exact hg_lo y
      have hanti : AntitoneOn g (Set.Ici (b / (e₂.2 : ℝ))) := by
        intro x hx y hy hxy
        rw [hg_ind]
        by_cases hy_hi : y ≤ (b + s) / (e₂.2 : ℝ)
        · have hxJ : x ∈ J := ⟨hx, hxy.trans hy_hi⟩
          have hyJ : y ∈ J := ⟨hx.trans hxy, hy_hi⟩
          rw [Set.indicator_of_mem hxJ, Set.indicator_of_mem hyJ]
        · push Not at hy_hi
          have hy_not : y ∉ J := fun hm => not_le.mpr hy_hi hm.2
          rw [Set.indicator_of_notMem hy_not, ← hg_ind]
          exact hg_lo x
      rw [← hint_val]
      exact abs_sum_sub_integral_of_unimodal hL_pos.le hN1 hg_lo hg_hi hg_suppN hmono hanti hint_g
    · have hv2_ne : (e₁.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr he20
      have hv2_abs_pos : 0 < |(e₁.2 : ℝ)| := abs_pos.mpr hv2_ne
      let α₂ : ℝ → ℝ := fun q =>
        if 0 < (e₁.2 : ℝ) then (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
        else (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
      let β₂ : ℝ → ℝ := fun q =>
        if 0 < (e₁.2 : ℝ) then (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
        else (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ)
      have hg_eq : ∀ q : ℝ, g q = max 0 (min (β₁ q) (β₂ q) - max (α₁ q) (α₂ q)) := by
        intro q; dsimp [g, α, β, α₂, β₂]; simp [he20]
      have hcont_α₂ : Continuous α₂ := by
        by_cases hv : 0 < (e₁.2 : ℝ)
        · have : α₂ = fun q => (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ) := by ext q; simp [α₂, hv]
          rw [this]; fun_prop
        · have : α₂ = fun q => (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ) := by ext q; simp [α₂, hv]
          rw [this]; fun_prop
      have hcont_β₂ : Continuous β₂ := by
        by_cases hv : 0 < (e₁.2 : ℝ)
        · have : β₂ = fun q => (b + s - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ) := by ext q; simp [β₂, hv]
          rw [this]; fun_prop
        · have : β₂ = fun q => (b - q * (e₂.2 : ℝ)) / (e₁.2 : ℝ) := by ext q; simp [β₂, hv]
          rw [this]; fun_prop
      have hcont_g : Continuous g := by
        have hfun : g = fun q => max 0 (min (β₁ q) (β₂ q) - max (α₁ q) (α₂ q)) :=
          funext hg_eq
        rw [hfun]
        have hc1 : Continuous α₁ := by dsimp [α₁]; fun_prop
        have hc2 : Continuous β₁ := by dsimp [β₁]; fun_prop
        exact continuous_const.max ((hc2.min hcont_β₂).sub (hc1.max hcont_α₂))
      have hsupp_cpt : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          (K := Set.Icc (-(N : ℝ)) (N : ℝ)) fun x hx => ?_
        rw [Function.mem_support] at hx
        by_contra hnot
        rw [Set.mem_Icc, not_and_or] at hnot
        apply hx; apply hg_suppN x
        rcases hnot with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hint_g : Integrable g := hcont_g.integrable_of_hasCompactSupport hsupp_cpt
      let μ : ℝ := (M : ℝ) / ((e₁.1 : ℝ) * |(e₁.2 : ℝ)|)
      have hμ_pos : 0 < μ := div_pos hMr_pos (mul_pos hv1_pos hv2_abs_pos)
      let A₀ : ℝ := if 0 < (e₁.2 : ℝ)
        then ((a + s) * (e₁.2 : ℝ) - b * (e₁.1 : ℝ)) / ((e₁.1 : ℝ) * (e₁.2 : ℝ))
        else (b * (e₁.1 : ℝ) - a * (e₁.2 : ℝ)) / ((e₁.1 : ℝ) * (e₁.2 : ℝ))
      let B₀ : ℝ := if 0 < (e₁.2 : ℝ)
        then ((b + s) * (e₁.1 : ℝ) - a * (e₁.2 : ℝ)) / ((e₁.1 : ℝ) * (e₁.2 : ℝ))
        else ((a + s) * (e₁.2 : ℝ) - (b + s) * (e₁.1 : ℝ)) / ((e₁.1 : ℝ) * (e₁.2 : ℝ))
      have hmin4 : ∀ a1 a2 b1 b2 : ℝ,
          min b1 b2 - max a1 a2 = min (min (b1 - a1) (b2 - a2)) (min (b1 - a2) (b2 - a1)) := by
        intro a1 a2 b1 b2; simp only [min_def, max_def]; split_ifs <;> linarith
      have hg_form : g = fun q =>
          max 0 (min (min L (s / |(e₁.2 : ℝ)|)) (min (A₀ + μ * q) (B₀ - μ * q))) := by
        ext q
        rw [hg_eq q, hmin4]
        congr 1
        have hc1 : β₁ q - α₁ q = L := by dsimp [α₁, β₁, L]; field_simp [hv1_pos.ne']; ring
        rcases lt_or_gt_of_ne hv2_ne with hv2_neg | hv2_pos
        · have hn : ¬ (0 < (e₁.2 : ℝ)) := not_lt.mpr hv2_neg.le
          have habs : |(e₁.2 : ℝ)| = -(e₁.2 : ℝ) := abs_of_neg hv2_neg
          have hc2 : β₂ q - α₂ q = s / |(e₁.2 : ℝ)| := by
            dsimp [α₂, β₂]; simp only [hn, ↓reduceIte, habs]
            field_simp [hv2_ne]; ring
          have hl1 : β₁ q - α₂ q = B₀ - μ * q := by
            dsimp [β₁, α₂, B₀, μ]; simp only [hn, ↓reduceIte, habs, mul_neg, div_neg]
            field_simp [hv1_pos.ne', hv2_ne]
            rw [← hd_r]; ring
          have hl2 : β₂ q - α₁ q = A₀ + μ * q := by
            dsimp [β₂, α₁, A₀, μ]; simp only [hn, ↓reduceIte, habs, mul_neg, div_neg]
            field_simp [hv1_pos.ne', hv2_ne]
            rw [← hd_r]; ring
          rw [hc1, hc2, hl1, hl2, min_comm (B₀ - μ * q) (A₀ + μ * q)]
        · have habs : |(e₁.2 : ℝ)| = (e₁.2 : ℝ) := abs_of_pos hv2_pos
          have hc2 : β₂ q - α₂ q = s / |(e₁.2 : ℝ)| := by
            dsimp [α₂, β₂]; simp only [hv2_pos, ↓reduceIte, habs]
            field_simp [hv2_ne]; ring
          have hl1 : β₁ q - α₂ q = A₀ + μ * q := by
            dsimp [β₁, α₂, A₀, μ]; simp only [hv2_pos, ↓reduceIte, habs]
            field_simp [hv1_pos.ne', hv2_ne]; linear_combination q * hd_r
          have hl2 : β₂ q - α₁ q = B₀ - μ * q := by
            dsimp [β₂, α₁, B₀, μ]; simp only [hv2_pos, ↓reduceIte, habs]
            field_simp [hv1_pos.ne', hv2_ne]; linear_combination -q * hd_r
          rw [hc1, hc2, hl1, hl2]
      obtain ⟨hmono, hanti⟩ := unimodal_of_two_lines L (s / |(e₁.2 : ℝ)|) A₀ B₀ μ hμ_pos
      rw [← hg_form] at hmono hanti
      have hint_val : (∫ q : ℝ, g q) = s ^ 2 / (M : ℝ) :=
        integral_shear_slice hs hMr_pos hd_r hmem_p hcont_g hg_suppN
      rw [← hint_val]
      exact abs_sum_sub_integral_of_unimodal hL_pos.le hN1 hg_lo hg_hi hg_suppN hmono hanti hint_g
  obtain ⟨hb1, hb2⟩ := rpow_div_rpow_bounds hv1_1 hMr1 hK h4 h3
  set C_lat : ℝ := ((#((sqBoxFinset a b s).filter (fun z =>
      ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2))) : ℕ) : ℝ)
  set S_g : ℝ := ∑ q ∈ Finset.Icc (-N) N, g (q : ℝ)
  have htri : |C_lat - s ^ 2 / (M : ℝ)| ≤ (2 * R_q + 1) + 3 * L := by
    have hadd := abs_add_le (C_lat - S_g) (S_g - s ^ 2 / (M : ℝ))
    rw [sub_add_sub_cancel] at hadd
    exact hadd.trans (add_le_add hstep1 hstep2)
  have hK13_ge1 : 1 ≤ K ^ (1 / 3 : ℝ) := Real.one_le_rpow hK (by norm_num)
  have hRq_bd : 2 * R_q ≤ 4 * (K ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) := by
    have h1 : R_q = s * ((e₁.1 : ℝ) / (M : ℝ)) := by dsimp [R_q]; ring
    have h2 : s * ((e₁.1 : ℝ) / (M : ℝ)) ≤ s * (2 / (M : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb1 hs.le
    have h3' : 2 * (s * (2 / (M : ℝ) ^ (1 / 3 : ℝ))) = 4 * 1 * (s / (M : ℝ) ^ (1 / 3 : ℝ)) := by ring
    have h4' : 4 * 1 * (s / (M : ℝ) ^ (1 / 3 : ℝ)) ≤
        4 * (K ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hs.le (Real.rpow_nonneg hMr_pos.le _))
    linarith
  have hL_bd : 3 * L ≤ 3 * (K ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) := by
    have h1 : L = s * (1 / (e₁.1 : ℝ)) := by dsimp [L]; ring
    have h2 : s * (1 / (e₁.1 : ℝ)) ≤ s * (K ^ (1 / 3 : ℝ) / (M : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb2 hs.le
    linarith [show 3 * (s * (K ^ (1 / 3 : ℝ) / (M : ℝ) ^ (1 / 3 : ℝ))) =
      3 * (K ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) by ring]
  linarith

private lemma abs_card_shifted_square_basis_first {a b s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    {M : ℕ} (hM : 1 ≤ M) {e₁ e₂ : ℤ × ℤ} (hd : e₁.1 * e₂.2 - e₁.2 * e₂.1 = (M : ℤ))
    (he1_ne : e₁.1 ≠ 0) (he2_le : e₁.2.natAbs ≤ e₁.1.natAbs)
    (h4 : (e₁.1.natAbs : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2)
    (h3 : (M : ℝ) ≤ K * (e₁.1.natAbs : ℝ) ^ 3) :
    |((#((sqBoxFinset a b s).filter (fun z =>
          ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2))) : ℕ) : ℝ) -
        s ^ 2 / (M : ℝ)| ≤
      1 + 7 * (K ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) := by
  rcases lt_or_gt_of_ne he1_ne with hneg | hpos
  · let e₁' : ℤ × ℤ := (-e₁.1, -e₁.2)
    let e₂' : ℤ × ℤ := (-e₂.1, -e₂.2)
    have hd' : e₁'.1 * e₂'.2 - e₁'.2 * e₂'.1 = (M : ℤ) := by
      rw [← hd]; dsimp [e₁', e₂']; ring
    have hpos' : 0 < e₁'.1 := by dsimp [e₁']; omega
    have hle' : e₁'.2.natAbs ≤ e₁'.1.natAbs := by dsimp [e₁']; simpa using he2_le
    have hnat' : (e₁'.1 : ℝ) = (e₁.1.natAbs : ℝ) := by
      have h : (e₁.1.natAbs : ℤ) = -e₁.1 := Int.ofNat_natAbs_of_nonpos hneg.le
      dsimp [e₁']
      exact (congrArg (Int.cast : ℤ → ℝ) h).symm
    have hset : (sqBoxFinset a b s).filter (fun z =>
        ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2)) =
      (sqBoxFinset a b s).filter (fun z =>
        ∃ p q : ℤ, z = (p * e₁'.1 + q * e₂'.1, p * e₁'.2 + q * e₂'.2)) := by
      ext z; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      constructor
      · rintro ⟨p, q, rfl⟩; refine ⟨-p, -q, ?_⟩; dsimp [e₁', e₂']; ext <;> ring
      · rintro ⟨p, q, rfl⟩; refine ⟨-p, -q, ?_⟩; dsimp [e₁', e₂']; ext <;> ring
    rw [hset]
    exact abs_card_shifted_square_basis_pos hs hK hM hd' hpos' hle'
      (by rwa [hnat']) (by rwa [hnat'])
  · have hnat : (e₁.1 : ℝ) = (e₁.1.natAbs : ℝ) := by
      have h : (e₁.1.natAbs : ℤ) = e₁.1 := Int.natAbs_of_nonneg hpos.le
      exact (congrArg (Int.cast : ℤ → ℝ) h).symm
    exact abs_card_shifted_square_basis_pos hs hK hM hd hpos he2_le
      (by rwa [hnat]) (by rwa [hnat])

/-- **Shifted-Square 2D Congruence Sublattice Asymptotic (`abs_card_shifted_square_congruence_sub_le`)**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), every shifted closed square
`Q = [a, a + s] × [b, b + s]` (`s ≥ 0`), every modulus `M ≥ 1`, and every `t : ℤ` with
`(M : ℤ) ∣ evalCubic c t 1`,
`|#(Q ∩ {z ∈ ℤ² : M ∣ (z.1 - t * z.2)}) - s² / M| ≤ 1 + 7 * (coeffSum c)^{1/3} * (s / M^{1/3})`. -/
theorem abs_card_shifted_square_congruence_sub_le {c : CubicCoeffs} (hc : NoRatRoot c)
    {a b s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 1 ≤ M) {t : ℤ} (ht : (M : ℤ) ∣ evalCubic c t 1) :
    |((#((sqBoxFinset a b s).filter (fun z => (M : ℤ) ∣ (z.1 - t * z.2))) : ℕ) : ℝ) -
        s ^ 2 / (M : ℝ)| ≤
      1 + 7 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (s / (M : ℝ) ^ (1 / 3 : ℝ)) := by
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hcard_Icc : ∀ x : ℝ, #(Finset.Icc (Int.ceil x) (Int.floor x)) ≤ 1 := fun x => by
      by_cases hle : Int.ceil x ≤ Int.floor x
      · have h1 : (Int.ceil x : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast hle
        have h2 : (Int.floor x : ℝ) ≤ (Int.ceil x : ℝ) := (Int.floor_le x).trans (Int.le_ceil x)
        have heq : Int.ceil x = Int.floor x := by exact_mod_cast le_antisymm h1 h2
        rw [heq, Finset.Icc_self, Finset.card_singleton]
      · push Not at hle
        rw [Finset.Icc_eq_empty_of_lt hle, Finset.card_empty]; omega
    have hbox_le : #(sqBoxFinset a b 0) ≤ 1 := by
      unfold sqBoxFinset; simp only [add_zero, Finset.card_product]
      exact (Nat.mul_le_mul (hcard_Icc a) (hcard_Icc b)).trans (by norm_num)
    have hf_le : #((sqBoxFinset a b 0).filter (fun z => (M : ℤ) ∣ (z.1 - t * z.2))) ≤ 1 :=
      (Finset.card_filter_le _ _).trans hbox_le
    have hf_r : ((#((sqBoxFinset a b 0).filter (fun z => (M : ℤ) ∣ (z.1 - t * z.2))) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast hf_le
    have hf_nn : (0 : ℝ) ≤ ((#((sqBoxFinset a b 0).filter (fun z => (M : ℤ) ∣ (z.1 - t * z.2))) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      mul_zero, add_zero]
    rw [abs_of_nonneg hf_nn]; exact hf_r
  · obtain ⟨e₁, e₂_raw, he₁_ne, _, _, _, hd_raw, hspan_raw, hn12, h34, hM_lb_fn⟩ :=
      exists_reduced_congruence_basis M hM t
    have hM_lb : (M : ℝ) ≤ coeffSum c * (height2 e₁ : ℝ) ^ 3 := hM_lb_fn hc ht
    let e₂ : ℤ × ℤ := (-e₂_raw.1, -e₂_raw.2)
    have hd : e₁.1 * e₂.2 - e₁.2 * e₂.1 = (M : ℤ) := by
      rw [← hd_raw]; dsimp [det2, e₂]; ring
    have hfilt : (sqBoxFinset a b s).filter (fun z => (M : ℤ) ∣ (z.1 - t * z.2)) =
        (sqBoxFinset a b s).filter (fun z =>
          ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2)) := by
      ext z; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      rw [show ((M : ℤ) ∣ (z.1 - t * z.2)) = inCongLattice M t z from rfl, hspan_raw z]
      constructor
      · rintro ⟨p, q, rfl⟩; refine ⟨p, -q, ?_⟩; dsimp [e₂]; ext <;> ring
      · rintro ⟨p, q, rfl⟩; refine ⟨p, -q, ?_⟩; dsimp [e₂]; ext <;> ring
    rw [hfilt]
    have hh1_pos : 1 ≤ height2 e₁ := by
      have hn1 : 0 < normSq2 e₁ := normSq2_pos_iff.mpr he₁_ne
      unfold height2; unfold normSq2 at hn1
      by_contra h0; push Not at h0
      have h10 : e₁.1.natAbs = 0 := by omega
      have h20 : e₁.2.natAbs = 0 := by omega
      rw [h10, h20] at hn1; norm_num at hn1
    have hh4_nat : (height2 e₁) ^ 4 ≤ 4 * M ^ 2 := by
      have hsq : (height2 e₁) ^ 2 ≤ normSq2 e₁ := (height2_sq_le_normSq2 e₁).1
      have h1 : (height2 e₁) ^ 4 ≤ normSq2 e₁ * normSq2 e₂_raw := by
        calc (height2 e₁) ^ 4 = (height2 e₁) ^ 2 * (height2 e₁) ^ 2 := by ring
          _ ≤ normSq2 e₁ * normSq2 e₁ := Nat.mul_le_mul hsq hsq
          _ ≤ normSq2 e₁ * normSq2 e₂_raw := Nat.mul_le_mul_left _ hn12
      nlinarith
    have hh4 : (height2 e₁ : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2 := by exact_mod_cast hh4_nat
    by_cases hcmp : e₁.2.natAbs ≤ e₁.1.natAbs
    · have hht : height2 e₁ = e₁.1.natAbs := max_eq_left hcmp
      have he1_ne : e₁.1 ≠ 0 := by
        intro h0; rw [h0] at hht; simp at hht; omega
      exact abs_card_shifted_square_basis_first hs_pos hK1 hM hd he1_ne hcmp
        (by rwa [← hht]) (by rwa [← hht])
    · push Not at hcmp
      have hht : height2 e₁ = e₁.2.natAbs := max_eq_right hcmp.le
      let e₁' : ℤ × ℤ := (e₁.2, e₁.1)
      let e₂' : ℤ × ℤ := (-e₂.2, -e₂.1)
      have hd' : e₁'.1 * e₂'.2 - e₁'.2 * e₂'.1 = (M : ℤ) := by
        rw [← hd]; dsimp [e₁', e₂']; ring
      have he1'_ne : e₁'.1 ≠ 0 := by
        intro h0; dsimp [e₁'] at h0; rw [h0] at hht; simp at hht; omega
      have hcmp' : e₁'.2.natAbs ≤ e₁'.1.natAbs := hcmp.le
      have hbij : #((sqBoxFinset a b s).filter (fun z =>
            ∃ p q : ℤ, z = (p * e₁.1 + q * e₂.1, p * e₁.2 + q * e₂.2))) =
          #((sqBoxFinset b a s).filter (fun z =>
            ∃ p q : ℤ, z = (p * e₁'.1 + q * e₂'.1, p * e₁'.2 + q * e₂'.2))) := by
        refine Finset.card_bij (fun z _ => (z.2, z.1)) (fun z hz => ?_)
          (fun z₁ _ z₂ _ h => by ext; exact congrArg Prod.snd h; exact congrArg Prod.fst h)
          (fun w hw => ?_)
        · obtain ⟨hb_z, ⟨p, q, rfl⟩⟩ := Finset.mem_filter.mp hz
          rw [mem_sqBoxFinset] at hb_z
          rw [Finset.mem_filter, mem_sqBoxFinset]
          refine ⟨⟨hb_z.2, hb_z.1⟩, ⟨p, -q, ?_⟩⟩
          dsimp [e₁', e₂']; ext <;> ring
        · obtain ⟨hb_w, ⟨p, q, hw_eq⟩⟩ := Finset.mem_filter.mp hw
          rw [mem_sqBoxFinset] at hb_w
          refine ⟨(w.2, w.1), ?_, by ext <;> rfl⟩
          rw [Finset.mem_filter, mem_sqBoxFinset]
          refine ⟨⟨hb_w.2, hb_w.1⟩, ⟨p, -q, ?_⟩⟩
          rw [hw_eq]; dsimp [e₁', e₂']; ext <;> ring
      rw [hbij]
      have hnat' : e₁'.1.natAbs = height2 e₁ := hht.symm
      exact abs_card_shifted_square_basis_first hs_pos hK1 hM hd' he1'_ne hcmp'
        (by rwa [hnat']) (by rwa [hnat'])

/-! ### Section 3B: Congruence-Farey Slope Spacing and `τ₂` / `τ₃` Summatory Bounds -/

/-- **Congruence-Farey Slope Spacing (`card_prim_slope_congruence_le`)**:
On any finite set `F` of primitive vectors `z = (x, y) ∈ ℤ²` with `0 < y ≤ Y₂`, slope
`x / y ∈ [a, b]` (`a ≤ b`), and `(m : ℤ) ∣ (x - t * y)` (`m ≥ 1`), distinct vectors have distinct
slopes separated by at least `m / Y₂²`, so `#F ≤ 1 + (b - a) * Y₂² / m`. -/
theorem card_prim_slope_congruence_le {F : Finset (ℤ × ℤ)} {m : ℕ} (hm : 1 ≤ m) {t : ℤ}
    {Y₂ a b : ℝ} (hY₂ : 0 < Y₂) (hab : a ≤ b)
    (hprim : ∀ z ∈ F, IsPrim2 z)
    (hy : ∀ z ∈ F, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ Y₂)
    (hslope : ∀ z ∈ F, a ≤ (z.1 : ℝ) / (z.2 : ℝ) ∧ (z.1 : ℝ) / (z.2 : ℝ) ≤ b)
    (hcong : ∀ z ∈ F, (m : ℤ) ∣ (z.1 - t * z.2)) :
    ((#F : ℕ) : ℝ) ≤ 1 + (b - a) * Y₂ ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set δ : ℝ := (m : ℝ) / Y₂ ^ 2
  have hδ_pos : 0 < δ := div_pos hm_pos (sq_pos_of_pos hY₂)
  set K : ℕ := Nat.floor ((b - a) / δ) + 1
  let φ : ℤ × ℤ → ℕ := fun z => Nat.floor (((z.1 : ℝ) / (z.2 : ℝ) - a) / δ)
  have hmaps : ∀ z ∈ F, φ z ∈ Finset.range K := by
    intro z hz
    rw [Finset.mem_range]
    have hle : ((z.1 : ℝ) / (z.2 : ℝ) - a) / δ ≤ (b - a) / δ :=
      div_le_div_of_nonneg_right (by linarith [(hslope z hz).2]) hδ_pos.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  have hinj : Set.InjOn φ (F : Set (ℤ × ℤ)) := by
    intro z₁ hz₁ z₂ hz₂ hφ
    by_contra hne
    have hy₁_pos : 0 < (z₁.2 : ℝ) := (hy z₁ hz₁).1
    have hy₂_pos : 0 < (z₂.2 : ℝ) := (hy z₂ hz₂).1
    have hy₁_z : 0 < z₁.2 := by exact_mod_cast hy₁_pos
    have hy₂_z : 0 < z₂.2 := by exact_mod_cast hy₂_pos
    set D : ℤ := z₂.1 * z₁.2 - z₁.1 * z₂.2
    have hD_ne : D ≠ 0 := by
      intro hD0
      have heq_mul : z₂.1 * z₁.2 = z₁.1 * z₂.2 := sub_eq_zero.mp hD0
      have hcop₁ : Nat.Coprime z₁.2.natAbs z₁.1.natAbs := by
        rw [Nat.coprime_comm]; exact hprim z₁ hz₁
      have hcop₂ : Nat.Coprime z₂.2.natAbs z₂.1.natAbs := by
        rw [Nat.coprime_comm]; exact hprim z₂ hz₂
      have hdvd₁ : z₁.2.natAbs ∣ z₂.2.natAbs := by
        refine hcop₁.dvd_of_dvd_mul_left ?_
        rw [← Int.natAbs_mul, ← heq_mul, Int.natAbs_mul]
        exact dvd_mul_left _ _
      have hdvd₂ : z₂.2.natAbs ∣ z₁.2.natAbs := by
        refine hcop₂.dvd_of_dvd_mul_left ?_
        rw [← Int.natAbs_mul, heq_mul, Int.natAbs_mul]
        exact dvd_mul_left _ _
      have habs_eq : z₁.2.natAbs = z₂.2.natAbs := Nat.dvd_antisymm hdvd₁ hdvd₂
      have hz2_eq : z₁.2 = z₂.2 := by omega
      rw [hz2_eq] at heq_mul
      have hz1_eq : z₁.1 = z₂.1 := mul_right_cancel₀ hy₂_z.ne' heq_mul.symm
      exact hne (Prod.ext hz1_eq hz2_eq)
    have hm_dvd_D : (m : ℤ) ∣ D := by
      have hid : D = (z₂.1 - t * z₂.2) * z₁.2 - (z₁.1 - t * z₁.2) * z₂.2 := by dsimp [D]; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left (hcong z₂ hz₂) _) (dvd_mul_of_dvd_left (hcong z₁ hz₁) _)
    have hm_le_D : m ≤ D.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) (Int.natCast_dvd.mp hm_dvd_D)
    have hm_le_Dr : (m : ℝ) ≤ |(D : ℝ)| := by
      have h1 : (m : ℝ) ≤ (D.natAbs : ℝ) := Nat.cast_le.mpr hm_le_D
      have h2 : (D.natAbs : ℝ) = |(D : ℝ)| := by
        have h := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs D)
        simp only [Int.cast_abs, Int.cast_natCast] at h; exact h.symm
      linarith
    have hy_prod : (z₁.2 : ℝ) * (z₂.2 : ℝ) ≤ Y₂ ^ 2 := by
      calc (z₁.2 : ℝ) * (z₂.2 : ℝ) ≤ Y₂ * Y₂ :=
            mul_le_mul (hy z₁ hz₁).2 (hy z₂ hz₂).2 hy₂_pos.le hY₂.le
        _ = Y₂ ^ 2 := (sq Y₂).symm
    have hgap : δ ≤ |(z₂.1 : ℝ) / (z₂.2 : ℝ) - (z₁.1 : ℝ) / (z₁.2 : ℝ)| := by
      have hdiff : (z₂.1 : ℝ) / (z₂.2 : ℝ) - (z₁.1 : ℝ) / (z₁.2 : ℝ) =
          (D : ℝ) / ((z₁.2 : ℝ) * (z₂.2 : ℝ)) := by
        dsimp [D]; field_simp [hy₁_pos.ne', hy₂_pos.ne']; push_cast; ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos hy₁_pos hy₂_pos)]
      dsimp [δ]
      calc (m : ℝ) / Y₂ ^ 2 ≤ |(D : ℝ)| / Y₂ ^ 2 :=
            div_le_div_of_nonneg_right hm_le_Dr (sq_nonneg Y₂)
        _ ≤ |(D : ℝ)| / ((z₁.2 : ℝ) * (z₂.2 : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hy₁_pos hy₂_pos) hy_prod
    set x₁ : ℝ := ((z₁.1 : ℝ) / (z₁.2 : ℝ) - a) / δ
    set x₂ : ℝ := ((z₂.1 : ℝ) / (z₂.2 : ℝ) - a) / δ
    have hx₁_nn : 0 ≤ x₁ := div_nonneg (by linarith [(hslope z₁ hz₁).1]) hδ_pos.le
    have hx₂_nn : 0 ≤ x₂ := div_nonneg (by linarith [(hslope z₂ hz₂).1]) hδ_pos.le
    have hfl₁_le : (φ z₁ : ℝ) ≤ x₁ := Nat.floor_le hx₁_nn
    have hfl₁_lt : x₁ < (φ z₁ : ℝ) + 1 := Nat.lt_floor_add_one x₁
    have hfl₂_le : (φ z₁ : ℝ) ≤ x₂ := by
      have : (φ z₂ : ℝ) ≤ x₂ := Nat.floor_le hx₂_nn
      simpa [hφ] using this
    have hfl₂_lt : x₂ < (φ z₁ : ℝ) + 1 := by
      have : x₂ < (φ z₂ : ℝ) + 1 := Nat.lt_floor_add_one x₂
      simpa [hφ] using this
    have hx_diff : |x₂ - x₁| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs_lt : |(z₂.1 : ℝ) / (z₂.2 : ℝ) - (z₁.1 : ℝ) / (z₁.2 : ℝ)| < δ := by
      have hid_s : (z₂.1 : ℝ) / (z₂.2 : ℝ) - (z₁.1 : ℝ) / (z₁.2 : ℝ) = (x₂ - x₁) * δ := by
        dsimp [x₁, x₂]; field_simp [hδ_pos.ne']; ring
      rw [hid_s, abs_mul, abs_of_pos hδ_pos]
      nlinarith
    linarith
  have hcard : #F ≤ K := by
    have := Finset.card_le_card_of_injOn φ hmaps hinj
    simpa [K] using this
  have hnn_ba : 0 ≤ (b - a) / δ := div_nonneg (sub_nonneg.mpr hab) hδ_pos.le
  calc ((#F : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hcard
    _ = (Nat.floor ((b - a) / δ) : ℝ) + 1 := by dsimp [K]; push_cast; ring
    _ ≤ (b - a) / δ + 1 := by linarith [Nat.floor_le hnn_ba]
    _ = 1 + (b - a) * Y₂ ^ 2 / (m : ℝ) := by dsimp [δ]; field_simp [hm_pos.ne', hY₂.ne']; ring

private lemma finset_sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- Dyadic-slab primitive box congruence bound: for every `Z ≥ 1`, `m ≥ 1`, and `t : ℤ`,
`#({z ∈ [-Z, Z]² : IsPrim2 z ∧ m ∣ (z.1 - t * z.2)}) ≤ 6 * (1 + log Z) + 32 * Z² / m`. -/
theorem card_prim_box_congruence_le {Z m : ℕ} (hZ : 1 ≤ Z) (hm : 1 ≤ m) (t : ℤ) :
    ((#(((Finset.Icc (-(Z : ℤ)) (Z : ℤ)) ×ˢ (Finset.Icc (-(Z : ℤ)) (Z : ℤ))).filter
        (fun z => IsPrim2 z ∧ (m : ℤ) ∣ (z.1 - t * z.2))) : ℕ) : ℝ) ≤
      6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  let B_Z : Finset (ℤ × ℤ) := (Finset.Icc (-(Z : ℤ)) (Z : ℤ)) ×ˢ (Finset.Icc (-(Z : ℤ)) (Z : ℤ))
  let S_all : Finset (ℤ × ℤ) := B_Z.filter (fun z => IsPrim2 z ∧ (m : ℤ) ∣ (z.1 - t * z.2))
  let S_zero : Finset (ℤ × ℤ) := S_all.filter (fun z => z.2 = 0)
  let S_pos : Finset (ℤ × ℤ) := S_all.filter (fun z => 0 < z.2)
  let S_neg : Finset (ℤ × ℤ) := S_all.filter (fun z => z.2 < 0)
  have hcov : S_all ⊆ (S_zero ∪ S_pos) ∪ S_neg := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter, S_zero, S_pos, S_neg]
    rcases lt_trichotomy z.2 0 with hlt | heq | hgt
    · exact Or.inr ⟨hz, hlt⟩
    · exact Or.inl (Or.inl ⟨hz, heq⟩)
    · exact Or.inl (Or.inr ⟨hz, hgt⟩)
  have hcard_zero : #S_zero ≤ 2 := by
    have hsub : S_zero ⊆ {(1, 0), (-1, 0)} := by
      intro z hz
      have h1 := Finset.mem_filter.mp hz
      have h2 := Finset.mem_filter.mp h1.1
      have hz_prim : IsPrim2 z := h2.2.1
      have hz20 : z.2 = 0 := h1.2
      unfold IsPrim2 at hz_prim
      rw [hz20] at hz_prim
      simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hz_prim
      have hpm : z.1 = 1 ∨ z.1 = -1 := Int.natAbs_eq_iff.mp hz_prim
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hpm with hpm | hpm
      · exact Or.inl (Prod.ext hpm hz20)
      · exact Or.inr (Prod.ext hpm hz20)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcard_neg_eq : #S_neg = #S_pos := by
    refine Finset.card_bij (fun z _ => (-z.1, -z.2)) (fun z hz => ?_)
      (fun z₁ _ z₂ _ h => by
        have h1 : -z₁.1 = -z₂.1 := congrArg Prod.fst h
        have h2 : -z₁.2 = -z₂.2 := congrArg Prod.snd h
        ext <;> omega)
      (fun w hw => ?_)
    · have hw1 := Finset.mem_filter.mp hz
      have hw2 := Finset.mem_filter.mp hw1.1
      have hb := hw2.1; have hp := hw2.2.1; have hc := hw2.2.2; have hlt := hw1.2
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, by dsimp; omega⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; dsimp; omega
      · unfold IsPrim2 at hp ⊢; simpa using hp
      · dsimp
        have : -z.1 - t * (-z.2) = -(z.1 - t * z.2) := by ring
        rw [this]; exact dvd_neg.mpr hc
    · have hw1 := Finset.mem_filter.mp hw
      have hw2 := Finset.mem_filter.mp hw1.1
      have hb := hw2.1; have hp := hw2.2.1; have hc := hw2.2.2; have hgt := hw1.2
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
      refine ⟨(-w.1, -w.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
        by dsimp; omega⟩, by ext <;> simp⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; dsimp; omega
      · unfold IsPrim2 at hp ⊢; simpa using hp
      · dsimp
        have : -w.1 - t * (-w.2) = -(w.1 - t * w.2) := by ring
        rw [this]; exact dvd_neg.mpr hc
  set J : ℕ := Nat.log 2 Z
  let slab : ℕ → Finset (ℤ × ℤ) := fun j =>
    S_pos.filter (fun z => ((2 ^ j : ℕ) : ℤ) ≤ z.2 ∧ z.2 < ((2 ^ (j + 1) : ℕ) : ℤ))
  have hslab_cov : S_pos ⊆ (Finset.range (J + 1)).biUnion slab := by
    intro z hz
    have hw1 := Finset.mem_filter.mp hz
    have hw2 := Finset.mem_filter.mp hw1.1
    have hb := hw2.1; have hy_pos := hw1.2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
    set y : ℕ := z.2.toNat
    have hy_eq : (y : ℤ) = z.2 := Int.toNat_of_nonneg hy_pos.le
    have hy_ge1 : 1 ≤ y := by omega
    have hy_leZ : y ≤ Z := by omega
    set j : ℕ := Nat.log 2 y
    have hj_le : j ≤ J := Nat.log_mono_right hy_leZ
    have hlo : 2 ^ j ≤ y := Nat.pow_log_le_self 2 (by omega)
    have hhi : y < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_filter.mpr ⟨hz, ?_, ?_⟩
    · have : ((2 ^ j : ℕ) : ℤ) ≤ (y : ℤ) := by exact_mod_cast hlo
      omega
    · have : (y : ℤ) < ((2 ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast hhi
      omega
  have hslab_bd : ∀ j ∈ Finset.range (J + 1),
      ((#(slab j) : ℕ) : ℝ) ≤ 1 + 8 * (Z : ℝ) * ((2 ^ j : ℕ) : ℝ) / (m : ℝ) := by
    intro j _
    set Y₂ : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ)
    have hY₂_pos : 0 < Y₂ := by dsimp [Y₂]; positivity
    set Y₁ : ℝ := ((2 ^ j : ℕ) : ℝ)
    have hY₁_pos : 0 < Y₁ := by dsimp [Y₁]; positivity
    have hab_le : -(Z : ℝ) / Y₁ ≤ (Z : ℝ) / Y₁ := by
      have hnn : 0 ≤ (Z : ℝ) / Y₁ := div_nonneg hZ_pos.le hY₁_pos.le
      rw [neg_div]; linarith
    have hbd := card_prim_slope_congruence_le (F := slab j) hm (t := t) hY₂_pos hab_le
      (fun z hz => by
        have h1 := Finset.mem_filter.mp hz
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        exact h3.2.1)
      (fun z hz => by
        have h1 := Finset.mem_filter.mp hz
        have h2 := Finset.mem_filter.mp h1.1
        exact ⟨Int.cast_pos.mpr h2.2, Int.cast_le.mpr h1.2.2.le⟩)
      (fun z hz => by
        have h1 := Finset.mem_filter.mp hz
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        have hb := h3.1
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
        have hx_lo : -(Z : ℝ) ≤ (z.1 : ℝ) := by
          have h := Int.cast_le (R := ℝ).mpr hb.1.1
          simpa only [Int.cast_neg, Int.cast_natCast] using h
        have hx_hi : (z.1 : ℝ) ≤ (Z : ℝ) := by
          have h := Int.cast_le (R := ℝ).mpr hb.1.2
          simpa only [Int.cast_natCast] using h
        have hy_ge : Y₁ ≤ (z.2 : ℝ) := Int.cast_le.mpr h1.2.1
        have hy_pos : 0 < (z.2 : ℝ) := hY₁_pos.trans_le hy_ge
        refine ⟨?_, ?_⟩
        · rw [div_le_div_iff₀ hY₁_pos hy_pos]; nlinarith
        · rw [div_le_div_iff₀ hy_pos hY₁_pos]; nlinarith)
      (fun z hz => by
        have h1 := Finset.mem_filter.mp hz
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        exact h3.2.2)
    refine hbd.trans (le_of_eq ?_)
    have hY2_eq : Y₂ = 2 * Y₁ := by dsimp [Y₁, Y₂]; push_cast; ring
    rw [hY2_eq]; field_simp [hY₁_pos.ne', hm_pos.ne']; ring
  have hsum_pow : (∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ)) ≤ 2 * (Z : ℝ) := by
    have hnat : ∑ j ∈ Finset.range (J + 1), (2 ^ j : ℕ) ≤ 2 * Z := by
      have hg : ∀ k : ℕ, ∑ j ∈ Finset.range k, (2 ^ j : ℕ) + 1 = 2 ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ]; omega
      have h2J : 2 ^ J ≤ Z := Nat.pow_log_le_self 2 (by omega)
      have := hg (J + 1)
      rw [pow_succ] at this; omega
    exact_mod_cast hnat
  have hS_pos_bd : ((#S_pos : ℕ) : ℝ) ≤ ((J : ℝ) + 1) + 16 * (Z : ℝ) ^ 2 / (m : ℝ) := by
    have hc1 : #S_pos ≤ ∑ j ∈ Finset.range (J + 1), #(slab j) :=
      (Finset.card_le_card hslab_cov).trans Finset.card_biUnion_le
    calc ((#S_pos : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (J + 1), ((#(slab j) : ℕ) : ℝ) := by
          exact_mod_cast hc1
      _ ≤ ∑ j ∈ Finset.range (J + 1), (1 + 8 * (Z : ℝ) * ((2 ^ j : ℕ) : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum hslab_bd
      _ = ((J : ℝ) + 1) + (8 * (Z : ℝ) / (m : ℝ)) *
            ∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          congr 1
          · push_cast; ring
          · simp_rw [show ∀ j : ℕ, 8 * (Z : ℝ) * ((2 ^ j : ℕ) : ℝ) / (m : ℝ) =
              (8 * (Z : ℝ) / (m : ℝ)) * ((2 ^ j : ℕ) : ℝ) from fun _ => by ring]
            rw [← Finset.mul_sum]
      _ ≤ ((J : ℝ) + 1) + (8 * (Z : ℝ) / (m : ℝ)) * (2 * (Z : ℝ)) := by
          gcongr
      _ = ((J : ℝ) + 1) + 16 * (Z : ℝ) ^ 2 / (m : ℝ) := by ring
  have hJ_log : (J : ℝ) ≤ 2 * Real.log (Z : ℝ) := by
    have h2J : ((2 : ℝ) ^ J) ≤ (Z : ℝ) := by
      have : 2 ^ J ≤ Z := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast this
    have hlog_le : Real.log ((2 : ℝ) ^ J) ≤ Real.log (Z : ℝ) :=
      Real.log_le_log (by positivity) h2J
    rw [Real.log_pow] at hlog_le
    nlinarith [half_le_log_two, Real.log_nonneg (Nat.one_le_cast.mpr hZ : (1 : ℝ) ≤ (Z : ℝ))]
  have hall_le : #S_all ≤ #S_zero + #S_pos + #S_neg := by
    calc #S_all ≤ #((S_zero ∪ S_pos) ∪ S_neg) := Finset.card_le_card hcov
      _ ≤ #(S_zero ∪ S_pos) + #S_neg := Finset.card_union_le _ _
      _ ≤ (#S_zero + #S_pos) + #S_neg := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hall_r : ((#S_all : ℕ) : ℝ) ≤ ((#S_zero : ℕ) : ℝ) + 2 * ((#S_pos : ℕ) : ℝ) := by
    rw [hcard_neg_eq] at hall_le
    have hr : ((#S_all : ℕ) : ℝ) ≤ ((#S_zero + #S_pos + #S_pos : ℕ) : ℝ) :=
      Nat.cast_le.mpr hall_le
    push_cast at hr; linarith
  have hz0_r : ((#S_zero : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hcard_zero
  have hlog_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hZ)
  have hpos2 : 2 * ((#S_pos : ℕ) : ℝ) ≤
      2 * (((J : ℝ) + 1) + 16 * (Z : ℝ) ^ 2 / (m : ℝ)) :=
    mul_le_mul_of_nonneg_left hS_pos_bd (by norm_num)
  calc ((#S_all : ℕ) : ℝ) ≤ ((#S_zero : ℕ) : ℝ) + 2 * ((#S_pos : ℕ) : ℝ) := hall_r
    _ ≤ 2 + 2 * (((J : ℝ) + 1) + 16 * (Z : ℝ) ^ 2 / (m : ℝ)) := add_le_add hz0_r hpos2
    _ = (4 + 2 * (J : ℝ)) + 32 * (Z : ℝ) ^ 2 / (m : ℝ) := by ring
    _ ≤ 6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / (m : ℝ) := by
        linarith [hJ_log, hlog_nn]

/-- Three-fold divisor function `τ₃(n) = ∑_{d ∣ n} #d.divisors`. -/
def tau3Nat (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, #d.divisors

private lemma sum_nuCubic_rpow_neg_third_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_13 : ℝ, 0 < C_13 ∧ ∀ D : ℕ, 1 ≤ D →
      (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤
        C_13 * (D : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  set r : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  let C_13 : ℝ := 2 * C_ν1 * (r / (r - 1))
  have hC13_pos : 0 < C_13 :=
    mul_pos (mul_pos (by norm_num) hCν1_pos) (div_pos (by linarith) (by linarith))
  refine ⟨C_13, hC13_pos, fun D hD => ?_⟩
  set J : ℕ := Nat.log 2 D
  let blk : ℕ → Finset ℕ := fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hcov : Finset.Icc 1 D ⊆ (Finset.range (J + 1)).biUnion blk := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    set j : ℕ := Nat.log 2 d
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hdD)),
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩⟩
  have hblk_bd : ∀ j : ℕ,
      (∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤ 2 * C_ν1 * r ^ j := by
    intro j
    have hterm : ∀ d ∈ blk j,
        (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) ≤
          (nuCubic c d : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      intro d hd
      have hlo : ((2 ^ j : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hd).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hlo (by norm_num))
    calc (∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))
        ≤ ∑ d ∈ blk j, (nuCubic c d : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ blk j, (nuCubic c d : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (∑ d ∈ Finset.Icc 1 (2 ^ (j + 1)), (nuCubic c d : ℝ)) /
            ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ (C_ν1 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_right (hsum_ν1 (2 ^ (j + 1)) Nat.one_le_two_pow)
            (Real.rpow_nonneg (by positivity) _)
      _ = 2 * C_ν1 * r ^ j := by
          push_cast
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hrj : r ^ j = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
            dsimp [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm (2 / 3 : ℝ) (j : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_natCast]
          have hsplit : (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add h2j_pos]; norm_num
          rw [pow_succ, hrj]
          conv_lhs => rw [show C_ν1 * ((2 : ℝ) ^ j * 2) =
            2 * C_ν1 * (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) by
              rw [← hsplit]; ring]
          have h13_ne : ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2j_pos _).ne'
          field_simp [h13_ne]
  have hgeom : (∑ j ∈ Finset.range (J + 1), r ^ j) ≤ (r / (r - 1)) * (D : ℝ) ^ (2 / 3 : ℝ) := by
    rw [geom_sum_eq hr_gt1.ne']
    have hrJ1 : r ^ (J + 1) - 1 ≤ r * r ^ J := by rw [pow_succ']; linarith
    have hrJ_le : r ^ J ≤ (D : ℝ) ^ (2 / 3 : ℝ) := by
      have hrJ_eq : r ^ J = (((2 ^ J : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
        dsimp [r]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (2 / 3 : ℝ) (J : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hrJ_eq]
      exact Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega)))
        (by norm_num)
    calc (r ^ (J + 1) - 1) / (r - 1) ≤ (r * r ^ J) / (r - 1) :=
          div_le_div_of_nonneg_right hrJ1 (by linarith)
      _ = (r / (r - 1)) * r ^ J := by ring
      _ ≤ (r / (r - 1)) * (D : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hrJ_le (div_nonneg (by linarith) (by linarith))
  calc (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))
      ≤ ∑ d ∈ (Finset.range (J + 1)).biUnion blk, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) :=
        finset_sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * C_ν1 * r ^ j := Finset.sum_le_sum fun j _ => hblk_bd j
    _ = 2 * C_ν1 * ∑ j ∈ Finset.range (J + 1), r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C_ν1 * ((r / (r - 1)) * (D : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_13 * (D : ℝ) ^ (2 / 3 : ℝ) := by dsimp [C_13]; ring

private lemma isPrim2_ne_zero {z : ℤ × ℤ} (hz : IsPrim2 z) : z ≠ (0, 0) := by
  intro h0; subst h0; have := height2_pos_of_isPrim2 hz; simp [height2] at this

/-- **Sharp Two-Fold Divisor Summatory Bound (`sum_tau2_cubic_le`)**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), there exists `C_τ2 > 0` such that for all
`Z ≥ 1`,
`∑_{z ∈ [-Z, Z]², IsPrim2 z} #(|f_c(z)|.divisors) ≤ C_τ2 * Z² * (1 + log Z)`. -/
theorem sum_tau2_cubic_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_τ2 : ℝ, 0 < C_τ2 ∧ ∀ Z : ℕ, 1 ≤ Z →
      (∑ z ∈ ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)) ×ˢ (Finset.Icc (-(Z : ℤ)) (Z : ℤ))).filter
          (fun z => IsPrim2 z),
        ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ)) ≤
        C_τ2 * (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) := by
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  obtain ⟨C_νi, hCνi_pos, hsum_νi⟩ := sum_nuCubic_div_interval_le hc
  obtain ⟨C_13, hC13_pos, hsum_13⟩ := sum_nuCubic_rpow_neg_third_le hc
  set K_nat : ℕ := Nat.ceil (coeffSum c)
  have hcs_pos : 0 < coeffSum c := coeffSum_pos c
  have hK_ge1 : 1 ≤ K_nat := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hcs_pos).ne'
  have hKr_pos : (0 : ℝ) < (K_nat : ℝ) := Nat.cast_pos.mpr hK_ge1
  have hKr_ge : coeffSum c ≤ (K_nat : ℝ) := Nat.le_ceil _
  let C_τ2 : ℝ := 8 * C_νi * (2 + Real.log (K_nat : ℝ)) +
    2 * C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) +
    28 * ((coeffSum c) ^ (1 / 3 : ℝ)) * C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ))
  have hCτ2_pos : 0 < C_τ2 := by
    dsimp [C_τ2]
    have hlogK : 0 ≤ Real.log (K_nat : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hK_ge1)
    have h1 : 0 < 8 * C_νi * (2 + Real.log (K_nat : ℝ)) := by positivity
    have h2 : 0 ≤ 2 * C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hCν1_pos.le) (Real.rpow_nonneg hKr_pos.le _)
    have h3 : 0 ≤ 28 * ((coeffSum c) ^ (1 / 3 : ℝ)) * C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hcs_pos.le _)) hC13_pos.le)
        (Real.rpow_nonneg hKr_pos.le _)
    linarith
  refine ⟨C_τ2, hCτ2_pos, fun Z hZ => ?_⟩
  let B_Z : Finset (ℤ × ℤ) := (Finset.Icc (-(Z : ℤ)) (Z : ℤ)) ×ˢ (Finset.Icc (-(Z : ℤ)) (Z : ℤ))
  have hBZ_sub_sq : B_Z ⊆ sqBoxFinset (-(Z : ℝ)) (-(Z : ℝ)) (2 * (Z : ℝ)) := by
    intro z hz; rw [mem_sqBoxFinset]; dsimp [B_Z] at hz
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
    have hring : -(Z : ℝ) + 2 * (Z : ℝ) = (Z : ℝ) := by ring
    rw [hring]
    have h1 : -(Z : ℝ) ≤ (z.1 : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hz.1.1
      simpa only [Int.cast_neg, Int.cast_natCast] using h
    have h2 : (z.1 : ℝ) ≤ (Z : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hz.1.2
      simpa only [Int.cast_natCast] using h
    have h3 : -(Z : ℝ) ≤ (z.2 : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hz.2.1
      simpa only [Int.cast_neg, Int.cast_natCast] using h
    have h4 : (z.2 : ℝ) ≤ (Z : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hz.2.2
      simpa only [Int.cast_natCast] using h
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  set M_max : ℕ := K_nat * Z ^ 3
  set D : ℕ := Nat.sqrt M_max
  have hD_ge1 : 1 ≤ D := Nat.le_sqrt.mpr (by dsimp [M_max]; nlinarith [Nat.one_le_pow 3 Z hZ])
  have hD_sq : (D : ℝ) ^ 2 ≤ (K_nat : ℝ) * (Z : ℝ) ^ 3 := by
    have : D * D ≤ M_max := Nat.sqrt_le M_max
    have hr : ((D * D : ℕ) : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr this
    dsimp [M_max] at hr; push_cast at hr; nlinarith
  let P_Z : Finset (ℤ × ℤ) := B_Z.filter (fun z => IsPrim2 z)
  have htau_pt : ∀ z ∈ P_Z,
      ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ) ≤
        2 * ∑ d ∈ Finset.Icc 1 D,
          if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0 := by
    intro z hz
    obtain ⟨hz_box, hz_prim⟩ := Finset.mem_filter.mp hz
    set n : ℕ := (evalCubic c z.1 z.2).natAbs
    have hn_ne : n ≠ 0 := Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc (isPrim2_ne_zero hz_prim))
    have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
    have hn_le : n ≤ M_max := by
      have hreal := abs_realCubic_le c (z.1, z.2)
      obtain ⟨hx_b, hy_b⟩ := mem_sqBoxFinset.mp (hBZ_sub_sq hz_box)
      have hring : -(Z : ℝ) + 2 * (Z : ℝ) = (Z : ℝ) := by ring
      rw [hring] at hx_b hy_b
      have hz1 : |(z.1 : ℝ)| ≤ (Z : ℝ) := abs_le.mpr hx_b
      have hz2 : |(z.2 : ℝ)| ≤ (Z : ℝ) := abs_le.mpr hy_b
      have hnr : (n : ℝ) = |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by
        have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
          unfold evalCubic realCubic; push_cast; ring
        rw [← h1]
        have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
        simp only [Int.cast_abs, Int.cast_natCast] at h2; exact h2.symm
      have hle_r : (n : ℝ) ≤ (M_max : ℝ) := by
        rw [hnr]
        calc |realCubic c (z.1 : ℝ) (z.2 : ℝ)|
            ≤ coeffSum c * (max |(z.1 : ℝ)| |(z.2 : ℝ)|) ^ 3 := hreal
          _ ≤ (K_nat : ℝ) * (Z : ℝ) ^ 3 :=
              mul_le_mul hKr_ge (pow_le_pow_left₀ (by positivity) (max_le hz1 hz2) 3)
                (by positivity) hKr_pos.le
          _ = (M_max : ℝ) := by dsimp [M_max]; push_cast; ring
      exact Nat.cast_le.mp hle_r
    let S_lo : Finset ℕ := n.divisors.filter (fun d => d ≤ D)
    let S_hi : Finset ℕ := n.divisors.filter (fun d => D < d)
    have hunion : n.divisors = S_lo ∪ S_hi := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_hi]
      by_cases h : d ≤ D
      · exact ⟨fun hd => Or.inl ⟨hd, h⟩, fun hr => hr.elim And.left And.left⟩
      · push Not at h
        exact ⟨fun hd => Or.inr ⟨hd, h⟩, fun hr => hr.elim And.left And.left⟩
    have hhi_le_lo : #S_hi ≤ #S_lo := by
      refine Finset.card_le_card_of_injOn (fun d => n / d) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ heq => ?_)
      · obtain ⟨hd_div, hd_gt⟩ := Finset.mem_filter.mp hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hn_ne⟩, ?_⟩
        by_contra hgt; push Not at hgt
        have hmul : (D + 1) * (D + 1) ≤ d * (n / d) := Nat.mul_le_mul hd_gt hgt
        rw [Nat.mul_div_cancel' hd_dvd] at hmul
        have hlt_sq : M_max < (D + 1) * (D + 1) := Nat.lt_succ_sqrt M_max
        omega
      · dsimp only at heq
        have hd₁_dvd : d₁ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have hd₂_dvd : d₂ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have hq_pos : 0 < n / d₁ :=
          Nat.div_pos (Nat.le_of_dvd hn_pos hd₁_dvd) (Nat.pos_of_dvd_of_pos hd₁_dvd hn_pos)
        have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁_dvd
        have h2 : d₂ * (n / d₁) = n := by rw [heq]; exact Nat.mul_div_cancel' hd₂_dvd
        exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    have hcard_le : #n.divisors ≤ 2 * #S_lo := by
      rw [hunion]; have := Finset.card_union_le S_lo S_hi; omega
    let F_dvd : Finset ℕ := (Finset.Icc 1 D).filter (fun d : ℕ => (d : ℤ) ∣ evalCubic c z.1 z.2)
    have hlo_sub : S_lo ⊆ F_dvd := by
      intro d hd
      obtain ⟨hd_div, hd_le⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Int.natCast_dvd.mpr hd_dvd⟩
    have hnat : #n.divisors ≤ 2 * #F_dvd :=
      hcard_le.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hlo_sub))
    have hr : ((#n.divisors : ℕ) : ℝ) ≤ 2 * ((#F_dvd : ℕ) : ℝ) := by exact_mod_cast hnat
    have hf_sum : ((#F_dvd : ℕ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 D, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0 := by
      dsimp [F_dvd]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rwa [← hf_sum]
  have hswap :
      (∑ z ∈ P_Z, ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ)) ≤
      2 * ∑ d ∈ Finset.Icc 1 D,
        ((#(P_Z.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) := by
    calc (∑ z ∈ P_Z, ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ))
        ≤ ∑ z ∈ P_Z, (2 * ∑ d ∈ Finset.Icc 1 D,
            if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum htau_pt
      _ = 2 * ∑ d ∈ Finset.Icc 1 D, ∑ z ∈ P_Z,
            (if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 2 * ∑ d ∈ Finset.Icc 1 D,
            ((#(P_Z.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hd_bd : ∀ d ∈ Finset.Icc 1 D,
      ((#(P_Z.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) ≤
        (nuCubic c d : ℝ) *
          (4 * (Z : ℝ) ^ 2 / (d : ℝ) + 1 +
            14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hpart := card_filter_dvd_evalCubic_eq_sum c hd1 (S := P_Z)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
    rw [hpart, Nat.cast_sum]
    have ht_bd : ∀ t ∈ cubicRootsModFinset c d,
        ((#(P_Z.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) ≤
          4 * (Z : ℝ) ^ 2 / (d : ℝ) + 1 +
            14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) := by
      intro t ht
      have ht_dvd : (d : ℤ) ∣ evalCubic c (t : ℤ) 1 := (Finset.mem_filter.mp ht).2
      have hsub : P_Z.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) ⊆
          (sqBoxFinset (-(Z : ℝ)) (-(Z : ℝ)) (2 * (Z : ℝ))).filter
            (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) := by
        intro z hz
        obtain ⟨hzP, hc⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hBZ_sub_sq (Finset.mem_filter.mp hzP).1, hc⟩
      have hle_c : ((#(P_Z.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) ≤
          ((#((sqBoxFinset (-(Z : ℝ)) (-(Z : ℝ)) (2 * (Z : ℝ))).filter
            (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have habs := abs_card_shifted_square_congruence_sub_le hc
        (a := -(Z : ℝ)) (b := -(Z : ℝ)) (s := 2 * (Z : ℝ))
        (by positivity) hd1 ht_dvd
      have hhi := (abs_le.mp habs).2
      have hring1 : (2 * (Z : ℝ)) ^ 2 / (d : ℝ) = 4 * (Z : ℝ) ^ 2 / (d : ℝ) := by ring
      have hring2 : 7 * ((coeffSum c) ^ (1 / 3 : ℝ)) * ((2 * (Z : ℝ)) / (d : ℝ) ^ (1 / 3 : ℝ)) =
          14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) := by ring
      linarith
    calc ∑ t ∈ cubicRootsModFinset c d,
          ((#(P_Z.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
        ≤ ∑ _t ∈ cubicRootsModFinset c d,
            (4 * (Z : ℝ) ^ 2 / (d : ℝ) + 1 +
              14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) :=
          Finset.sum_le_sum ht_bd
      _ = (nuCubic c d : ℝ) *
            (4 * (Z : ℝ) ^ 2 / (d : ℝ) + 1 +
              14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_cubicRootsModFinset c hd1]
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ
  have hK1 : (1 : ℝ) ≤ (K_nat : ℝ) := Nat.one_le_cast.mpr hK_ge1
  have hD_le1 : (D : ℝ) ≤ ((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2 := by
    have hpow2 : (D : ℝ) ^ 2 ≤ (((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((K_nat : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hKr_pos.le]
      norm_num
      have hZ34 : (Z : ℝ) ^ 3 ≤ (Z : ℝ) ^ 4 := by
        calc (Z : ℝ) ^ 3 = (Z : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (Z : ℝ) ^ 3 * (Z : ℝ) := mul_le_mul_of_nonneg_left hZ1 (by positivity)
          _ = (Z : ℝ) ^ 4 := by ring
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
      (mul_nonneg (Real.rpow_nonneg hKr_pos.le _) (sq_nonneg _)) hpow2
  have hD_23 : (D : ℝ) ^ (2 / 3 : ℝ) ≤ ((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ) := by
    have hpow3 : ((D : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (Nat.cast_nonneg D),
        ← Real.rpow_natCast ((K_nat : ℝ) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hKr_pos.le]
      norm_num
      simpa [Real.rpow_two] using hD_sq
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
      (mul_nonneg (Real.rpow_nonneg hKr_pos.le _) (by positivity)) hpow3
  have hlogD : 1 + Real.log (D : ℝ) ≤ (2 + Real.log (K_nat : ℝ)) * (1 + Real.log (Z : ℝ)) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_ge1
    have h2 : 2 * Real.log (D : ℝ) ≤ Real.log (K_nat : ℝ) + 3 * Real.log (Z : ℝ) := by
      have hl := Real.log_le_log (sq_pos_of_pos hD_pos) hD_sq
      rw [Real.log_pow, Real.log_mul hKr_pos.ne' (by positivity), Real.log_pow] at hl
      push_cast at hl; linarith
    have hlogK_nn : 0 ≤ Real.log (K_nat : ℝ) := Real.log_nonneg hK1
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg hZ1
    nlinarith
  have hS1 : (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ)) ≤
      C_νi * (2 + Real.log (K_nat : ℝ)) * (1 + Real.log (Z : ℝ)) := by
    have hi := hsum_νi (R_lo := 1) (R_hi := (D : ℝ)) le_rfl (Nat.one_le_cast.mpr hD_ge1)
    rw [Nat.ceil_one, Nat.floor_natCast, Real.log_one, sub_zero] at hi
    exact hi.trans (by nlinarith [hCνi_pos])
  have hS2 : (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ)) ≤
      C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2 := by
    calc (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ))
        ≤ C_ν1 * (D : ℝ) := hsum_ν1 D hD_ge1
      _ ≤ C_ν1 * (((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hD_le1 hCν1_pos.le
      _ = C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2 := by ring
  have hS3 : (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤
      C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ) := by
    calc (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))
        ≤ C_13 * (D : ℝ) ^ (2 / 3 : ℝ) := hsum_13 D hD_ge1
      _ ≤ C_13 * (((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_23 hC13_pos.le
      _ = C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ) := by ring
  have hlogZ_ge1 : (1 : ℝ) ≤ 1 + Real.log (Z : ℝ) := by linarith [Real.log_nonneg hZ1]
  have hcs13_nn : 0 ≤ (coeffSum c) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hcs_pos.le _
  have hK12_nn : 0 ≤ (K_nat : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hKr_pos.le _
  have hK13_nn : 0 ≤ (K_nat : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hKr_pos.le _
  have hsum_d :
      (∑ d ∈ Finset.Icc 1 D,
        ((#(P_Z.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ)) ≤
      (4 * C_νi * (2 + Real.log (K_nat : ℝ)) +
        C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) +
        14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ))) *
        (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) := by
    calc (∑ d ∈ Finset.Icc 1 D,
            ((#(P_Z.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) *
            (4 * (Z : ℝ) ^ 2 / (d : ℝ) + 1 +
              14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) :=
          Finset.sum_le_sum hd_bd
      _ = 4 * (Z : ℝ) ^ 2 * (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ)) +
            14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) *
              (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) := by
          simp_rw [show ∀ d : ℕ, (nuCubic c d : ℝ) *
              (4 * (Z : ℝ) ^ 2 / (d : ℝ) + 1 +
                14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) =
            4 * (Z : ℝ) ^ 2 * ((nuCubic c d : ℝ) / (d : ℝ)) + (nuCubic c d : ℝ) +
              14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) *
                ((nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) from fun _ => by ring]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * (Z : ℝ) ^ 2 * (C_νi * (2 + Real.log (K_nat : ℝ)) * (1 + Real.log (Z : ℝ))) +
            C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2 +
            14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * (Z : ℝ) *
              (C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ)) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity)) hS2)
            (mul_le_mul_of_nonneg_left hS3 (by positivity))
      _ ≤ (4 * C_νi * (2 + Real.log (K_nat : ℝ)) +
            C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) +
            14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ))) *
            (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) := by
          have hc2_nn : 0 ≤ C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ 2 := by positivity
          have hc3_nn : 0 ≤ 14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * C_13 *
              ((K_nat : ℝ) ^ (1 / 3 : ℝ)) * (Z : ℝ) ^ 2 := by positivity
          nlinarith
  calc (∑ z ∈ P_Z, ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ))
      ≤ 2 * ((4 * C_νi * (2 + Real.log (K_nat : ℝ)) +
          C_ν1 * ((K_nat : ℝ) ^ (1 / 2 : ℝ)) +
          14 * ((coeffSum c) ^ (1 / 3 : ℝ)) * C_13 * ((K_nat : ℝ) ^ (1 / 3 : ℝ))) *
          (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ))) :=
        hswap.trans (mul_le_mul_of_nonneg_left hsum_d (by norm_num))
    _ = C_τ2 * (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) := by dsimp [C_τ2]; ring

/-- **Three-Fold Divisor Summatory Bound (`sum_tau3_cubic_le`)**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), there exists `C_τ3 > 0` such that for all
`Z ≥ 1`,
`∑_{z ∈ [-Z, Z]², IsPrim2 z} τ₃(|f_c(z)|) ≤ C_τ3 * Z² * (1 + log Z)²`. -/
theorem sum_tau3_cubic_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_τ3 : ℝ, 0 < C_τ3 ∧ ∀ Z : ℕ, 1 ≤ Z →
      (∑ z ∈ ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)) ×ˢ (Finset.Icc (-(Z : ℤ)) (Z : ℤ))).filter
          (fun z => IsPrim2 z),
        (tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ)) ≤
        C_τ3 * (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) ^ 2 := by
  obtain ⟨C_sub, hCsub_ge1, hsub_mul⟩ := exists_nuCubic_mul_le hc
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  obtain ⟨C_νi, hCνi_pos, hsum_νi⟩ := sum_nuCubic_div_interval_le hc
  set K_nat : ℕ := Nat.ceil (coeffSum c)
  have hK_ge1 : 1 ≤ K_nat := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (coeffSum_pos c)).ne'
  have hKr_ge : coeffSum c ≤ (K_nat : ℝ) := Nat.le_ceil _
  set L_K : ℝ := 2 + Real.log (K_nat : ℝ)
  have hLK_pos : 0 < L_K := by
    dsimp [L_K]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hK_ge1 : (1 : ℝ) ≤ (K_nat : ℝ))]
  let C_τ3 : ℝ := 3 * (C_sub : ℝ) *
    (6 * C_ν1 * (K_nat : ℝ) * C_νi * L_K + 32 * (C_νi * L_K) ^ 2)
  have hCτ3_pos : 0 < C_τ3 := by
    dsimp [C_τ3]
    have : (0 : ℝ) < (C_sub : ℝ) := Nat.cast_pos.mpr hCsub_ge1
    positivity
  refine ⟨C_τ3, hCτ3_pos, fun Z hZ => ?_⟩
  let B_Z : Finset (ℤ × ℤ) := (Finset.Icc (-(Z : ℤ)) (Z : ℤ)) ×ˢ (Finset.Icc (-(Z : ℤ)) (Z : ℤ))
  let P_Z : Finset (ℤ × ℤ) := B_Z.filter (fun z => IsPrim2 z)
  set N₂ : ℕ := K_nat * Z ^ 2
  have hN₂_ge1 : 1 ≤ N₂ := by dsimp [N₂]; nlinarith [Nat.one_le_pow 2 Z hZ]
  have htau3_pt : ∀ z ∈ P_Z,
      tau3Nat (evalCubic c z.1 z.2).natAbs ≤
        3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
          if ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then 1 else 0 := by
    intro z hz
    obtain ⟨hz_box, hz_prim⟩ := Finset.mem_filter.mp hz
    set n : ℕ := (evalCubic c z.1 z.2).natAbs
    have hn_ne : n ≠ 0 :=
      Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc (isPrim2_ne_zero hz_prim))
    have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
    have hn_le : n ≤ K_nat * Z ^ 3 := by
      have hreal := abs_realCubic_le c (z.1, z.2)
      dsimp [B_Z] at hz_box
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz_box
      have hz1 : |(z.1 : ℝ)| ≤ (Z : ℝ) := abs_le.mpr
        ⟨by have h := Int.cast_le (R := ℝ).mpr hz_box.1.1; simpa only [Int.cast_neg, Int.cast_natCast] using h,
          by have h := Int.cast_le (R := ℝ).mpr hz_box.1.2; simpa only [Int.cast_natCast] using h⟩
      have hz2 : |(z.2 : ℝ)| ≤ (Z : ℝ) := abs_le.mpr
        ⟨by have h := Int.cast_le (R := ℝ).mpr hz_box.2.1; simpa only [Int.cast_neg, Int.cast_natCast] using h,
          by have h := Int.cast_le (R := ℝ).mpr hz_box.2.2; simpa only [Int.cast_natCast] using h⟩
      have hnr : (n : ℝ) = |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by
        have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
          unfold evalCubic realCubic; push_cast; ring
        rw [← h1]
        have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
        simp only [Int.cast_abs, Int.cast_natCast] at h2; exact h2.symm
      have hle_r : (n : ℝ) ≤ ((K_nat * Z ^ 3 : ℕ) : ℝ) := by
        rw [hnr]; push_cast
        exact hreal.trans (mul_le_mul hKr_ge
          (pow_le_pow_left₀ (by positivity) (max_le hz1 hz2) 3) (by positivity) (by positivity))
      exact Nat.cast_le.mp hle_r
    have hn_sq_le : n * n ≤ N₂ * N₂ * N₂ := by
      dsimp [N₂]
      have hK23 : K_nat ^ 2 ≤ K_nat ^ 3 := by
        calc K_nat ^ 2 = K_nat ^ 2 * 1 := (mul_one _).symm
          _ ≤ K_nat ^ 2 * K_nat := Nat.mul_le_mul_left _ hK_ge1
          _ = K_nat ^ 3 := by ring
      calc n * n ≤ (K_nat * Z ^ 3) * (K_nat * Z ^ 3) := Nat.mul_le_mul hn_le hn_le
        _ = K_nat ^ 2 * Z ^ 6 := by ring
        _ ≤ K_nat ^ 3 * Z ^ 6 := Nat.mul_le_mul_right _ hK23
        _ = (K_nat * Z ^ 2) * (K_nat * Z ^ 2) * (K_nat * Z ^ 2) := by ring
    let T : Finset (ℕ × ℕ) := (n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n)
    have htau_eq_T : tau3Nat n = #T := by
      unfold tau3Nat
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun da _ => (da.2, da.1 / da.2)) (fun da hda => ?_)
        (fun da₁ hda₁ da₂ hda₂ heq => ?_) (fun ab hab => ?_)
      · obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hda
        have hd_dvd : da.1 ∣ n := (Nat.mem_divisors.mp hd).1
        have ha_dvd : da.2 ∣ da.1 := (Nat.mem_divisors.mp ha).1
        have hprod : da.2 * (da.1 / da.2) = da.1 := Nat.mul_div_cancel' ha_dvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨ha_dvd.trans hd_dvd, hn_ne⟩,
            Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd ha_dvd).trans hd_dvd, hn_ne⟩⟩,
          by dsimp; rw [hprod]; exact hd_dvd⟩
      · obtain ⟨_, ha₁⟩ := Finset.mem_sigma.mp hda₁
        obtain ⟨_, ha₂⟩ := Finset.mem_sigma.mp hda₂
        have h1 : da₁.2 = da₂.2 := (Prod.mk.inj heq).1
        have h2 : da₁.1 / da₁.2 = da₂.1 / da₂.2 := (Prod.mk.inj heq).2
        have hd12 : da₁.1 = da₂.1 := by
          calc da₁.1 = da₁.2 * (da₁.1 / da₁.2) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₁).1).symm
            _ = da₂.2 * (da₂.1 / da₂.2) := by rw [h2, h1]
            _ = da₂.1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha₂).1
        cases da₁; cases da₂; simp only [Sigma.mk.inj_iff] at *; exact ⟨hd12, heq_of_eq h1⟩
      · obtain ⟨hab_prod, hab_dvd⟩ := Finset.mem_filter.mp hab
        obtain ⟨ha_div, _⟩ := Finset.mem_product.mp hab_prod
        have ha_pos : 0 < ab.1 := Nat.pos_of_mem_divisors ha_div
        have hab_pos : 0 < ab.1 * ab.2 := Nat.pos_of_dvd_of_pos hab_dvd hn_pos
        refine ⟨⟨ab.1 * ab.2, ab.1⟩, Finset.mem_sigma.mpr
          ⟨Nat.mem_divisors.mpr ⟨hab_dvd, hn_ne⟩,
            Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hab_pos.ne'⟩⟩, ?_⟩
        dsimp; rw [Nat.mul_div_right _ ha_pos]
    let T_small : Finset (ℕ × ℕ) := T.filter (fun p => p.1 * p.2 ≤ N₂)
    let T_ac : Finset (ℕ × ℕ) := T.filter (fun p => p.1 * (n / (p.1 * p.2)) ≤ N₂)
    let T_bc : Finset (ℕ × ℕ) := T.filter (fun p => p.2 * (n / (p.1 * p.2)) ≤ N₂)
    have hT_cov : T ⊆ (T_small ∪ T_ac) ∪ T_bc := by
      intro p hp
      have hp_dvd : p.1 * p.2 ∣ n := (Finset.mem_filter.mp hp).2
      set q : ℕ := n / (p.1 * p.2)
      have hpq : p.1 * p.2 * q = n := Nat.mul_div_cancel' hp_dvd
      simp only [Finset.mem_union, Finset.mem_filter, T_small, T_ac, T_bc]
      by_contra hnone
      push Not at hnone
      have h1 : N₂ + 1 ≤ p.1 * p.2 := hnone.1.1 hp
      have h2 : N₂ + 1 ≤ p.1 * q := hnone.1.2 hp
      have h3 : N₂ + 1 ≤ p.2 * q := hnone.2 hp
      have hprod3 : (N₂ + 1) * (N₂ + 1) * (N₂ + 1) ≤ (p.1 * p.2) * (p.1 * q) * (p.2 * q) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hid3 : (p.1 * p.2) * (p.1 * q) * (p.2 * q) = n * n := by
        calc (p.1 * p.2) * (p.1 * q) * (p.2 * q) = (p.1 * p.2 * q) * (p.1 * p.2 * q) := by ring
          _ = n * n := by rw [hpq]
      rw [hid3] at hprod3
      nlinarith
    have hcard_ac : #T_ac ≤ #T_small := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, n / (p.1 * p.2)))
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · obtain ⟨hpT, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_div, hp_dvd⟩ := Finset.mem_filter.mp hpT
        have ha_div := (Finset.mem_product.mp hp_div).1
        set q : ℕ := n / (p.1 * p.2)
        have hpq : p.1 * p.2 * q = n := Nat.mul_div_cancel' hp_dvd
        have hq_dvd : q ∣ n := ⟨p.1 * p.2, by rw [mul_comm, hpq]⟩
        have haq_dvd : p.1 * q ∣ n := ⟨p.2, by linarith [show p.1 * q * p.2 = p.1 * p.2 * q by ring]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha_div, Nat.mem_divisors.mpr ⟨hq_dvd, hn_ne⟩⟩, haq_dvd⟩, hle⟩
      · dsimp only at heq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
        have h2 : n / (p₁.1 * p₁.2) = n / (p₂.1 * p₂.2) := (Prod.mk.inj heq).2
        have hd₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hd₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hmul₁ : p₁.1 * p₁.2 * (n / (p₁.1 * p₁.2)) = n := Nat.mul_div_cancel' hd₁
        have hmul₂ : p₂.1 * p₂.2 * (n / (p₂.1 * p₂.2)) = n := Nat.mul_div_cancel' hd₂
        have haq_pos : 0 < p₁.1 * (n / (p₁.1 * p₁.2)) := by
          by_contra h0; push Not at h0
          have : p₁.1 * (n / (p₁.1 * p₁.2)) = 0 := by omega
          have : n = 0 := by nlinarith
          exact hn_ne this
        have hb12 : p₁.2 * (p₁.1 * (n / (p₁.1 * p₁.2))) = p₂.2 * (p₁.1 * (n / (p₁.1 * p₁.2))) := by
          have hrhs : p₂.2 * (p₁.1 * (n / (p₁.1 * p₁.2))) = p₂.1 * p₂.2 * (n / (p₂.1 * p₂.2)) := by
            rw [h2, h1]; ring
          calc p₁.2 * (p₁.1 * (n / (p₁.1 * p₁.2))) = p₁.1 * p₁.2 * (n / (p₁.1 * p₁.2)) := by ring
            _ = n := hmul₁
            _ = p₂.1 * p₂.2 * (n / (p₂.1 * p₂.2)) := hmul₂.symm
            _ = p₂.2 * (p₁.1 * (n / (p₁.1 * p₁.2))) := hrhs.symm
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right haq_pos hb12)
    have hcard_bc : #T_bc ≤ #T_small := by
      refine Finset.card_le_card_of_injOn (fun p => (n / (p.1 * p.2), p.2))
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · obtain ⟨hpT, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_div, hp_dvd⟩ := Finset.mem_filter.mp hpT
        have hb_div := (Finset.mem_product.mp hp_div).2
        set q : ℕ := n / (p.1 * p.2)
        have hpq : p.1 * p.2 * q = n := Nat.mul_div_cancel' hp_dvd
        have hq_dvd : q ∣ n := ⟨p.1 * p.2, by rw [mul_comm, hpq]⟩
        have hqb_dvd : q * p.2 ∣ n := ⟨p.1, by linarith [show q * p.2 * p.1 = p.1 * p.2 * q by ring]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hq_dvd, hn_ne⟩, hb_div⟩, hqb_dvd⟩, by dsimp; rw [mul_comm]; exact hle⟩
      · dsimp only at heq
        have h1 : n / (p₁.1 * p₁.2) = n / (p₂.1 * p₂.2) := (Prod.mk.inj heq).1
        have h2 : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
        have hd₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hd₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hmul₁ : p₁.1 * p₁.2 * (n / (p₁.1 * p₁.2)) = n := Nat.mul_div_cancel' hd₁
        have hmul₂ : p₂.1 * p₂.2 * (n / (p₂.1 * p₂.2)) = n := Nat.mul_div_cancel' hd₂
        have hbq_pos : 0 < p₁.2 * (n / (p₁.1 * p₁.2)) := by
          by_contra h0; push Not at h0
          have : p₁.2 * (n / (p₁.1 * p₁.2)) = 0 := by omega
          have : n = 0 := by nlinarith
          exact hn_ne this
        have ha12 : p₁.1 * (p₁.2 * (n / (p₁.1 * p₁.2))) = p₂.1 * (p₁.2 * (n / (p₁.1 * p₁.2))) := by
          have hrhs : p₂.1 * (p₁.2 * (n / (p₁.1 * p₁.2))) = p₂.1 * p₂.2 * (n / (p₂.1 * p₂.2)) := by
            rw [h1, h2]; ring
          calc p₁.1 * (p₁.2 * (n / (p₁.1 * p₁.2))) = p₁.1 * p₁.2 * (n / (p₁.1 * p₁.2)) := by ring
            _ = n := hmul₁
            _ = p₂.1 * p₂.2 * (n / (p₂.1 * p₂.2)) := hmul₂.symm
            _ = p₂.1 * (p₁.2 * (n / (p₁.1 * p₁.2))) := hrhs.symm
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right hbq_pos ha12) h2
    have hT_le_3 : #T ≤ 3 * #T_small := by
      have hc1 : #T ≤ #((T_small ∪ T_ac) ∪ T_bc) := Finset.card_le_card hT_cov
      have hc2 : #((T_small ∪ T_ac) ∪ T_bc) ≤ #T_small + #T_ac + #T_bc :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      omega
    have hsmall_le : #T_small ≤ ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
        if ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then 1 else 0 := by
      let U : Finset (Σ a : ℕ, ℕ) :=
        ((Finset.Icc 1 N₂).sigma (fun a => Finset.Icc 1 (N₂ / a))).filter
          (fun ab => ((ab.1 * ab.2 : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)
      have hU_eq : #U = ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
          if ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then 1 else 0 := by
        dsimp [U]; rw [Finset.card_filter, Finset.sum_sigma]
      rw [← hU_eq]
      refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) (fun p hp => ?_)
        (fun p₁ _ p₂ _ h => by
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
          exact Prod.ext h.1 (eq_of_heq h.2))
      obtain ⟨hpT, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_div, hp_dvd⟩ := Finset.mem_filter.mp hpT
      obtain ⟨ha_div, hb_div⟩ := Finset.mem_product.mp hp_div
      have ha_pos : 1 ≤ p.1 := Nat.pos_of_mem_divisors ha_div
      have hb_pos : 1 ≤ p.2 := Nat.pos_of_mem_divisors hb_div
      have ha_le : p.1 ≤ N₂ := (Nat.le_mul_of_pos_right p.1 hb_pos).trans hle
      have hb_le : p.2 ≤ N₂ / p.1 := (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hle)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, Int.natCast_dvd.mpr hp_dvd⟩
    rw [htau_eq_T]
    exact hT_le_3.trans (Nat.mul_le_mul_left 3 hsmall_le)
  have hswap :
      (∑ z ∈ P_Z, (tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ)) ≤
      3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
        ((#(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) := by
    have hnat :
        (∑ z ∈ P_Z, tau3Nat (evalCubic c z.1 z.2).natAbs) ≤
        3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
          #(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) := by
      calc (∑ z ∈ P_Z, tau3Nat (evalCubic c z.1 z.2).natAbs)
          ≤ ∑ z ∈ P_Z,
              (3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
                if ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then 1 else 0) :=
            Finset.sum_le_sum htau3_pt
        _ = 3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
              ∑ z ∈ P_Z,
                (if ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then 1 else 0) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = 3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
              #(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) := by
            congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hr : ((∑ z ∈ P_Z, tau3Nat (evalCubic c z.1 z.2).natAbs : ℕ) : ℝ) ≤
        ((3 * ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
          #(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_sum] using hr
  have hab_bd : ∀ a ∈ Finset.Icc 1 N₂, ∀ b ∈ Finset.Icc 1 (N₂ / a),
      ((#(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) ≤
        (C_sub : ℝ) * (nuCubic c a : ℝ) * (nuCubic c b : ℝ) *
          (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) := by
    intro a ha b hb
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    have hpart := card_filter_dvd_evalCubic_eq_sum c hab1 (S := P_Z)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
    rw [hpart, Nat.cast_sum]
    have ht_bd : ∀ t ∈ cubicRootsModFinset c (a * b),
        ((#(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) ≤
          6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)) := by
      intro t _
      have hfilt_eq : P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) =
          B_Z.filter (fun z => IsPrim2 z ∧ ((a * b : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) := by
        dsimp [P_Z]; rw [Finset.filter_filter]
      rw [hfilt_eq]
      simpa [Nat.cast_mul] using card_prim_box_congruence_le hZ hab1 (t : ℤ)
    have hnu_sub : (nuCubic c (a * b) : ℝ) ≤ (C_sub : ℝ) * (nuCubic c a : ℝ) * (nuCubic c b : ℝ) := by
      exact_mod_cast (hsub_mul ha1 hb1)
    have hpos_rhs : 0 ≤ 6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)) := by
      have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ
      have := Real.log_nonneg hZ1
      positivity
    calc ∑ t ∈ cubicRootsModFinset c (a * b),
          ((#(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
        ≤ ∑ _t ∈ cubicRootsModFinset c (a * b),
            (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) :=
          Finset.sum_le_sum ht_bd
      _ = (nuCubic c (a * b) : ℝ) *
            (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_cubicRootsModFinset c hab1]
      _ ≤ (C_sub : ℝ) * (nuCubic c a : ℝ) * (nuCubic c b : ℝ) *
            (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) :=
          mul_le_mul_of_nonneg_right hnu_sub hpos_rhs
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ
  have hK1 : (1 : ℝ) ≤ (K_nat : ℝ) := Nat.one_le_cast.mpr hK_ge1
  have hlog_N2 : 1 + Real.log (N₂ : ℝ) ≤ L_K * (1 + Real.log (Z : ℝ)) := by
    have hl : Real.log (N₂ : ℝ) = Real.log (K_nat : ℝ) + 2 * Real.log (Z : ℝ) := by
      dsimp [N₂]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
    rw [hl]; dsimp [L_K]
    nlinarith [Real.log_nonneg hK1, Real.log_nonneg hZ1]
  have hsum_div_N2 : (∑ m ∈ Finset.Icc 1 N₂, (nuCubic c m : ℝ) / (m : ℝ)) ≤
      C_νi * L_K * (1 + Real.log (Z : ℝ)) := by
    have hi := hsum_νi (R_lo := 1) (R_hi := (N₂ : ℝ)) le_rfl (Nat.one_le_cast.mpr hN₂_ge1)
    rw [Nat.ceil_one, Nat.floor_natCast, Real.log_one, sub_zero] at hi
    exact hi.trans (by nlinarith [hCνi_pos])
  have hinner_b : ∀ a ∈ Finset.Icc 1 N₂,
      (∑ b ∈ Finset.Icc 1 (N₂ / a),
        (nuCubic c b : ℝ) *
          (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)))) ≤
      6 * (1 + Real.log (Z : ℝ)) * C_ν1 * ((N₂ : ℝ) / (a : ℝ)) +
        (32 * (Z : ℝ) ^ 2 / (a : ℝ)) * (C_νi * L_K * (1 + Real.log (Z : ℝ))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
    have ha_le : a ≤ N₂ := (Finset.mem_Icc.mp ha).2
    have hdiv_ge1 : 1 ≤ N₂ / a := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have hdiv_le_r : ((N₂ / a : ℕ) : ℝ) ≤ (N₂ : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      exact_mod_cast (Nat.div_mul_le_self N₂ a)
    have hdiv_sub : Finset.Icc 1 (N₂ / a) ⊆ Finset.Icc 1 N₂ :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N₂ a)
    have hb1 : (∑ b ∈ Finset.Icc 1 (N₂ / a), (nuCubic c b : ℝ)) ≤ C_ν1 * ((N₂ : ℝ) / (a : ℝ)) :=
      (hsum_ν1 (N₂ / a) hdiv_ge1).trans (mul_le_mul_of_nonneg_left hdiv_le_r hCν1_pos.le)
    have hb2 : (∑ b ∈ Finset.Icc 1 (N₂ / a), (nuCubic c b : ℝ) / (b : ℝ)) ≤
        C_νi * L_K * (1 + Real.log (Z : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub (fun _ _ _ => by positivity)).trans hsum_div_N2
    calc (∑ b ∈ Finset.Icc 1 (N₂ / a),
            (nuCubic c b : ℝ) *
              (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))))
        = 6 * (1 + Real.log (Z : ℝ)) * (∑ b ∈ Finset.Icc 1 (N₂ / a), (nuCubic c b : ℝ)) +
            (32 * (Z : ℝ) ^ 2 / (a : ℝ)) *
              (∑ b ∈ Finset.Icc 1 (N₂ / a), (nuCubic c b : ℝ) / (b : ℝ)) := by
          simp_rw [show ∀ b : ℕ, (nuCubic c b : ℝ) *
              (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) =
            6 * (1 + Real.log (Z : ℝ)) * (nuCubic c b : ℝ) +
              (32 * (Z : ℝ) ^ 2 / (a : ℝ)) * ((nuCubic c b : ℝ) / (b : ℝ)) from fun _ => by ring]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 6 * (1 + Real.log (Z : ℝ)) * (C_ν1 * ((N₂ : ℝ) / (a : ℝ))) +
            (32 * (Z : ℝ) ^ 2 / (a : ℝ)) * (C_νi * L_K * (1 + Real.log (Z : ℝ))) := by
          have := Real.log_nonneg hZ1
          gcongr
      _ = 6 * (1 + Real.log (Z : ℝ)) * C_ν1 * ((N₂ : ℝ) / (a : ℝ)) +
            (32 * (Z : ℝ) ^ 2 / (a : ℝ)) * (C_νi * L_K * (1 + Real.log (Z : ℝ))) := by ring
  have hN2_eq : (N₂ : ℝ) = (K_nat : ℝ) * (Z : ℝ) ^ 2 := by dsimp [N₂]; push_cast; ring
  have hdouble :
      (∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
        ((#(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ)) ≤
      (C_sub : ℝ) * (6 * C_ν1 * (K_nat : ℝ) * C_νi * L_K + 32 * (C_νi * L_K) ^ 2) *
        (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) ^ 2 := by
    calc (∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
            ((#(P_Z.filter (fun z => ((a * b : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ))
        ≤ ∑ a ∈ Finset.Icc 1 N₂, ∑ b ∈ Finset.Icc 1 (N₂ / a),
            (C_sub : ℝ) * (nuCubic c a : ℝ) * (nuCubic c b : ℝ) *
              (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hab_bd a ha b hb
      _ = ∑ a ∈ Finset.Icc 1 N₂, ((C_sub : ℝ) * (nuCubic c a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 (N₂ / a),
              (nuCubic c b : ℝ) *
                (6 * (1 + Real.log (Z : ℝ)) + 32 * (Z : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a ∈ Finset.Icc 1 N₂, ((C_sub : ℝ) * (nuCubic c a : ℝ)) *
            (6 * (1 + Real.log (Z : ℝ)) * C_ν1 * ((N₂ : ℝ) / (a : ℝ)) +
              (32 * (Z : ℝ) ^ 2 / (a : ℝ)) * (C_νi * L_K * (1 + Real.log (Z : ℝ)))) :=
          Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hinner_b a ha) (by positivity)
      _ = (C_sub : ℝ) *
            (6 * (1 + Real.log (Z : ℝ)) * C_ν1 * (N₂ : ℝ) +
              32 * (Z : ℝ) ^ 2 * (C_νi * L_K * (1 + Real.log (Z : ℝ)))) *
            (∑ a ∈ Finset.Icc 1 N₂, (nuCubic c a : ℝ) / (a : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (C_sub : ℝ) *
            (6 * (1 + Real.log (Z : ℝ)) * C_ν1 * (N₂ : ℝ) +
              32 * (Z : ℝ) ^ 2 * (C_νi * L_K * (1 + Real.log (Z : ℝ)))) *
            (C_νi * L_K * (1 + Real.log (Z : ℝ))) := by
          refine mul_le_mul_of_nonneg_left hsum_div_N2 ?_
          have := Real.log_nonneg hZ1
          positivity
      _ = (C_sub : ℝ) * (6 * C_ν1 * (K_nat : ℝ) * C_νi * L_K + 32 * (C_νi * L_K) ^ 2) *
            (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) ^ 2 := by
          rw [hN2_eq]; ring
  calc (∑ z ∈ P_Z, (tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ))
      ≤ 3 * ((C_sub : ℝ) * (6 * C_ν1 * (K_nat : ℝ) * C_νi * L_K + 32 * (C_νi * L_K) ^ 2) *
          (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) ^ 2) :=
        hswap.trans (mul_le_mul_of_nonneg_left hdouble (by norm_num))
    _ = C_τ3 * (Z : ℝ) ^ 2 * (1 + Real.log (Z : ℝ)) ^ 2 := by dsimp [C_τ3]; ring



/-! ### Section 4: Resultant + MVT Cubic Sublevel Cover and Unified Dyadic Outer Shell Bounds -/

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.add_one_le_exp 1
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
  rwa [Real.log_exp] at hl

private lemma hasDerivAt_realCubic_one (c : CubicCoeffs) (u : ℝ) :
    HasDerivAt (fun x => realCubic c x 1)
      (3 * u ^ 2 + 2 * (c.a1 : ℝ) * u + (c.a2 : ℝ)) u := by
  have hfn : (fun x : ℝ => realCubic c x 1) =
      fun x : ℝ => x ^ 3 + (c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x + (c.a3 : ℝ) := by
    ext x; unfold realCubic; ring
  rw [hfn]
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have h2 : HasDerivAt (fun x : ℝ => (c.a1 : ℝ) * x ^ 2) (2 * (c.a1 : ℝ) * u) u := by
    have hp := (hasDerivAt_pow 2 u).const_mul (c.a1 : ℝ)
    convert hp using 1; push_cast; ring
  have h1 : HasDerivAt (fun x : ℝ => (c.a2 : ℝ) * x) (c.a2 : ℝ) u := by
    simpa using (hasDerivAt_id u).const_mul (c.a2 : ℝ)
  have h0 : HasDerivAt (fun _ : ℝ => (c.a3 : ℝ)) 0 u := hasDerivAt_const u (c.a3 : ℝ)
  convert ((h3.add h2).add h1).add h0 using 1
  ring

private lemma cubic_bezout_real (c : CubicCoeffs) (u : ℝ) :
    ((-6 * (c.a1 : ℝ) ^ 2 + 18 * (c.a2 : ℝ)) * u +
      (-4 * (c.a1 : ℝ) ^ 3 + 15 * (c.a1 : ℝ) * (c.a2 : ℝ) - 27 * (c.a3 : ℝ))) *
      realCubic c u 1 +
    ((2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)) * u ^ 2 +
      (2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)) * u +
      ((c.a1 : ℝ) ^ 2 * (c.a2 : ℝ) + 3 * (c.a1 : ℝ) * (c.a3 : ℝ) - 4 * (c.a2 : ℝ) ^ 2)) *
      (3 * u ^ 2 + 2 * (c.a1 : ℝ) * u + (c.a2 : ℝ)) = (discCubic c : ℝ) := by
  unfold realCubic discCubic; push_cast; ring

private lemma sublevel_interval_of_deriv_sign {f f' : ℝ → ℝ}
    (hcont : Continuous f) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    {L U ε m₀ : ℝ} (_hLU : L ≤ U) (hε : 0 < ε) (hm₀ : 0 < m₀)
    (hsign : (∀ x ∈ Set.Ioo L U, 0 ≤ f' x) ∨ (∀ x ∈ Set.Ioo L U, f' x ≤ 0))
    (hfloor : ∀ x ∈ Set.Icc L U, |f x| ≤ ε → m₀ ≤ |f' x|) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ (2 / m₀) * ε ∧
      ∀ u ∈ Set.Icc L U, |f u| ≤ ε → a ≤ u ∧ u ≤ b := by
  let S : Set ℝ := {u ∈ Set.Icc L U | |f u| ≤ ε}
  by_cases hne : S.Nonempty
  · have hclosed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le (continuous_abs.comp hcont) continuous_const)
    have hbdd_lo : BddBelow S := ⟨L, fun u hu => hu.1.1⟩
    have hbdd_hi : BddAbove S := ⟨U, fun u hu => hu.1.2⟩
    set a : ℝ := sInf S
    set b : ℝ := sSup S
    have ha_mem : a ∈ S := hclosed.csInf_mem hne hbdd_lo
    have hb_mem : b ∈ S := hclosed.csSup_mem hne hbdd_hi
    have hab : a ≤ b := csInf_le hbdd_lo hb_mem
    refine ⟨a, b, hab, ?_, fun u hu hfu => ⟨csInf_le hbdd_lo ⟨hu, hfu⟩, le_csSup hbdd_hi ⟨hu, hfu⟩⟩⟩
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [heq, sub_self]; positivity
    · have hmid_abs : ∀ x ∈ Set.Ioo a b, |f x| ≤ ε := by
        intro x ⟨hax, hxb⟩
        obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope f f' hax hcont.continuousOn
          (fun t _ => hderiv t)
        obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope f f' hxb hcont.continuousOn
          (fun t _ => hderiv t)
        have hξ₁_LU : ξ₁ ∈ Set.Ioo L U :=
          ⟨lt_of_le_of_lt ha_mem.1.1 hξ₁.1, lt_of_lt_of_le (hξ₁.2.trans hxb) hb_mem.1.2⟩
        have hξ₂_LU : ξ₂ ∈ Set.Ioo L U :=
          ⟨lt_of_le_of_lt (ha_mem.1.1.trans hax.le) hξ₂.1, lt_of_lt_of_le hξ₂.2 hb_mem.1.2⟩
        have hfx_a : f x - f a = f' ξ₁ * (x - a) :=
          (eq_div_iff (sub_ne_zero.mpr hax.ne')).mp hsl₁ |>.symm
        have hfb_x : f b - f x = f' ξ₂ * (b - x) :=
          (eq_div_iff (sub_ne_zero.mpr hxb.ne')).mp hsl₂ |>.symm
        have hfa := abs_le.mp ha_mem.2
        have hfb := abs_le.mp hb_mem.2
        rcases hsign with hpos | hneg
        · have h1 : 0 ≤ f x - f a := by rw [hfx_a]; exact mul_nonneg (hpos ξ₁ hξ₁_LU) (by linarith)
          have h2 : 0 ≤ f b - f x := by rw [hfb_x]; exact mul_nonneg (hpos ξ₂ hξ₂_LU) (by linarith)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have h1 : f x - f a ≤ 0 := by
            rw [hfx_a]; exact mul_nonpos_of_nonpos_of_nonneg (hneg ξ₁ hξ₁_LU) (by linarith)
          have h2 : f b - f x ≤ 0 := by
            rw [hfb_x]; exact mul_nonpos_of_nonpos_of_nonneg (hneg ξ₂ hξ₂_LU) (by linarith)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont.continuousOn
        (fun t _ => hderiv t)
      have hξ_LU : ξ ∈ Set.Icc L U :=
        ⟨ha_mem.1.1.trans hξ.1.le, hξ.2.le.trans hb_mem.1.2⟩
      have hm_le : m₀ ≤ |f' ξ| := hfloor ξ hξ_LU (hmid_abs ξ hξ)
      have hdiff_eq : f b - f a = f' ξ * (b - a) :=
        (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl |>.symm
      have habs_fb_fa : |f b - f a| ≤ 2 * ε := by
        calc |f b - f a| ≤ |f b| + |f a| := abs_sub _ _
          _ ≤ ε + ε := add_le_add hb_mem.2 ha_mem.2
          _ = 2 * ε := by ring
      have hprod_le : m₀ * (b - a) ≤ 2 * ε := by
        calc m₀ * (b - a) ≤ |f' ξ| * (b - a) :=
              mul_le_mul_of_nonneg_right hm_le (by linarith)
          _ = |f' ξ * (b - a)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < b - a)]
          _ = |f b - f a| := by rw [hdiff_eq]
          _ ≤ 2 * ε := habs_fb_fa
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₀]
      linarith
  · refine ⟨L, L, le_rfl, by rw [sub_self]; positivity, fun u hu hfu => ?_⟩
    exact False.elim (hne ⟨u, hu, hfu⟩)

/-- **Resultant + Mean-Value-Theorem Cubic Sublevel 3-Interval Cover
(`exists_cubic_sublevel_three_intervals`)**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), there exists `C_sub_len > 0` such that for
every `ε > 0`, `{u ∈ [-2 * coeffSum c, 2 * coeffSum c] : |realCubic c u 1| ≤ ε}` is covered by three
closed intervals `[a_i, b_i]` (`i = 1, 2, 3`) of length `b_i - a_i ≤ C_sub_len * ε`. -/
theorem exists_cubic_sublevel_three_intervals {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_sub_len : ℝ, 0 < C_sub_len ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
          a₁ ≤ b₁ ∧ b₁ - a₁ ≤ C_sub_len * ε ∧
          a₂ ≤ b₂ ∧ b₂ - a₂ ≤ C_sub_len * ε ∧
          a₃ ≤ b₃ ∧ b₃ - a₃ ≤ C_sub_len * ε ∧
          ∀ u : ℝ, |u| ≤ 2 * coeffSum c → |realCubic c u 1| ≤ ε →
            (a₁ ≤ u ∧ u ≤ b₁) ∨ (a₂ ≤ u ∧ u ≤ b₂) ∨ (a₃ ≤ u ∧ u ≤ b₃) := by
  let R_u : ℝ := 2 * coeffSum c
  have hRu_pos : 0 < R_u := mul_pos (by norm_num) (coeffSum_pos c)
  let f : ℝ → ℝ := fun u => realCubic c u 1
  let f' : ℝ → ℝ := fun u => 3 * u ^ 2 + 2 * (c.a1 : ℝ) * u + (c.a2 : ℝ)
  have hcont_f : Continuous f := by
    have : f = fun u => u ^ 3 + (c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ) := by
      ext u; dsimp [f]; unfold realCubic; ring
    rw [this]; fun_prop
  have hderiv_f : ∀ u : ℝ, HasDerivAt f (f' u) u := hasDerivAt_realCubic_one c
  let p₁ : ℝ := -6 * (c.a1 : ℝ) ^ 2 + 18 * (c.a2 : ℝ)
  let p₀ : ℝ := -4 * (c.a1 : ℝ) ^ 3 + 15 * (c.a1 : ℝ) * (c.a2 : ℝ) - 27 * (c.a3 : ℝ)
  let q₂ : ℝ := 2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)
  let q₁ : ℝ := 2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)
  let q₀ : ℝ := (c.a1 : ℝ) ^ 2 * (c.a2 : ℝ) + 3 * (c.a1 : ℝ) * (c.a3 : ℝ) - 4 * (c.a2 : ℝ) ^ 2
  let P_max : ℝ := 1 + |p₁| * R_u + |p₀|
  let Q_max : ℝ := 1 + |q₂| * R_u ^ 2 + |q₁| * R_u + |q₀|
  have hP_pos : 0 < P_max := by dsimp [P_max]; positivity
  have hQ_pos : 0 < Q_max := by dsimp [Q_max]; positivity
  have hdisc1 : (1 : ℝ) ≤ |(discCubic c : ℝ)| := by
    have hne := discCubic_ne_zero hc
    have h1 : 1 ≤ (discCubic c).natAbs := Int.natAbs_pos.mpr hne
    have h2 : (1 : ℝ) ≤ ((discCubic c).natAbs : ℝ) := Nat.one_le_cast.mpr h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (discCubic c))
    simp only [Int.cast_abs, Int.cast_natCast] at h3
    rwa [← h3] at h2
  have hfloor_deriv : ∀ u : ℝ, |u| ≤ R_u → |f u| ≤ 1 / (2 * P_max) →
      1 / (2 * Q_max) ≤ |f' u| := by
    intro u hu hfu
    have hPu : |p₁ * u + p₀| ≤ P_max := by
      calc |p₁ * u + p₀| ≤ |p₁ * u| + |p₀| := abs_add_le _ _
        _ = |p₁| * |u| + |p₀| := by rw [abs_mul]
        _ ≤ |p₁| * R_u + |p₀| := add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) le_rfl
        _ ≤ P_max := by dsimp [P_max]; linarith
    have hQu : |q₂ * u ^ 2 + q₁ * u + q₀| ≤ Q_max := by
      have hu2 : |u ^ 2| ≤ R_u ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      calc |q₂ * u ^ 2 + q₁ * u + q₀| ≤ |q₂ * u ^ 2 + q₁ * u| + |q₀| := abs_add_le _ _
        _ ≤ (|q₂ * u ^ 2| + |q₁ * u|) + |q₀| := add_le_add (abs_add_le _ _) le_rfl
        _ = |q₂| * |u ^ 2| + |q₁| * |u| + |q₀| := by rw [abs_mul, abs_mul]
        _ ≤ |q₂| * R_u ^ 2 + |q₁| * R_u + |q₀| := add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hu2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) le_rfl
        _ ≤ Q_max := by dsimp [Q_max]; linarith
    have hbez := cubic_bezout_real c u
    have htri : |(discCubic c : ℝ)| ≤ P_max * |f u| + Q_max * |f' u| := by
      have hid_d : (discCubic c : ℝ) = (p₁ * u + p₀) * f u + (q₂ * u ^ 2 + q₁ * u + q₀) * f' u := by
        rw [← hbez]
      rw [hid_d]
      calc |(p₁ * u + p₀) * f u + (q₂ * u ^ 2 + q₁ * u + q₀) * f' u|
          ≤ |(p₁ * u + p₀) * f u| + |(q₂ * u ^ 2 + q₁ * u + q₀) * f' u| := abs_add_le _ _
        _ = |p₁ * u + p₀| * |f u| + |q₂ * u ^ 2 + q₁ * u + q₀| * |f' u| := by rw [abs_mul, abs_mul]
        _ ≤ P_max * |f u| + Q_max * |f' u| := add_le_add
            (mul_le_mul_of_nonneg_right hPu (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hQu (abs_nonneg _))
    have hP_half : P_max * |f u| ≤ 1 / 2 := by
      calc P_max * |f u| ≤ P_max * (1 / (2 * P_max)) :=
            mul_le_mul_of_nonneg_left hfu hP_pos.le
        _ = 1 / 2 := by field_simp [hP_pos.ne']
    have hQ_half : (1 / 2 : ℝ) ≤ Q_max * |f' u| := by linarith
    rw [div_le_iff₀ (mul_pos (by norm_num) hQ_pos)]
    linarith
  have hpart3 : ∃ (L₁ U₁ L₂ U₂ L₃ U₃ : ℝ),
      -R_u ≤ L₁ ∧ L₁ ≤ U₁ ∧ U₁ ≤ R_u ∧
      -R_u ≤ L₂ ∧ L₂ ≤ U₂ ∧ U₂ ≤ R_u ∧
      -R_u ≤ L₃ ∧ L₃ ≤ U₃ ∧ U₃ ≤ R_u ∧
      ((∀ x ∈ Set.Ioo L₁ U₁, 0 ≤ f' x) ∨ (∀ x ∈ Set.Ioo L₁ U₁, f' x ≤ 0)) ∧
      ((∀ x ∈ Set.Ioo L₂ U₂, 0 ≤ f' x) ∨ (∀ x ∈ Set.Ioo L₂ U₂, f' x ≤ 0)) ∧
      ((∀ x ∈ Set.Ioo L₃ U₃, 0 ≤ f' x) ∨ (∀ x ∈ Set.Ioo L₃ U₃, f' x ≤ 0)) ∧
      (∀ u : ℝ, |u| ≤ R_u → u ∈ Set.Icc L₁ U₁ ∨ u ∈ Set.Icc L₂ U₂ ∨ u ∈ Set.Icc L₃ U₃) := by
    let Δ_q : ℝ := (c.a1 : ℝ) ^ 2 - 3 * (c.a2 : ℝ)
    by_cases hΔ : Δ_q ≤ 0
    · have hf'_nn : ∀ x : ℝ, 0 ≤ f' x := fun x => by
        have hid : f' x = 3 * (x + (c.a1 : ℝ) / 3) ^ 2 - Δ_q / 3 := by
          dsimp [f', Δ_q]; ring
        rw [hid]; nlinarith [sq_nonneg (x + (c.a1 : ℝ) / 3)]
      refine ⟨-R_u, R_u, -R_u, R_u, -R_u, R_u,
        le_rfl, by linarith, le_rfl, le_rfl, by linarith, le_rfl, le_rfl, by linarith, le_rfl,
        Or.inl (fun x _ => hf'_nn x), Or.inl (fun x _ => hf'_nn x), Or.inl (fun x _ => hf'_nn x),
        fun u hu => Or.inl (abs_le.mp hu)⟩
    · push Not at hΔ
      let r₁ : ℝ := (-(c.a1 : ℝ) - Real.sqrt Δ_q) / 3
      let r₂ : ℝ := (-(c.a1 : ℝ) + Real.sqrt Δ_q) / 3
      have hr12 : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg Δ_q]
      have hfac : ∀ x : ℝ, f' x = 3 * (x - r₁) * (x - r₂) := fun x => by
        have hsq : Real.sqrt Δ_q * Real.sqrt Δ_q = Δ_q := Real.mul_self_sqrt hΔ.le
        dsimp [f', r₁, r₂]
        calc 3 * x ^ 2 + 2 * (c.a1 : ℝ) * x + (c.a2 : ℝ)
            = 3 * (x + (c.a1 : ℝ) / 3) ^ 2 - Δ_q / 3 := by dsimp [Δ_q]; ring
          _ = 3 * (x + (c.a1 : ℝ) / 3) ^ 2 - (Real.sqrt Δ_q * Real.sqrt Δ_q) / 3 := by rw [hsq]
          _ = 3 * (x - (-(c.a1 : ℝ) - Real.sqrt Δ_q) / 3) *
                (x - (-(c.a1 : ℝ) + Real.sqrt Δ_q) / 3) := by ring
      let c₁ : ℝ := max (-R_u) (min r₁ R_u)
      let c₂ : ℝ := max (-R_u) (min r₂ R_u)
      have hc1_lo : -R_u ≤ c₁ := le_max_left _ _
      have hc1_hi : c₁ ≤ R_u := max_le (by linarith) (min_le_right _ _)
      have hc2_lo : -R_u ≤ c₂ := le_max_left _ _
      have hc2_hi : c₂ ≤ R_u := max_le (by linarith) (min_le_right _ _)
      have hc12 : c₁ ≤ c₂ := max_le_max le_rfl (min_le_min hr12 le_rfl)
      refine ⟨-R_u, c₁, c₁, c₂, c₂, R_u,
        le_rfl, hc1_lo, hc1_hi, hc1_lo, hc12, hc2_hi, hc2_lo, hc2_hi, le_rfl,
        Or.inl (fun x hx => ?_), Or.inr (fun x hx => ?_), Or.inl (fun x hx => ?_),
        fun u hu => ?_⟩
      · have hx_lt_r1 : x < r₁ := by
          by_cases h : -R_u ≤ min r₁ R_u
          · have hc1_le : c₁ ≤ r₁ := by dsimp [c₁]; rw [max_eq_right h]; exact min_le_left _ _
            exact hx.2.trans_le hc1_le
          · push Not at h
            have hc1_eq : c₁ = -R_u := max_eq_left h.le
            linarith [hx.1, hx.2]
        rw [hfac x]
        nlinarith
      · have hr1_le_x : r₁ ≤ x := by
          have hr1_c1 : min r₁ R_u ≤ c₁ := le_max_right _ _
          by_cases hr1R : r₁ ≤ R_u
          · rw [min_eq_left hr1R] at hr1_c1; exact hr1_c1.trans hx.1.le
          · push Not at hr1R
            rw [min_eq_right hr1R.le] at hr1_c1
            linarith [hx.1, hx.2, hc2_hi]
        have hx_le_r2 : x ≤ r₂ := by
          by_cases h : -R_u ≤ min r₂ R_u
          · have hc2_le : c₂ ≤ r₂ := by dsimp [c₂]; rw [max_eq_right h]; exact min_le_left _ _
            exact hx.2.le.trans hc2_le
          · push Not at h
            have hc2_eq : c₂ = -R_u := max_eq_left h.le
            linarith [hx.1, hx.2, hc1_lo]
        rw [hfac x]
        nlinarith
      · have hr2_le_x : r₂ ≤ x := by
          have hr2_c2 : min r₂ R_u ≤ c₂ := le_max_right _ _
          by_cases hr2R : r₂ ≤ R_u
          · rw [min_eq_left hr2R] at hr2_c2; exact hr2_c2.trans hx.1.le
          · push Not at hr2R
            rw [min_eq_right hr2R.le] at hr2_c2
            linarith [hx.1, hx.2]
        rw [hfac x]
        nlinarith
      · obtain ⟨hu1, hu2⟩ := abs_le.mp hu
        by_cases h1 : u ≤ c₁
        · exact Or.inl ⟨hu1, h1⟩
        · push Not at h1
          by_cases h2 : u ≤ c₂
          · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
          · push Not at h2
            exact Or.inr (Or.inr ⟨h2.le, hu2⟩)
  obtain ⟨L₁, U₁, L₂, U₂, L₃, U₃,
    hL₁_lo, hLU₁, hU₁_hi, hL₂_lo, hLU₂, hU₂_hi, hL₃_lo, hLU₃, hU₃_hi,
    hsg₁, hsg₂, hsg₃, hcov_u⟩ := hpart3
  let C_sub_len : ℝ := max (4 * Q_max) (4 * R_u * P_max)
  have hC_pos : 0 < C_sub_len := lt_of_lt_of_le (by positivity : 0 < 4 * Q_max) (le_max_left _ _)
  refine ⟨C_sub_len, hC_pos, fun {ε} hε => ?_⟩
  by_cases hε_sm : ε ≤ 1 / (2 * P_max)
  · have hm₀_pos : 0 < 1 / (2 * Q_max) := by positivity
    have h4Q_eq : 2 / (1 / (2 * Q_max)) = 4 * Q_max := by field_simp [hQ_pos.ne']; ring
    have h4Q_le : (2 / (1 / (2 * Q_max))) * ε ≤ C_sub_len * ε := by
      rw [h4Q_eq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
    obtain ⟨a₁, b₁, hab₁, hlen₁, hcov₁⟩ := sublevel_interval_of_deriv_sign hcont_f hderiv_f
      hLU₁ hε hm₀_pos hsg₁
      (fun x hx hfx => hfloor_deriv x (abs_le.mpr ⟨hL₁_lo.trans hx.1, hx.2.trans hU₁_hi⟩)
        (hfx.trans hε_sm))
    obtain ⟨a₂, b₂, hab₂, hlen₂, hcov₂⟩ := sublevel_interval_of_deriv_sign hcont_f hderiv_f
      hLU₂ hε hm₀_pos hsg₂
      (fun x hx hfx => hfloor_deriv x (abs_le.mpr ⟨hL₂_lo.trans hx.1, hx.2.trans hU₂_hi⟩)
        (hfx.trans hε_sm))
    obtain ⟨a₃, b₃, hab₃, hlen₃, hcov₃⟩ := sublevel_interval_of_deriv_sign hcont_f hderiv_f
      hLU₃ hε hm₀_pos hsg₃
      (fun x hx hfx => hfloor_deriv x (abs_le.mpr ⟨hL₃_lo.trans hx.1, hx.2.trans hU₃_hi⟩)
        (hfx.trans hε_sm))
    refine ⟨a₁, b₁, a₂, b₂, a₃, b₃,
      hab₁, hlen₁.trans h4Q_le, hab₂, hlen₂.trans h4Q_le, hab₃, hlen₃.trans h4Q_le,
      fun u hu hfu => ?_⟩
    rcases hcov_u u hu with h1 | h2 | h3
    · exact Or.inl (hcov₁ u h1 hfu)
    · exact Or.inr (Or.inl (hcov₂ u h2 hfu))
    · exact Or.inr (Or.inr (hcov₃ u h3 hfu))
  · push Not at hε_sm
    have hlen_big : R_u - (-R_u) ≤ C_sub_len * ε := by
      have h1 : 1 < 2 * P_max * ε := by
        have := (div_lt_iff₀ (mul_pos (by norm_num) hP_pos)).mp hε_sm
        linarith
      have h2 : 2 * R_u ≤ (4 * R_u * P_max) * ε := by nlinarith
      have h3 : (4 * R_u * P_max) * ε ≤ C_sub_len * ε :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
      linarith
    refine ⟨-R_u, R_u, -R_u, R_u, -R_u, R_u,
      by linarith, hlen_big, by linarith, hlen_big, by linarith, hlen_big,
      fun u hu _ => Or.inl (abs_le.mp hu)⟩

/-- Dyadic outer shell of primitive vectors `z ∈ ℤ²` with `Z₁ ≤ height2 z < 2 * Z₁` and
`M_k ≤ |f_c(z)| < 2 * M_k`. -/
def outerShell (c : CubicCoeffs) (Z₁ M_k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 * (Z₁ : ℤ))) (2 * (Z₁ : ℤ))) ×ˢ
    (Finset.Icc (-(2 * (Z₁ : ℤ))) (2 * (Z₁ : ℤ)))).filter fun z =>
    IsPrim2 z ∧ Z₁ ≤ height2 z ∧ height2 z < 2 * Z₁ ∧
      M_k ≤ (evalCubic c z.1 z.2).natAbs ∧ (evalCubic c z.1 z.2).natAbs < 2 * M_k

lemma mem_outerShell {c : CubicCoeffs} {Z₁ M_k : ℕ} {z : ℤ × ℤ} :
    z ∈ outerShell c Z₁ M_k ↔
      IsPrim2 z ∧ Z₁ ≤ height2 z ∧ height2 z < 2 * Z₁ ∧
        M_k ≤ (evalCubic c z.1 z.2).natAbs ∧ (evalCubic c z.1 z.2).natAbs < 2 * M_k := by
  unfold outerShell
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hlt : height2 z < 2 * Z₁ := h.2.2.1
  unfold height2 at hlt
  have h1 : z.1.natAbs ≤ 2 * Z₁ := (le_max_left _ _).trans hlt.le
  have h2 : z.2.natAbs ≤ 2 * Z₁ := (le_max_right _ _).trans hlt.le
  have hz1 : |(z.1 : ℤ)| ≤ 2 * (Z₁ : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have hz2 : |(z.2 : ℤ)| ≤ 2 * (Z₁ : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hz1),
    Finset.mem_Icc.mpr (abs_le.mp hz2)⟩

private lemma prim_coords_ne_zero_of_two_le {z : ℤ × ℤ} (hz : IsPrim2 z) (h2 : 2 ≤ height2 z) :
    z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  constructor
  · intro h10
    unfold IsPrim2 at hz; unfold height2 at h2
    rw [h10] at hz h2
    simp only [Int.natAbs_zero, Nat.gcd_zero_left, zero_le, max_eq_right] at hz h2
    omega
  · intro h20
    unfold IsPrim2 at hz; unfold height2 at h2
    rw [h20] at hz h2
    simp only [Int.natAbs_zero, Nat.gcd_zero_right, zero_le, max_eq_left] at hz h2
    omega

private lemma abs_realCubic_ge_half_of_gt_two_coeffSum (c : CubicCoeffs) {z : ℤ × ℤ}
    (hz2 : z.2 ≠ 0) (hgt : 2 * coeffSum c < |(z.1 : ℝ) / (z.2 : ℝ)|) :
    (height2 z : ℝ) ^ 3 / 2 ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| ∧
      |(z.1 : ℝ)| = (height2 z : ℝ) := by
  have hy_pos : (0 : ℝ) < |(z.2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz2)
  have hcs1 : 1 ≤ coeffSum c := one_le_coeffSum c
  rw [abs_div] at hgt
  have hx_gt : 2 * coeffSum c * |(z.2 : ℝ)| < |(z.1 : ℝ)| := (lt_div_iff₀ hy_pos).mp hgt
  have hx_ge_y : |(z.2 : ℝ)| ≤ |(z.1 : ℝ)| := by nlinarith
  have hht_eq : |(z.1 : ℝ)| = (height2 z : ℝ) := by
    rw [← max_abs_intCast_eq_height2 z, max_eq_left hx_ge_y]
  refine ⟨?_, hht_eq⟩
  have hy_le : |(z.2 : ℝ)| ≤ |(z.1 : ℝ)| / (2 * coeffSum c) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hy2 : |(z.2 : ℝ)| ^ 2 ≤ |(z.1 : ℝ)| * |(z.2 : ℝ)| := by
    nlinarith [mul_le_mul_of_nonneg_right hx_ge_y hy_pos.le]
  have hy3 : |(z.2 : ℝ)| ^ 3 ≤ |(z.1 : ℝ)| ^ 2 * |(z.2 : ℝ)| := by
    nlinarith [mul_le_mul_of_nonneg_right hx_ge_y (sq_nonneg |(z.2 : ℝ)|)]
  have hrem : |(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) +
      (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2 + (c.a3 : ℝ) * (z.2 : ℝ) ^ 3| ≤
      (coeffSum c - 1) * |(z.1 : ℝ)| ^ 2 * |(z.2 : ℝ)| := by
    calc |(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) +
            (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2 + (c.a3 : ℝ) * (z.2 : ℝ) ^ 3|
        ≤ |(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) + (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2| +
            |(c.a3 : ℝ) * (z.2 : ℝ) ^ 3| := abs_add_le _ _
      _ ≤ (|(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ)| + |(c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2|) +
            |(c.a3 : ℝ) * (z.2 : ℝ) ^ 3| := add_le_add (abs_add_le _ _) le_rfl
      _ = |(c.a1 : ℝ)| * |(z.1 : ℝ)| ^ 2 * |(z.2 : ℝ)| +
            |(c.a2 : ℝ)| * |(z.1 : ℝ)| * |(z.2 : ℝ)| ^ 2 +
            |(c.a3 : ℝ)| * |(z.2 : ℝ)| ^ 3 := by
          simp only [abs_mul, abs_pow]
      _ ≤ |(c.a1 : ℝ)| * |(z.1 : ℝ)| ^ 2 * |(z.2 : ℝ)| +
            |(c.a2 : ℝ)| * |(z.1 : ℝ)| * (|(z.1 : ℝ)| * |(z.2 : ℝ)|) +
            |(c.a3 : ℝ)| * (|(z.1 : ℝ)| ^ 2 * |(z.2 : ℝ)|) := by
          gcongr
      _ = (coeffSum c - 1) * |(z.1 : ℝ)| ^ 2 * |(z.2 : ℝ)| := by
          unfold coeffSum; ring
  have hrem_half : |(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) +
      (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2 + (c.a3 : ℝ) * (z.2 : ℝ) ^ 3| ≤
      |(z.1 : ℝ)| ^ 3 / 2 := by
    calc |(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) +
            (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2 + (c.a3 : ℝ) * (z.2 : ℝ) ^ 3|
        ≤ (coeffSum c - 1) * |(z.1 : ℝ)| ^ 2 * (|(z.1 : ℝ)| / (2 * coeffSum c)) :=
          hrem.trans (mul_le_mul_of_nonneg_left hy_le
            (mul_nonneg (by linarith) (sq_nonneg _)))
      _ ≤ coeffSum c * |(z.1 : ℝ)| ^ 2 * (|(z.1 : ℝ)| / (2 * coeffSum c)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [sq_nonneg |(z.1 : ℝ)|]
      _ = |(z.1 : ℝ)| ^ 3 / 2 := by field_simp [(coeffSum_pos c).ne']
  have hcub_split : (z.1 : ℝ) ^ 3 = realCubic c (z.1 : ℝ) (z.2 : ℝ) -
      ((c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) +
        (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2 + (c.a3 : ℝ) * (z.2 : ℝ) ^ 3) := by
    unfold realCubic; ring
  have habs_z1 : |(z.1 : ℝ)| ^ 3 ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| + |(z.1 : ℝ)| ^ 3 / 2 := by
    calc |(z.1 : ℝ)| ^ 3 = |(z.1 : ℝ) ^ 3| := (abs_pow _ 3).symm
      _ ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| +
            |(c.a1 : ℝ) * (z.1 : ℝ) ^ 2 * (z.2 : ℝ) +
              (c.a2 : ℝ) * (z.1 : ℝ) * (z.2 : ℝ) ^ 2 + (c.a3 : ℝ) * (z.2 : ℝ) ^ 3| := by
          conv_lhs => rw [hcub_split]
          exact abs_sub _ _
      _ ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| + |(z.1 : ℝ)| ^ 3 / 2 :=
          add_le_add le_rfl hrem_half
  rw [← hht_eq]; linarith

private lemma window_divisors_le_two_small {M_k n : ℕ} (hMk : 1 ≤ M_k)
    (hn_lo : M_k ≤ n) (hn_hi : n < 2 * M_k)
    {W_lo W_hi : ℝ} (hWlo : 1 ≤ W_lo) (hWle : W_lo ≤ W_hi) :
    let D_max : ℕ := Nat.sqrt (2 * M_k)
    let R₂_lo : ℝ := max 1 ((M_k : ℝ) / W_hi)
    let R₂_hi : ℝ := max 1 (2 * (M_k : ℝ) / W_lo)
    ((#(n.divisors.filter (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi)) : ℕ) : ℝ) ≤
      (∑ d ∈ Finset.Icc (Nat.ceil W_lo) (min D_max (Nat.floor W_hi)),
        if (d : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) +
      (∑ d ∈ Finset.Icc (Nat.ceil R₂_lo) (min D_max (Nat.floor R₂_hi)),
        if (d : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) := by
  intro D_max R₂_lo R₂_hi
  have hn_pos : 1 ≤ n := hMk.trans hn_lo
  have hn_ne : n ≠ 0 := by omega
  let W_fin : Finset ℕ := n.divisors.filter (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi)
  let W_sm : Finset ℕ := W_fin.filter (fun w => w ≤ D_max)
  let W_lg : Finset ℕ := W_fin.filter (fun w => D_max < w)
  have hcov : W_fin = W_sm ∪ W_lg := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, W_sm, W_lg]
    by_cases h : w ≤ D_max
    · exact ⟨fun hw => Or.inl ⟨hw, h⟩, fun hr => hr.elim And.left And.left⟩
    · push Not at h
      exact ⟨fun hw => Or.inr ⟨hw, h⟩, fun hr => hr.elim And.left And.left⟩
  let F₁ : Finset ℕ := (Finset.Icc (Nat.ceil W_lo) (min D_max (Nat.floor W_hi))).filter
    (fun d : ℕ => (d : ℤ) ∣ (n : ℤ))
  let F₂ : Finset ℕ := (Finset.Icc (Nat.ceil R₂_lo) (min D_max (Nat.floor R₂_hi))).filter
    (fun d : ℕ => (d : ℤ) ∣ (n : ℤ))
  have hsm_sub : W_sm ⊆ F₁ := by
    intro w hw
    obtain ⟨hw_f, hw_D⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw_div, hw_lo, hw_hi⟩ := Finset.mem_filter.mp hw_f
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr hw_lo, le_min hw_D (Nat.le_floor hw_hi)⟩,
      Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp hw_div).1⟩
  have hlg_le : #W_lg ≤ #F₂ := by
    refine Finset.card_le_card_of_injOn (fun w => n / w) (fun w hw => ?_)
      (fun w₁ hw₁ w₂ hw₂ heq => ?_)
    · obtain ⟨hw_f, hw_gt⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw_div, hw_lo, hw_hi⟩ := Finset.mem_filter.mp hw_f
      have hw_dvd : w ∣ n := (Nat.mem_divisors.mp hw_div).1
      set d : ℕ := n / w
      have hdw : w * d = n := Nat.mul_div_cancel' hw_dvd
      have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn_pos hw_dvd)
        (Nat.pos_of_dvd_of_pos hw_dvd hn_pos)
      have hd_le_D : d ≤ D_max := by
        by_contra hgt; push Not at hgt
        have hmul : (D_max + 1) * (D_max + 1) ≤ w * d := Nat.mul_le_mul hw_gt hgt
        have hlt_sq : 2 * M_k < (D_max + 1) * (D_max + 1) := Nat.lt_succ_sqrt (2 * M_k)
        omega
      have hWlo_pos : 0 < W_lo := zero_lt_one.trans_le hWlo
      have hWhi_pos : 0 < W_hi := hWlo_pos.trans_le hWle
      have hd_r_eq : (w : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hdw
      have hd_ge_R2 : R₂_lo ≤ (d : ℝ) := by
        refine max_le (Nat.one_le_cast.mpr hd_pos) ?_
        rw [div_le_iff₀ hWhi_pos]
        have hn_ge : (M_k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_lo
        calc (M_k : ℝ) ≤ (n : ℝ) := hn_ge
          _ = (w : ℝ) * (d : ℝ) := hd_r_eq.symm
          _ ≤ W_hi * (d : ℝ) := mul_le_mul_of_nonneg_right hw_hi (Nat.cast_nonneg d)
          _ = (d : ℝ) * W_hi := mul_comm _ _
      have hd_le_R2 : (d : ℝ) ≤ R₂_hi := by
        refine le_trans ?_ (le_max_right 1 (2 * (M_k : ℝ) / W_lo))
        rw [le_div_iff₀ hWlo_pos]
        have hn_lt : (n : ℝ) ≤ 2 * (M_k : ℝ) := by
          have : n ≤ 2 * M_k := hn_hi.le
          exact_mod_cast this
        calc (d : ℝ) * W_lo ≤ (d : ℝ) * (w : ℝ) :=
              mul_le_mul_of_nonneg_left hw_lo (Nat.cast_nonneg d)
          _ = (n : ℝ) := by rw [mul_comm, hd_r_eq]
          _ ≤ 2 * (M_k : ℝ) := hn_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.ceil_le.mpr hd_ge_R2, le_min hd_le_D (Nat.le_floor hd_le_R2)⟩,
        Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hw_dvd)⟩
    · dsimp only at heq
      have hd₁ : w₁ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1).1
      have hd₂ : w₂ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1).1
      have hq_pos : 0 < n / w₁ :=
        Nat.div_pos (Nat.le_of_dvd hn_pos hd₁) (Nat.pos_of_dvd_of_pos hd₁ hn_pos)
      have h1 : w₁ * (n / w₁) = n := Nat.mul_div_cancel' hd₁
      have h2 : w₂ * (n / w₁) = n := by rw [heq]; exact Nat.mul_div_cancel' hd₂
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
  have hnat : #W_fin ≤ #F₁ + #F₂ := by
    rw [hcov]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card hsm_sub) hlg_le)
  have hr : ((#W_fin : ℕ) : ℝ) ≤ ((#F₁ : ℕ) : ℝ) + ((#F₂ : ℕ) : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hnat
    push_cast at h; exact h
  have hf1 : ((#F₁ : ℕ) : ℝ) = ∑ d ∈ Finset.Icc (Nat.ceil W_lo) (min D_max (Nat.floor W_hi)),
      if (d : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0 := by
    dsimp [F₁]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf2 : ((#F₂ : ℕ) : ℝ) = ∑ d ∈ Finset.Icc (Nat.ceil R₂_lo) (min D_max (Nat.floor R₂_hi)),
      if (d : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0 := by
    dsimp [F₂]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hf1, hf2] at hr
  exact hr

private def outerShellI (c : CubicCoeffs) (Z₁ M_k : ℕ) : Finset (ℤ × ℤ) :=
  (outerShell c Z₁ M_k).filter (fun z => |(z.1 : ℝ) / (z.2 : ℝ)| ≤ 2 * coeffSum c)

private def outerShellII (c : CubicCoeffs) (Z₁ M_k : ℕ) : Finset (ℤ × ℤ) :=
  (outerShell c Z₁ M_k).filter (fun z => 2 * coeffSum c < |(z.1 : ℝ) / (z.2 : ℝ)|)

private def outerYSlab (c : CubicCoeffs) (Z₁ M_k s : ℕ) : Finset (ℤ × ℤ) :=
  (outerShellII c Z₁ M_k).filter (fun z => 2 ^ s ≤ z.2.natAbs ∧ z.2.natAbs < 2 ^ (s + 1))

private lemma card_outerYSlab_dvd_le (c : CubicCoeffs) {Z₁ M_k s d : ℕ}
    (hd1 : 1 ≤ d) :
    ((#((outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) ≤
      (nuCubic c d : ℝ) * (2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) := by
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hpart := card_filter_dvd_evalCubic_eq_sum c hd1 (S := outerYSlab c Z₁ M_k s)
    (fun _ hz => (mem_outerShell.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1)
  rw [hpart, Nat.cast_sum]
  have ht_bd : ∀ t ∈ cubicRootsModFinset c d,
      ((#((outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) ≤
        2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ) := by
    intro t _
    let F_all : Finset (ℤ × ℤ) := (outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))
    let F_pos : Finset (ℤ × ℤ) := F_all.filter (fun z => 0 < z.2)
    let F_neg_img : Finset (ℤ × ℤ) :=
      (F_all.filter (fun z => z.2 < 0)).image (fun z => (-z.1, -z.2))
    have hF_card : #F_all ≤ #F_pos + #F_neg_img := by
      have hcov : F_all ⊆ F_pos ∪ F_all.filter (fun z => z.2 < 0) := by
        intro z hz
        have hy_lo := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
        have h1 : 1 ≤ z.2.natAbs := Nat.one_le_two_pow.trans hy_lo
        have hz2_ne : z.2 ≠ 0 := Int.natAbs_pos.mp h1
        simp only [Finset.mem_union, Finset.mem_filter, F_pos]
        rcases lt_or_gt_of_ne hz2_ne with hlt | hgt
        · exact Or.inr ⟨hz, hlt⟩
        · exact Or.inl ⟨hz, hgt⟩
      have hinj_c : #(F_all.filter (fun z => z.2 < 0)) = #F_neg_img :=
        (Finset.card_image_of_injective _ fun z₁ z₂ h => by
          have h1 : -z₁.1 = -z₂.1 := (Prod.mk.inj h).1
          have h2 : -z₁.2 = -z₂.2 := (Prod.mk.inj h).2
          ext <;> omega).symm
      rw [← hinj_c]
      exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hhalf_G : ∀ G : Finset (ℤ × ℤ),
        (∀ z ∈ G, IsPrim2 z ∧ (0 < (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * ((2 : ℝ) ^ s)) ∧
          (-2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s) ≤ (z.1 : ℝ) / (z.2 : ℝ) ∧
            (z.1 : ℝ) / (z.2 : ℝ) ≤ 2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s)) ∧
          (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) →
        ((#G : ℕ) : ℝ) ≤ 1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ) := by
      intro G hG
      have hbd := card_prim_slope_congruence_le (F := G) hd1 (t := (t : ℤ))
        (Y₂ := 2 * ((2 : ℝ) ^ s)) (by positivity)
        (a := -2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s)) (b := 2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s))
        (by
          have : 0 ≤ 2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s) := by positivity
          linarith [show -2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s) = -(2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s)) by ring])
        (fun z hz => (hG z hz).1)
        (fun z hz => (hG z hz).2.1)
        (fun z hz => (hG z hz).2.2.1)
        (fun z hz => (hG z hz).2.2.2)
      refine hbd.trans (le_of_eq ?_)
      field_simp [h2s_pos.ne', hd_pos.ne']; ring
    have hz_props : ∀ z ∈ F_all,
        IsPrim2 z ∧ ((2 : ℝ) ^ s ≤ |(z.2 : ℝ)| ∧ |(z.2 : ℝ)| ≤ 2 * ((2 : ℝ) ^ s)) ∧
        |(z.1 : ℝ)| ≤ 2 * (Z₁ : ℝ) ∧ (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2) := by
      intro z hz
      obtain ⟨hz_ys, hc⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_II, hy_lo, hy_hi⟩ := Finset.mem_filter.mp hz_ys
      obtain ⟨hz_p, _, hz_hi, _, _⟩ := mem_outerShell.mp (Finset.mem_filter.mp hz_II).1
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs z.2)
      simp only [Int.cast_abs, Int.cast_natCast] at h2
      have hylo_r : (2 : ℝ) ^ s ≤ |(z.2 : ℝ)| := by rw [h2]; exact_mod_cast hy_lo
      have hyhi_r : |(z.2 : ℝ)| ≤ 2 * ((2 : ℝ) ^ s) := by
        rw [h2]
        have hle1 : z.2.natAbs ≤ 2 ^ (s + 1) := hy_hi.le
        have hr : (z.2.natAbs : ℝ) ≤ ((2 ^ (s + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hle1
        push_cast at hr; rw [pow_succ'] at hr; exact hr
      have hx_le : |(z.1 : ℝ)| ≤ 2 * (Z₁ : ℝ) := by
        have hht : (height2 z : ℝ) ≤ 2 * (Z₁ : ℝ) := by exact_mod_cast hz_hi.le
        rw [← max_abs_intCast_eq_height2 z] at hht
        exact (le_max_left _ _).trans hht
      exact ⟨hz_p, ⟨hylo_r, hyhi_r⟩, hx_le, hc⟩
    have hFp := hhalf_G F_pos (fun z hz => by
      obtain ⟨hzF, hgt⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp, ⟨hylo, hyhi⟩, hxle, hc⟩ := hz_props z hzF
      have hy_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr hgt
      rw [abs_of_pos hy_pos] at hylo hyhi
      obtain ⟨hx1, hx2⟩ := abs_le.mp hxle
      refine ⟨hp, ⟨hy_pos, hyhi⟩, ⟨?_, ?_⟩, hc⟩
      · rw [div_le_div_iff₀ h2s_pos hy_pos]; nlinarith
      · rw [div_le_div_iff₀ hy_pos h2s_pos]; nlinarith)
    have hFn := hhalf_G F_neg_img (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hzF, hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp, ⟨hylo, hyhi⟩, hxle, hc⟩ := hz_props z hzF
      have hy_pos : (0 : ℝ) < ((-z.2 : ℤ) : ℝ) := Int.cast_pos.mpr (by omega)
      have hy_abs : |(z.2 : ℝ)| = ((-z.2 : ℤ) : ℝ) := by
        push_cast; exact abs_of_neg (Int.cast_lt_zero.mpr hlt)
      rw [hy_abs] at hylo hyhi
      have hx_neg : |((-z.1 : ℤ) : ℝ)| ≤ 2 * (Z₁ : ℝ) := by push_cast; simpa using hxle
      obtain ⟨hx1, hx2⟩ := abs_le.mp hx_neg
      have hp_neg : IsPrim2 (-z.1, -z.2) := by unfold IsPrim2 at hp ⊢; simpa using hp
      have hc_neg : (d : ℤ) ∣ (-z.1 - (t : ℤ) * (-z.2)) := by
        rw [show -z.1 - (t : ℤ) * (-z.2) = -(z.1 - (t : ℤ) * z.2) by ring]
        exact dvd_neg.mpr hc
      refine ⟨hp_neg, ⟨hy_pos, hyhi⟩, ⟨?_, ?_⟩, hc_neg⟩
      · dsimp; rw [div_le_div_iff₀ h2s_pos hy_pos]; nlinarith
      · dsimp; rw [div_le_div_iff₀ hy_pos h2s_pos]; nlinarith)
    have hF_r : ((#F_all : ℕ) : ℝ) ≤ ((#F_pos : ℕ) : ℝ) + ((#F_neg_img : ℕ) : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hF_card; push_cast at h; exact h
    calc ((#((outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
        = ((#F_all : ℕ) : ℝ) := rfl
      _ ≤ ((#F_pos : ℕ) : ℝ) + ((#F_neg_img : ℕ) : ℝ) := hF_r
      _ ≤ (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) +
          (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) := add_le_add hFp hFn
      _ = 2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ) := by ring
  calc ∑ t ∈ cubicRootsModFinset c d,
        ((#((outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
      ≤ ∑ _t ∈ cubicRootsModFinset c d, (2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) :=
        Finset.sum_le_sum ht_bd
    _ = (nuCubic c d : ℝ) * (2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_cubicRootsModFinset c hd1]

private def shellFibWt (ch : Bool) (c : CubicCoeffs) (B : ℝ) (Z₁ : ℕ) (z : ℤ × ℤ) : ℝ :=
  2 * B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) +
    66 * B / (Z₁ : ℝ) ^ 2

private lemma shellFibWt_nonneg (ch : Bool) (c : CubicCoeffs) {B : ℝ} (hB : 0 ≤ B)
    (Z₁ : ℕ) (z : ℤ × ℤ) : 0 ≤ shellFibWt ch c B Z₁ z := by
  unfold shellFibWt
  have := chamberKernelSlice_nonneg ch c ((z.1 : ℝ) / (z.2 : ℝ))
  positivity

/-- Part I (`|z.1 / z.2| ≤ 2 * coeffSum c`) dyadic outer shell bound. -/
private lemma sum_shellI_le {c : CubicCoeffs} (hc : NoRatRoot c)
    {C_slice C_sub_len C_ν1 C_νi : ℝ}
    (hCs_pos : 0 < C_slice) (hCsl_pos : 0 < C_sub_len)
    (hCν1_pos : 0 < C_ν1) (hCνi_pos : 0 < C_νi)
    (hslice_main : ∀ (ch : Bool) {u : ℝ}, realCubic c u 1 ≠ 0 →
      chamberKernelSlice ch c u ≤
        C_slice * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ))
    (hsub_int : ∀ {ε : ℝ}, 0 < ε →
      ∃ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
        a₁ ≤ b₁ ∧ b₁ - a₁ ≤ C_sub_len * ε ∧
        a₂ ≤ b₂ ∧ b₂ - a₂ ≤ C_sub_len * ε ∧
        a₃ ≤ b₃ ∧ b₃ - a₃ ≤ C_sub_len * ε ∧
        ∀ u : ℝ, |u| ≤ 2 * coeffSum c → |realCubic c u 1| ≤ ε →
          (a₁ ≤ u ∧ u ≤ b₁) ∨ (a₂ ≤ u ∧ u ≤ b₂) ∨ (a₃ ≤ u ∧ u ≤ b₃))
    (ch : Bool) {B : ℝ} (hB : 0 ≤ B) {Z₁ M_k : ℕ} (hZ₁ : 2 ≤ Z₁) (hMk : 1 ≤ M_k)
    (hMk_le_8K : (M_k : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3)
    {I_d : Finset ℕ} (hId_pos : ∀ d ∈ I_d, 1 ≤ d)
    {L_ab : ℝ} (hLab_pos : 0 ≤ L_ab)
    (hsum_Id_1 : (∑ d ∈ I_d, (nuCubic c d : ℝ)) ≤
      C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ))
    (hsum_Id_div : (∑ d ∈ I_d, (nuCubic c d : ℝ) / (d : ℝ)) ≤ C_νi * L_ab) :
    (∑ z ∈ outerShellI c Z₁ M_k,
      shellFibWt ch c B Z₁ z *
        (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
    2 * (2 * C_slice * ((2 * coeffSum c) ^ (1 / 3 : ℝ)) +
          66 * ((8 * coeffSum c) ^ (2 / 3 : ℝ))) *
        (18 * C_ν1 + 384 * (coeffSum c) ^ 3 * C_sub_len * C_νi) * B *
      ((M_k : ℝ) ^ (-1 / 6 : ℝ) + ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) := by
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  have hK_pos : 0 < coeffSum c := coeffSum_pos c
  have hZ₁_pos : (0 : ℝ) < (Z₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMk_pos : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hMk
  let shellI : Finset (ℤ × ℤ) := outerShellI c Z₁ M_k
  let C_wt1 : ℝ := 2 * C_slice * ((2 * coeffSum c) ^ (1 / 3 : ℝ)) +
    66 * ((8 * coeffSum c) ^ (2 / 3 : ℝ))
  have hwt1_pos : 0 < C_wt1 := by dsimp [C_wt1]; positivity
  have hwtI : ∀ z ∈ shellI, shellFibWt ch c B Z₁ z ≤ C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ) := by
    intro z hz
    obtain ⟨hz_sh, hu_le⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz_p, hz_lo, _, hz_Mlo, _⟩ := mem_outerShell.mp hz_sh
    have hz_nz := prim_coords_ne_zero_of_two_le hz_p (hZ₁.trans hz_lo)
    have hz2_ne : (z.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz_nz.2
    have hy_pos : 0 < |(z.2 : ℝ)| := abs_pos.mpr hz2_ne
    have hhom : |realCubic c (z.1 : ℝ) (z.2 : ℝ)| =
        |(z.2 : ℝ)| ^ 3 * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| := by
      have h1 : realCubic c (z.1 : ℝ) (z.2 : ℝ) =
          (z.2 : ℝ) ^ 3 * realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 := by
        unfold realCubic; field_simp [hz2_ne]
      rw [h1, abs_mul, abs_pow]
    have hfu_ne : realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 ≠ 0 := by
      intro h0; rw [h0, abs_zero, mul_zero] at hhom
      have h1 := one_le_abs_realCubic_of_noRatRoot hc hz_p
      linarith
    have hfc_ge_Mk : (M_k : ℝ) ≤ |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by
      have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
        unfold evalCubic realCubic; push_cast; ring
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
      simp only [Int.cast_abs, Int.cast_natCast] at h2
      rw [← h1, h2]; exact Nat.cast_le.mpr hz_Mlo
    have hmax_u : max |(z.1 : ℝ) / (z.2 : ℝ)| 1 ≤ 2 * coeffSum c := max_le hu_le (by linarith)
    have hks := hslice_main ch hfu_ne
    have hscale : (1 / (z.2 : ℝ) ^ 2) * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ^ (-2 / 3 : ℝ) =
        |realCubic c (z.1 : ℝ) (z.2 : ℝ)| ^ (-2 / 3 : ℝ) := by
      have h1 : (|(z.2 : ℝ)| ^ 3) ^ (-2 / 3 : ℝ) = 1 / (z.2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast |(z.2 : ℝ)| 3, ← Real.rpow_mul hy_pos.le,
          show ((3 : ℕ) : ℝ) * (-2 / 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hy_pos.le, Real.rpow_natCast, sq_abs, one_div]
      rw [hhom, Real.mul_rpow (pow_nonneg hy_pos.le 3) (abs_nonneg _), h1]
    have hfc_rpow : |realCubic c (z.1 : ℝ) (z.2 : ℝ)| ^ (-2 / 3 : ℝ) ≤
        (M_k : ℝ) ^ (-2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hMk_pos hfc_ge_Mk (by norm_num)
    have hterm1 : (1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)) ≤
        C_slice * ((2 * coeffSum c) ^ (1 / 3 : ℝ)) * (M_k : ℝ) ^ (-2 / 3 : ℝ) := by
      calc (1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))
          ≤ (1 / (z.2 : ℝ) ^ 2) * (C_slice * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ^ (-2 / 3 : ℝ) *
              (max |(z.1 : ℝ) / (z.2 : ℝ)| 1) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hks (by positivity)
        _ = C_slice * (max |(z.1 : ℝ) / (z.2 : ℝ)| 1) ^ (1 / 3 : ℝ) *
              ((1 / (z.2 : ℝ) ^ 2) * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ^ (-2 / 3 : ℝ)) := by ring
        _ = C_slice * (max |(z.1 : ℝ) / (z.2 : ℝ)| 1) ^ (1 / 3 : ℝ) *
              |realCubic c (z.1 : ℝ) (z.2 : ℝ)| ^ (-2 / 3 : ℝ) := by rw [hscale]
        _ ≤ C_slice * ((2 * coeffSum c) ^ (1 / 3 : ℝ)) * (M_k : ℝ) ^ (-2 / 3 : ℝ) := by
            have hm1 : (max |(z.1 : ℝ) / (z.2 : ℝ)| 1) ^ (1 / 3 : ℝ) ≤
                (2 * coeffSum c) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hmax_u (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hm1 hCs_pos.le) hfc_rpow
              (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    have hZ_inv2 : 1 / (Z₁ : ℝ) ^ 2 ≤
        ((8 * coeffSum c) ^ (2 / 3 : ℝ)) * (M_k : ℝ) ^ (-2 / 3 : ℝ) := by
      have hr1 : (M_k : ℝ) ^ (2 / 3 : ℝ) ≤ ((8 * coeffSum c) ^ (2 / 3 : ℝ)) * (Z₁ : ℝ) ^ 2 := by
        have h := Real.rpow_le_rpow hMk_pos.le hMk_le_8K (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by positivity) (pow_nonneg hZ₁_pos.le 3),
          ← Real.rpow_natCast (Z₁ : ℝ) 3, ← Real.rpow_mul hZ₁_pos.le,
          show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        exact h
      have hpos_m23 : 0 < (M_k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hMk_pos _
      rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hMk_pos.le,
        ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hZ₁_pos) hpos_m23, one_mul]
      exact hr1
    unfold shellFibWt
    calc 2 * B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) +
            66 * B / (Z₁ : ℝ) ^ 2
        = 2 * B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) +
            66 * B * (1 / (Z₁ : ℝ) ^ 2) := by ring
      _ ≤ 2 * B * (C_slice * ((2 * coeffSum c) ^ (1 / 3 : ℝ)) * (M_k : ℝ) ^ (-2 / 3 : ℝ)) +
            66 * B * (((8 * coeffSum c) ^ (2 / 3 : ℝ)) * (M_k : ℝ) ^ (-2 / 3 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity))
            (mul_le_mul_of_nonneg_left hZ_inv2 (by positivity))
      _ = C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ) := by dsimp [C_wt1]; ring
  set ε_k : ℝ := 16 * (coeffSum c) ^ 3 * (M_k : ℝ) / (Z₁ : ℝ) ^ 3
  have hε_pos : 0 < ε_k := by dsimp [ε_k]; positivity
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃,
    hab₁, hlen₁, hab₂, hlen₂, hab₃, hlen₃, hcov3⟩ := hsub_int hε_pos
  have hd_shellI : ∀ d ∈ I_d,
      ((#(shellI.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) ≤
        (nuCubic c d : ℝ) *
          (6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) := by
    intro d hd
    have hd1 : 1 ≤ d := hId_pos d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hpart := card_filter_dvd_evalCubic_eq_sum c hd1 (S := shellI)
      (fun _ hz => (mem_outerShell.mp (Finset.mem_filter.mp hz).1).1)
    rw [hpart, Nat.cast_sum]
    have ht_bd : ∀ t ∈ cubicRootsModFinset c d,
        ((#(shellI.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) ≤
          6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)) := by
      intro t _
      let F_all : Finset (ℤ × ℤ) := shellI.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))
      let F_pos : Finset (ℤ × ℤ) := F_all.filter (fun z => 0 < z.2)
      let F_neg : Finset (ℤ × ℤ) := F_all.filter (fun z => z.2 < 0)
      have hF_cov : F_all ⊆ F_pos ∪ F_neg := by
        intro z hz
        have hsh := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        obtain ⟨hz_p, hz_lo, _, _, _⟩ := mem_outerShell.mp hsh
        have hz2_ne := (prim_coords_ne_zero_of_two_le hz_p (hZ₁.trans hz_lo)).2
        simp only [Finset.mem_union, Finset.mem_filter, F_pos, F_neg]
        rcases lt_or_gt_of_ne hz2_ne with hlt | hgt
        · exact Or.inr ⟨hz, hlt⟩
        · exact Or.inl ⟨hz, hgt⟩
      let F_neg_img : Finset (ℤ × ℤ) := F_neg.image (fun z => (-z.1, -z.2))
      have hneg_card : #F_neg = #F_neg_img :=
        (Finset.card_image_of_injective F_neg fun z₁ z₂ h => by
          have h1 : -z₁.1 = -z₂.1 := (Prod.mk.inj h).1
          have h2 : -z₁.2 = -z₂.2 := (Prod.mk.inj h).2
          ext <;> omega).symm
      have hG_bd : ∀ G : Finset (ℤ × ℤ),
          (∀ z ∈ G, IsPrim2 z ∧ (0 < (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * (Z₁ : ℝ)) ∧
            |(z.1 : ℝ) / (z.2 : ℝ)| ≤ 2 * coeffSum c ∧
            |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ≤ ε_k ∧
            (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) →
          ((#G : ℕ) : ℝ) ≤
            3 + 192 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)) := by
        intro G hG
        let G₁ : Finset (ℤ × ℤ) := G.filter (fun z => a₁ ≤ (z.1 : ℝ) / (z.2 : ℝ) ∧ (z.1 : ℝ) / (z.2 : ℝ) ≤ b₁)
        let G₂ : Finset (ℤ × ℤ) := G.filter (fun z => a₂ ≤ (z.1 : ℝ) / (z.2 : ℝ) ∧ (z.1 : ℝ) / (z.2 : ℝ) ≤ b₂)
        let G₃ : Finset (ℤ × ℤ) := G.filter (fun z => a₃ ≤ (z.1 : ℝ) / (z.2 : ℝ) ∧ (z.1 : ℝ) / (z.2 : ℝ) ≤ b₃)
        have hG_cov : G ⊆ (G₁ ∪ G₂) ∪ G₃ := by
          intro z hz
          obtain ⟨_, _, hu2K, hfu_le, _⟩ := hG z hz
          simp only [Finset.mem_union, Finset.mem_filter, G₁, G₂, G₃]
          rcases hcov3 ((z.1 : ℝ) / (z.2 : ℝ)) hu2K hfu_le with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hz, h1⟩)
          · exact Or.inl (Or.inr ⟨hz, h2⟩)
          · exact Or.inr ⟨hz, h3⟩
        have hY2_pos : 0 < 2 * (Z₁ : ℝ) := by positivity
        have hb1 := card_prim_slope_congruence_le (F := G₁) hd1 (t := (t : ℤ)) hY2_pos hab₁
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).1)
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).2.1)
          (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).2.2.2.2)
        have hb2 := card_prim_slope_congruence_le (F := G₂) hd1 (t := (t : ℤ)) hY2_pos hab₂
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).1)
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).2.1)
          (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).2.2.2.2)
        have hb3 := card_prim_slope_congruence_le (F := G₃) hd1 (t := (t : ℤ)) hY2_pos hab₃
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).1)
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).2.1)
          (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun z hz => (hG z (Finset.mem_filter.mp hz).1).2.2.2.2)
        have hcard_G : #G ≤ #G₁ + #G₂ + #G₃ := by
          have hc1 := Finset.card_le_card hG_cov
          have hc2 : #((G₁ ∪ G₂) ∪ G₃) ≤ #G₁ + #G₂ + #G₃ :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          omega
        have hcard_Gr : ((#G : ℕ) : ℝ) ≤ ((#G₁ : ℕ) : ℝ) + ((#G₂ : ℕ) : ℝ) + ((#G₃ : ℕ) : ℝ) := by
          have h := Nat.cast_le (α := ℝ).mpr hcard_G; push_cast at h; exact h
        have hpiece : ∀ {a_i b_i : ℝ}, b_i - a_i ≤ C_sub_len * ε_k →
            1 + (b_i - a_i) * (2 * (Z₁ : ℝ)) ^ 2 / (d : ℝ) ≤
              1 + 64 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)) := by
          intro a_i b_i hlen_i
          have h1 : (b_i - a_i) * (2 * (Z₁ : ℝ)) ^ 2 / (d : ℝ) ≤
              (C_sub_len * ε_k) * (2 * (Z₁ : ℝ)) ^ 2 / (d : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlen_i (sq_nonneg _)) hd_pos.le
          have h2 : (C_sub_len * ε_k) * (2 * (Z₁ : ℝ)) ^ 2 / (d : ℝ) =
              64 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)) := by
            dsimp [ε_k]; field_simp [hZ₁_pos.ne', hd_pos.ne']; ring
          linarith
        calc ((#G : ℕ) : ℝ) ≤ ((#G₁ : ℕ) : ℝ) + ((#G₂ : ℕ) : ℝ) + ((#G₃ : ℕ) : ℝ) := hcard_Gr
          _ ≤ (1 + 64 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) +
              (1 + 64 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) +
              (1 + 64 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) :=
            add_le_add (add_le_add (hb1.trans (hpiece hlen₁)) (hb2.trans (hpiece hlen₂)))
              (hb3.trans (hpiece hlen₃))
          _ = 3 + 192 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)) := by ring
      have hz_props : ∀ z ∈ F_all,
          IsPrim2 z ∧ |(z.2 : ℝ)| ≤ 2 * (Z₁ : ℝ) ∧
          |(z.1 : ℝ) / (z.2 : ℝ)| ≤ 2 * coeffSum c ∧
          |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ≤ ε_k ∧
          (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2) := by
        intro z hz
        obtain ⟨hz_shI, hcong⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz_sh, hu2K⟩ := Finset.mem_filter.mp hz_shI
        obtain ⟨hz_p, hz_lo, hz_hi, _, hz_Mhi⟩ := mem_outerShell.mp hz_sh
        have hz2_ne : (z.2 : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (prim_coords_ne_zero_of_two_le hz_p (hZ₁.trans hz_lo)).2
        have hy_pos : 0 < |(z.2 : ℝ)| := abs_pos.mpr hz2_ne
        have hy_le : |(z.2 : ℝ)| ≤ 2 * (Z₁ : ℝ) := by
          have hht : (height2 z : ℝ) ≤ 2 * (Z₁ : ℝ) := by exact_mod_cast hz_hi.le
          rw [← max_abs_intCast_eq_height2 z] at hht
          exact (le_max_right _ _).trans hht
        have hy_lb : (Z₁ : ℝ) / (2 * coeffSum c) ≤ |(z.2 : ℝ)| := by
          have hx_le : |(z.1 : ℝ)| ≤ 2 * coeffSum c * |(z.2 : ℝ)| := by
            rw [abs_div] at hu2K; exact (div_le_iff₀ hy_pos).mp hu2K
          have hht_ge : (Z₁ : ℝ) ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
            rw [max_abs_intCast_eq_height2 z]; exact Nat.cast_le.mpr hz_lo
          have hmax_le : max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ 2 * coeffSum c * |(z.2 : ℝ)| :=
            max_le hx_le (by nlinarith)
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hhom : |realCubic c (z.1 : ℝ) (z.2 : ℝ)| =
            |(z.2 : ℝ)| ^ 3 * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| := by
          have h1 : realCubic c (z.1 : ℝ) (z.2 : ℝ) =
              (z.2 : ℝ) ^ 3 * realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 := by
            unfold realCubic; field_simp [hz2_ne]
          rw [h1, abs_mul, abs_pow]
        have hfc_le : |realCubic c (z.1 : ℝ) (z.2 : ℝ)| ≤ 2 * (M_k : ℝ) := by
          have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
            unfold evalCubic realCubic; push_cast; ring
          have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
          simp only [Int.cast_abs, Int.cast_natCast] at h2
          rw [← h1, h2]
          have : (evalCubic c z.1 z.2).natAbs ≤ 2 * M_k := hz_Mhi.le
          exact_mod_cast this
        have hfu_le : |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ≤ ε_k := by
          rw [hhom] at hfc_le
          have hy3_lb : ((Z₁ : ℝ) / (2 * coeffSum c)) ^ 3 ≤ |(z.2 : ℝ)| ^ 3 :=
            pow_le_pow_left₀ (by positivity) hy_lb 3
          have hmul_le : ((Z₁ : ℝ) / (2 * coeffSum c)) ^ 3 *
              |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ≤ 2 * (M_k : ℝ) :=
            (mul_le_mul_of_nonneg_right hy3_lb (abs_nonneg _)).trans hfc_le
          dsimp [ε_k]
          rw [le_div_iff₀ (pow_pos hZ₁_pos 3)]
          have hpos_8K3 : 0 < 8 * (coeffSum c) ^ 3 := by positivity
          have hmul_8K := mul_le_mul_of_nonneg_left hmul_le hpos_8K3.le
          have hsimp_l : 8 * (coeffSum c) ^ 3 * (((Z₁ : ℝ) / (2 * coeffSum c)) ^ 3 *
              |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1|) =
              |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| * (Z₁ : ℝ) ^ 3 := by
            field_simp [hK_pos.ne']; ring
          rw [hsimp_l] at hmul_8K
          linarith
        exact ⟨hz_p, hy_le, hu2K, hfu_le, hcong⟩
      have hFp := hG_bd F_pos (fun z hz => by
        obtain ⟨hzF, hgt⟩ := Finset.mem_filter.mp hz
        obtain ⟨hp, hyle, hu2K, hfu, hc⟩ := hz_props z hzF
        have hy_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr hgt
        exact ⟨hp, ⟨hy_pos, (le_abs_self _).trans hyle⟩, hu2K, hfu, hc⟩)
      have hFn := hG_bd F_neg_img (fun w hw => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hzF, hlt⟩ := Finset.mem_filter.mp hz
        obtain ⟨hp, hyle, hu2K, hfu, hc⟩ := hz_props z hzF
        have hy_pos : (0 : ℝ) < ((-z.2 : ℤ) : ℝ) := Int.cast_pos.mpr (by omega)
        have hsl_eq : ((-z.1 : ℤ) : ℝ) / ((-z.2 : ℤ) : ℝ) = (z.1 : ℝ) / (z.2 : ℝ) := by
          push_cast; rw [neg_div_neg_eq]
        have hp_neg : IsPrim2 (-z.1, -z.2) := by unfold IsPrim2 at hp ⊢; simpa using hp
        have hc_neg : (d : ℤ) ∣ (-z.1 - (t : ℤ) * (-z.2)) := by
          rw [show -z.1 - (t : ℤ) * (-z.2) = -(z.1 - (t : ℤ) * z.2) by ring]
          exact dvd_neg.mpr hc
        refine ⟨hp_neg, ⟨hy_pos, ?_⟩, ?_, ?_, hc_neg⟩
        · push_cast; simpa [abs_of_neg (Int.cast_lt_zero.mpr hlt)] using hyle
        · dsimp; rwa [hsl_eq]
        · dsimp; rwa [hsl_eq])
      have hall_le : #F_all ≤ #F_pos + #F_neg_img := by
        rw [← hneg_card]
        exact (Finset.card_le_card hF_cov).trans (Finset.card_union_le _ _)
      have hall_r : ((#F_all : ℕ) : ℝ) ≤ ((#F_pos : ℕ) : ℝ) + ((#F_neg_img : ℕ) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hall_le; push_cast at h; exact h
      calc ((#(shellI.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
          = ((#F_all : ℕ) : ℝ) := rfl
        _ ≤ ((#F_pos : ℕ) : ℝ) + ((#F_neg_img : ℕ) : ℝ) := hall_r
        _ ≤ (3 + 192 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) +
            (3 + 192 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) :=
          add_le_add hFp hFn
        _ = 6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)) := by ring
    calc ∑ t ∈ cubicRootsModFinset c d,
          ((#(shellI.filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
        ≤ ∑ _t ∈ cubicRootsModFinset c d,
            (6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) :=
          Finset.sum_le_sum ht_bd
      _ = (nuCubic c d : ℝ) *
            (6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_cubicRootsModFinset c hd1]
  calc (∑ z ∈ shellI, shellFibWt ch c B Z₁ z *
          (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0))
      ≤ ∑ z ∈ shellI, (C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ)) *
          (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hwtI z hz)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    _ = (C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ)) *
          (∑ d ∈ I_d, ((#(shellI.filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ)) *
          (∑ d ∈ I_d, (nuCubic c d : ℝ) *
            (6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd_shellI) (by positivity)
    _ = (C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ)) *
          (6 * (∑ d ∈ I_d, (nuCubic c d : ℝ)) +
            (384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / (Z₁ : ℝ)) *
              (∑ d ∈ I_d, (nuCubic c d : ℝ) / (d : ℝ))) := by
        congr 1
        simp_rw [show ∀ d : ℕ, (nuCubic c d : ℝ) *
            (6 + 384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / ((Z₁ : ℝ) * (d : ℝ))) =
          6 * (nuCubic c d : ℝ) +
            (384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / (Z₁ : ℝ)) *
              ((nuCubic c d : ℝ) / (d : ℝ)) from fun _ => by ring]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ)) *
          (6 * (C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ)) +
            (384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / (Z₁ : ℝ)) * (C_νi * L_ab)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hsum_Id_1 (by norm_num))
          (mul_le_mul_of_nonneg_left hsum_Id_div (by positivity))) (by positivity)
    _ ≤ 2 * C_wt1 * (18 * C_ν1 + 384 * (coeffSum c) ^ 3 * C_sub_len * C_νi) * B *
          ((M_k : ℝ) ^ (-1 / 6 : ℝ) + ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) := by
        have h2_sqrt_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
          have hp : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hp
        have hm_16 : (M_k : ℝ) ^ (-2 / 3 : ℝ) * (M_k : ℝ) ^ (1 / 2 : ℝ) =
            (M_k : ℝ) ^ (-1 / 6 : ℝ) := by
          rw [← Real.rpow_add hMk_pos]; norm_num
        have hm_13 : (M_k : ℝ) ^ (-2 / 3 : ℝ) * (M_k : ℝ) = (M_k : ℝ) ^ (1 / 3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (M_k : ℝ),
            show ((M_k : ℝ) ^ (1 : ℝ)) ^ (-2 / 3 : ℝ) = (M_k : ℝ) ^ (-2 / 3 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hMk_pos]
          norm_num
        have hexpand : (C_wt1 * B * (M_k : ℝ) ^ (-2 / 3 : ℝ)) *
            (6 * (C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ)) +
              (384 * (coeffSum c) ^ 3 * C_sub_len * (M_k : ℝ) / (Z₁ : ℝ)) * (C_νi * L_ab)) =
            C_wt1 * B * (6 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * C_ν1 *
              ((M_k : ℝ) ^ (-2 / 3 : ℝ) * (M_k : ℝ) ^ (1 / 2 : ℝ)) +
              384 * (coeffSum c) ^ 3 * C_sub_len * C_νi *
                (((M_k : ℝ) ^ (-2 / 3 : ℝ) * (M_k : ℝ)) / (Z₁ : ℝ)) * L_ab) := by ring
        rw [hexpand, hm_16, hm_13]
        have hnn1 : 0 ≤ C_wt1 * B * (M_k : ℝ) ^ (-1 / 6 : ℝ) := by positivity
        have hnn2 : 0 ≤ C_wt1 * B * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) := by positivity
        have hA : 0 ≤ 18 * C_ν1 := by positivity
        have hB_c : 0 ≤ 384 * (coeffSum c) ^ 3 * C_sub_len * C_νi := by positivity
        nlinarith [mul_nonneg hCν1_pos.le hnn1, mul_nonneg hB_c hnn2,
          mul_nonneg hA hnn2, mul_nonneg hB_c hnn1]

/-- Part II (`2 * coeffSum c < |z.1 / z.2|`) dyadic outer shell bound. -/
private lemma sum_shellII_le {c : CubicCoeffs}
    {C_slice C_ν1 C_νi : ℝ}
    (hCs_pos : 0 < C_slice) (hCν1_pos : 0 < C_ν1) (hCνi_pos : 0 < C_νi)
    (hslice_tail : ∀ (ch : Bool) {u : ℝ}, 2 * coeffSum c < |u| →
      chamberKernelSlice ch c u ≤ C_slice * |u| ^ (-5 / 3 : ℝ))
    (ch : Bool) {B : ℝ} (hB : 0 ≤ B) {Z₁ M_k : ℕ} (hZ₁ : 2 ≤ Z₁) (hMk : 1 ≤ M_k)
    (hMk_le_8K : (M_k : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3)
    {I_d : Finset ℕ} (hId_pos : ∀ d ∈ I_d, 1 ≤ d)
    {L_ab : ℝ} (hLab_pos : 0 ≤ L_ab)
    (hsum_Id_1 : (∑ d ∈ I_d, (nuCubic c d : ℝ)) ≤
      C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ))
    (hsum_Id_div : (∑ d ∈ I_d, (nuCubic c d : ℝ) / (d : ℝ)) ≤ C_νi * L_ab) :
    let r23 : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
    let r13 : ℝ := (2 : ℝ) ^ (-1 / 3 : ℝ)
    (∑ z ∈ outerShellII c Z₁ M_k,
      shellFibWt ch c B Z₁ z *
        (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
    4 * (2 * C_slice + 132) *
        (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (1 / (1 - r13)) +
          32 * C_νi * (4 * r23 / (r23 - 1))) * B *
      ((if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
        ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) := by
  intro r23 r13
  have hK_pos : 0 < coeffSum c := coeffSum_pos c
  have hZ₁_pos : (0 : ℝ) < (Z₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMk_pos : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hMk
  have hr23_gt1 : 1 < r23 := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr13_lt1 : r13 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr13_nn : 0 ≤ r13 := Real.rpow_nonneg (by norm_num) _
  let C_wt2 : ℝ := 2 * C_slice + 132
  let C_geom1 : ℝ := 1 / (1 - r13)
  let C_geom2 : ℝ := 4 * r23 / (r23 - 1)
  have hwt2_pos : 0 < C_wt2 := by dsimp [C_wt2]; positivity
  have hg1_pos : 0 < C_geom1 := div_pos (by norm_num) (by linarith)
  have hg2_pos : 0 < C_geom2 := div_pos (by linarith) (by linarith)
  by_cases hempII : outerShellII c Z₁ M_k = ∅
  · rw [hempII, Finset.sum_empty]
    have hite_nn : 0 ≤ (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) := by
      split_ifs <;> positivity
    positivity
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempII
    obtain ⟨hw₀_sh, hw₀_gt⟩ := Finset.mem_filter.mp hw₀
    obtain ⟨hw₀_p, hw₀_lo, _, _, hw₀_Mhi⟩ := mem_outerShell.mp hw₀_sh
    have hw₀_nz := prim_coords_ne_zero_of_two_le hw₀_p (hZ₁.trans hw₀_lo)
    have hhalf := (abs_realCubic_ge_half_of_gt_two_coeffSum c hw₀_nz.2 hw₀_gt).1
    have hMk_gt_quarter : (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) := by
      have h1 : (Z₁ : ℝ) ^ 3 / 2 ≤ (height2 w₀ : ℝ) ^ 3 / 2 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hZ₁_pos.le (Nat.cast_le.mpr hw₀_lo) 3) (by norm_num)
      have h2 : |realCubic c (w₀.1 : ℝ) (w₀.2 : ℝ)| < 2 * (M_k : ℝ) := by
        have hc1 : (evalCubic c w₀.1 w₀.2 : ℝ) = realCubic c (w₀.1 : ℝ) (w₀.2 : ℝ) := by
          unfold evalCubic realCubic; push_cast; ring
        have hc2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c w₀.1 w₀.2))
        simp only [Int.cast_abs, Int.cast_natCast] at hc2
        rw [← hc1, hc2]; exact_mod_cast hw₀_Mhi
      linarith
    have hite_eq : (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) =
        (Z₁ : ℝ) ^ (-1 / 6 : ℝ) := ite_eq_left_iff.mpr (fun h => False.elim (h hMk_gt_quarter))
    rw [hite_eq]
    have hMk13_lb : (1 / 2 : ℝ) ≤ (M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ) := by
      rw [le_div_iff₀ hZ₁_pos]
      have hpow3 : ((1 / 2 : ℝ) * (Z₁ : ℝ)) ^ 3 ≤ ((M_k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        have hcube : ((M_k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (M_k : ℝ) := by
          rw [← Real.rpow_natCast ((M_k : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hMk_pos.le]
          norm_num
        rw [hcube]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow3
    set S_max : ℕ := Nat.log 2 (2 * Z₁)
    have hy_cov : outerShellII c Z₁ M_k ⊆ (Finset.range (S_max + 1)).biUnion (outerYSlab c Z₁ M_k) := by
      intro z hz
      obtain ⟨hz_sh, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_p, hz_lo, hz_hi, _, _⟩ := mem_outerShell.mp hz_sh
      have hz2_ne := (prim_coords_ne_zero_of_two_le hz_p (hZ₁.trans hz_lo)).2
      have hy_pos : 1 ≤ z.2.natAbs := Int.natAbs_pos.mpr hz2_ne
      have hy_le : z.2.natAbs ≤ 2 * Z₁ := (le_max_right _ _).trans hz_hi.le
      set s : ℕ := Nat.log 2 z.2.natAbs
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.log_mono_right hy_le)),
        Finset.mem_filter.mpr ⟨hz, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
    have hySlab_bd : ∀ s ∈ Finset.range (S_max + 1),
        (∑ z ∈ outerYSlab c Z₁ M_k s, shellFibWt ch c B Z₁ z *
          (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
        C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
          (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
            32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * C_νi * L_ab) := by
      intro s hs
      have hs_le : s ≤ S_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h2s_le_2Z : (2 : ℝ) ^ s ≤ 2 * (Z₁ : ℝ) := by
        have h1 : 2 ^ s ≤ 2 ^ S_max := Nat.pow_le_pow_right (by norm_num) hs_le
        have h2 : 2 ^ S_max ≤ 2 * Z₁ := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast (h1.trans h2)
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have hwtII : ∀ z ∈ outerYSlab c Z₁ M_k s,
          shellFibWt ch c B Z₁ z ≤
            C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
        intro z hz
        obtain ⟨hz_II, hy_lo, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz_sh, hu_gt⟩ := Finset.mem_filter.mp hz_II
        obtain ⟨hz_p, hz_lo, _, _, _⟩ := mem_outerShell.mp hz_sh
        have hz_nz := prim_coords_ne_zero_of_two_le hz_p (hZ₁.trans hz_lo)
        have hx_eq_ht := (abs_realCubic_ge_half_of_gt_two_coeffSum c hz_nz.2 hu_gt).2
        have hx_ge_Z : (Z₁ : ℝ) ≤ |(z.1 : ℝ)| := by
          rw [hx_eq_ht]; exact Nat.cast_le.mpr hz_lo
        have hy_ge_2s : (2 : ℝ) ^ s ≤ |(z.2 : ℝ)| := by
          have h1 : ((2 ^ s : ℕ) : ℝ) ≤ (z.2.natAbs : ℝ) := Nat.cast_le.mpr hy_lo
          have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs z.2)
          simp only [Int.cast_abs, Int.cast_natCast] at h2
          push_cast at h1; rwa [← h2] at h1
        have hy_pos : 0 < |(z.2 : ℝ)| := h2s_pos.trans_le hy_ge_2s
        have htail := hslice_tail ch hu_gt
        have hks_bd : (1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)) ≤
            C_slice * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
          have hid : (1 / (z.2 : ℝ) ^ 2) * (|(z.1 : ℝ) / (z.2 : ℝ)| ^ (-5 / 3 : ℝ)) =
              |(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (-1 / 3 : ℝ) := by
            rw [abs_div, Real.div_rpow (abs_nonneg _) hy_pos.le,
              show (-5 / 3 : ℝ) = -(5 / 3 : ℝ) by norm_num,
              Real.rpow_neg hy_pos.le, div_inv_eq_mul,
              show (-(5 / 3 : ℝ)) = (-5 / 3 : ℝ) by norm_num]
            have hsq : 1 / (z.2 : ℝ) ^ 2 = |(z.2 : ℝ)| ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy_pos.le,
                Real.rpow_natCast, sq_abs, one_div]
            rw [hsq]
            calc |(z.2 : ℝ)| ^ (-2 : ℝ) * (|(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (5 / 3 : ℝ))
                = |(z.1 : ℝ)| ^ (-5 / 3 : ℝ) *
                    (|(z.2 : ℝ)| ^ (-2 : ℝ) * |(z.2 : ℝ)| ^ (5 / 3 : ℝ)) := by ring
              _ = |(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (-1 / 3 : ℝ) := by
                  rw [← Real.rpow_add hy_pos]; norm_num
          calc (1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))
              ≤ (1 / (z.2 : ℝ) ^ 2) * (C_slice * |(z.1 : ℝ) / (z.2 : ℝ)| ^ (-5 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left htail (by positivity)
            _ = C_slice * (|(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (-1 / 3 : ℝ)) := by
                rw [← mul_assoc, mul_comm (1 / (z.2 : ℝ) ^ 2) C_slice, mul_assoc, hid]
            _ ≤ C_slice * ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul
                  (Real.rpow_le_rpow_of_nonpos hZ₁_pos hx_ge_Z (by norm_num))
                  (Real.rpow_le_rpow_of_nonpos h2s_pos hy_ge_2s (by norm_num))
                  (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg hZ₁_pos.le _)) hCs_pos.le
            _ = C_slice * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by ring
        have hZ_inv2_2s : 1 / (Z₁ : ℝ) ^ 2 ≤
            2 * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
          have h2s_inv : ((2 : ℝ) ^ (-1 / 3 : ℝ)) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) ≤
              ((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ) := by
            have := Real.rpow_le_rpow_of_nonpos h2s_pos h2s_le_2Z (by norm_num : (-1 / 3 : ℝ) ≤ 0)
            rwa [Real.mul_rpow (by norm_num) hZ₁_pos.le] at this
          have h2_ge_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) := by
            have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hinv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
            linarith
          calc 1 / (Z₁ : ℝ) ^ 2 = (Z₁ : ℝ) ^ (-2 : ℝ) := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hZ₁_pos.le,
                  Real.rpow_natCast, one_div]
            _ = (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) := by
                rw [← Real.rpow_add hZ₁_pos]; norm_num
            _ ≤ (Z₁ : ℝ) ^ (-5 / 3 : ℝ) *
                  (2 * ((2 : ℝ) ^ (-1 / 3 : ℝ) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hZ₁_pos.le _)
                nlinarith [Real.rpow_nonneg hZ₁_pos.le (-1 / 3 : ℝ)]
            _ ≤ (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (2 * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h2s_inv (by norm_num))
                  (Real.rpow_nonneg hZ₁_pos.le _)
            _ = 2 * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by ring
        unfold shellFibWt
        calc 2 * B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) +
                66 * B / (Z₁ : ℝ) ^ 2
            = 2 * B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) +
                66 * B * (1 / (Z₁ : ℝ) ^ 2) := by ring
          _ ≤ 2 * B * (C_slice * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) +
                66 * B * (2 * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) :=
              add_le_add (mul_le_mul_of_nonneg_left hks_bd (by positivity))
                (mul_le_mul_of_nonneg_left hZ_inv2_2s (by positivity))
          _ = C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
              dsimp [C_wt2]; ring
      have hd_ySlab : ∀ d ∈ I_d,
          ((#((outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) ≤
            (nuCubic c d : ℝ) * (2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) :=
        fun d hd => card_outerYSlab_dvd_le c (hId_pos d hd)
      have hId_1Z : (∑ d ∈ I_d, (nuCubic c d : ℝ)) ≤
          C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by
        have h16 : ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ) ≤
            ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) hMk_pos.le]
          have hle := Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hMk_le_8K (by norm_num : (0 : ℝ) ≤ 2))
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [show 2 * (8 * coeffSum c * (Z₁ : ℝ) ^ 3) =
              (16 * coeffSum c) * (Z₁ : ℝ) ^ 3 by ring,
            Real.mul_rpow (by positivity) (pow_nonneg hZ₁_pos.le 3),
            ← Real.rpow_natCast (Z₁ : ℝ) 3, ← Real.rpow_mul hZ₁_pos.le] at hle
          norm_num at hle; exact hle
        exact hsum_Id_1.trans (by
          calc C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ)
              = C_ν1 * (((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ ≤ C_ν1 * (((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left h16 hCν1_pos.le
            _ = C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by ring)
      calc (∑ z ∈ outerYSlab c Z₁ M_k s, shellFibWt ch c B Z₁ z *
              (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0))
          ≤ ∑ z ∈ outerYSlab c Z₁ M_k s,
              (C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) *
              (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hwtII z hz)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        _ = (C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) *
              (∑ d ∈ I_d, ((#((outerYSlab c Z₁ M_k s).filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) *
              (∑ d ∈ I_d, (nuCubic c d : ℝ) * (2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd_ySlab) (by positivity)
        _ = (C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) *
              (2 * (∑ d ∈ I_d, (nuCubic c d : ℝ)) +
                32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * (∑ d ∈ I_d, (nuCubic c d : ℝ) / (d : ℝ))) := by
            congr 1
            simp_rw [show ∀ d : ℕ, (nuCubic c d : ℝ) * (2 + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) =
              2 * (nuCubic c d : ℝ) + 32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * ((nuCubic c d : ℝ) / (d : ℝ))
              from fun _ => by ring]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) *
              (2 * (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) +
                32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * (C_νi * L_ab)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hId_1Z (by norm_num))
              (mul_le_mul_of_nonneg_left hsum_Id_div (by positivity))) (by positivity)
        _ = C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
              (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
                32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * C_νi * L_ab) := by ring
    have hgeom_s1 : (∑ s ∈ Finset.range (S_max + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) ≤ C_geom1 := by
      have heq_r : ∀ s : ℕ, (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) = r13 ^ s := fun s => by
        dsimp [r13]
        rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
          mul_comm (s : ℝ) (-1 / 3 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      simp_rw [heq_r, geom_sum_eq (ne_of_lt hr13_lt1)]
      dsimp [C_geom1]
      have hneg_denom : r13 - 1 < 0 := by linarith
      have hpos_denom : 0 < 1 - r13 := by linarith
      have h1 : (r13 ^ (S_max + 1) - 1) / (r13 - 1) = (1 - r13 ^ (S_max + 1)) / (1 - r13) := by
        rw [show r13 ^ (S_max + 1) - 1 = -(1 - r13 ^ (S_max + 1)) by ring,
          show r13 - 1 = -(1 - r13) by ring, neg_div_neg_eq]
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr13_nn (S_max + 1)]) hpos_denom.le
    have hgeom_s2 : (∑ s ∈ Finset.range (S_max + 1),
        (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s)) ≤
        C_geom2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) := by
      have heq_r : ∀ s : ℕ, (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s) = r23 ^ s := fun s => by
        have h2s_p : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have hadd : (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s) = ((2 : ℝ) ^ s) ^ (2 / 3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one ((2 : ℝ) ^ s),
            show (((2 : ℝ) ^ s) ^ (1 : ℝ)) ^ (-1 / 3 : ℝ) = ((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add h2s_p]
          norm_num
        rw [hadd]; dsimp [r23]
        rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
          mul_comm (s : ℝ) (2 / 3 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      simp_rw [heq_r, geom_sum_eq hr23_gt1.ne']
      have h2S : ((2 : ℝ) ^ S_max) ≤ 2 * (Z₁ : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : 2 * Z₁ ≠ 0))
      have hrS : r23 ^ S_max ≤ 2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) := by
        have hr_eq : r23 ^ S_max = ((2 : ℝ) ^ S_max) ^ (2 / 3 : ℝ) := by
          dsimp [r23]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) S_max, ← Real.rpow_mul (by norm_num),
            mul_comm (2 / 3 : ℝ) (S_max : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hr_eq]
        calc ((2 : ℝ) ^ S_max) ^ (2 / 3 : ℝ) ≤ (2 * (Z₁ : ℝ)) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2S (by norm_num)
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) :=
              Real.mul_rpow (by norm_num) hZ₁_pos.le
          _ ≤ 2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hZ₁_pos.le _)
              calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      have hnum : r23 ^ (S_max + 1) - 1 ≤ r23 * (2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [pow_succ']
        linarith [mul_le_mul_of_nonneg_left hrS (by linarith : 0 ≤ r23)]
      dsimp [C_geom2]
      calc (r23 ^ (S_max + 1) - 1) / (r23 - 1)
          ≤ (r23 * (2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ))) / (r23 - 1) :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (4 * r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) := by
            have : 0 ≤ (r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) :=
              mul_nonneg (div_nonneg (by linarith) (by linarith))
                (Real.rpow_nonneg hZ₁_pos.le _)
            linarith [show (r23 * (2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ))) / (r23 - 1) =
              2 * ((r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ)) by ring,
              show (4 * r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) =
              4 * ((r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ)) by ring]
    have hZ_exp1 : (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) =
        (Z₁ : ℝ) ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_add hZ₁_pos]; norm_num
    have hZ_exp2 : (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      conv_lhs => rw [← Real.rpow_one (Z₁ : ℝ),
        show ((Z₁ : ℝ) ^ (1 : ℝ)) ^ (-5 / 3 : ℝ) = (Z₁ : ℝ) ^ (-5 / 3 : ℝ) by rw [Real.rpow_one],
        show ((Z₁ : ℝ) ^ (1 : ℝ)) ^ (2 / 3 : ℝ) = (Z₁ : ℝ) ^ (2 / 3 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hZ₁_pos, ← Real.rpow_add hZ₁_pos]
      norm_num
    calc (∑ z ∈ outerShellII c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0))
        ≤ ∑ s ∈ Finset.range (S_max + 1), ∑ z ∈ outerYSlab c Z₁ M_k s, shellFibWt ch c B Z₁ z *
            (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hy_cov fun z _ _ =>
            mul_nonneg (shellFibWt_nonneg ch c hB Z₁ z)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans
            (finset_sum_biUnion_le_nonneg _ _ _ fun z =>
              mul_nonneg (shellFibWt_nonneg ch c hB Z₁ z)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      _ ≤ ∑ s ∈ Finset.range (S_max + 1),
            C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
              (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
                32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * C_νi * L_ab) :=
          Finset.sum_le_sum hySlab_bd
      _ = C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) *
            ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) *
            (∑ s ∈ Finset.range (S_max + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) +
          32 * C_νi * L_ab *
            ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)) *
            (∑ s ∈ Finset.range (S_max + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s))) := by
          simp_rw [show ∀ s : ℕ,
              C_wt2 * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
                (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
                  32 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * C_νi * L_ab) =
              (C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) *
                ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)))) *
                (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) +
              (C_wt2 * B * (32 * C_νi * L_ab *
                ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)))) *
                ((((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s)) from fun _ => by ring]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) *
            (Z₁ : ℝ) ^ (-1 / 6 : ℝ) * C_geom1 +
          32 * C_νi * L_ab *
            ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)) * (C_geom2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ))) := by
          rw [hZ_exp1]
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hgeom_s1 (by positivity))
            (mul_le_mul_of_nonneg_left hgeom_s2 (by positivity))) (by positivity)
      _ = C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1 *
            (Z₁ : ℝ) ^ (-1 / 6 : ℝ) + 32 * C_νi * C_geom2 * L_ab) := by
          have hid_z : (32 * C_νi * L_ab *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)) * (C_geom2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ))) =
            32 * C_νi * C_geom2 * L_ab *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) * (Z₁ : ℝ) ^ (2 / 3 : ℝ)) := by ring
          rw [hid_z, hZ_exp2, mul_one]; ring
      _ ≤ C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1 *
            (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
          64 * C_νi * C_geom2 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab)) := by
          have h2_lb : 1 * L_ab ≤ (2 * ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ))) * L_ab :=
            mul_le_mul_of_nonneg_right (by linarith only [hMk13_lb]) hLab_pos
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg hwt2_pos.le hB)
          calc 32 * C_νi * C_geom2 * L_ab
              = (32 * C_νi * C_geom2) * (1 * L_ab) := by ring
            _ ≤ (32 * C_νi * C_geom2) * ((2 * ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ))) * L_ab) :=
                mul_le_mul_of_nonneg_left h2_lb (by positivity)
            _ = 64 * C_νi * C_geom2 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) := by ring
      _ ≤ 4 * (2 * C_slice + 132) *
            (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (1 / (1 - r13)) +
              32 * C_νi * (4 * r23 / (r23 - 1))) * B *
            ((Z₁ : ℝ) ^ (-1 / 6 : ℝ) + ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) := by
          change C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1 *
                (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
              64 * C_νi * C_geom2 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab)) ≤
            4 * C_wt2 * (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1 + 32 * C_νi * C_geom2) * B *
              ((Z₁ : ℝ) ^ (-1 / 6 : ℝ) + ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab)
          refine sub_nonneg.mp ?_
          have hid_diff :
              4 * C_wt2 * (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1 + 32 * C_νi * C_geom2) * B *
                ((Z₁ : ℝ) ^ (-1 / 6 : ℝ) + ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) -
              C_wt2 * B * (2 * C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1 *
                (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
                64 * C_νi * C_geom2 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab)) =
              C_wt2 * B *
                (2 * (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1) * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
                 4 * (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * C_geom1) *
                   (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab) +
                 128 * (C_νi * C_geom2) * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
                 64 * (C_νi * C_geom2) * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * L_ab)) := by ring
          rw [hid_diff]
          positivity

/-- **Unified Master Dyadic Outer Shell Theorem (`sum_outerShell_window_le`)**:
For every non-split `(1, 3)` cubic `c` (`NoRatRoot c`), there exists `C_shell > 0` such that for all
`ch : Bool`, `B ≥ 0`, `Z₁ ≥ 2`, `M_k ≥ 1`, and `1 ≤ W_lo ≤ W_hi`, the inner-fiber cardinality
summed over `z ∈ outerShell c Z₁ M_k` and divisors `w₁ ∣ |f_c(z)|` in `[W_lo, W_hi]` satisfies
`≤ C_shell * B * (M_k^{-1/6} + [(Z₁³ / 4 < M_k)] * Z₁^{-1/6} + (M_k^{1/3} / Z₁) * (1 + log(W_hi / W_lo)))`. -/
theorem sum_outerShell_window_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_shell : ℝ, 0 < C_shell ∧
      ∀ (ch : Bool) {B : ℝ}, 0 ≤ B →
        ∀ {Z₁ M_k : ℕ}, 2 ≤ Z₁ → 1 ≤ M_k →
          ∀ {W_lo W_hi : ℝ}, 1 ≤ W_lo → W_lo ≤ W_hi →
            (∑ z ∈ outerShell c Z₁ M_k,
              ∑ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
                  (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
                ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                    (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)) ≤
              C_shell * B *
                ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by
  obtain ⟨C_slice, hCs_pos, hslice_main, hslice_tail⟩ := exists_chamberKernelSlice_le c
  obtain ⟨C_sub_len, hCsl_pos, hsub_int⟩ := exists_cubic_sublevel_three_intervals hc
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  obtain ⟨C_νi, hCνi_pos, hsum_νi⟩ := sum_nuCubic_div_interval_le hc
  have hK_pos : 0 < coeffSum c := coeffSum_pos c
  let r23 : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  let r13 : ℝ := (2 : ℝ) ^ (-1 / 3 : ℝ)
  have hr23_gt1 : 1 < r23 := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr13_lt1 : r13 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let A₁ : ℝ := (2 * C_slice * ((2 * coeffSum c) ^ (1 / 3 : ℝ)) +
      66 * ((8 * coeffSum c) ^ (2 / 3 : ℝ))) *
    (18 * C_ν1 + 384 * (coeffSum c) ^ 3 * C_sub_len * C_νi)
  let A₂ : ℝ := (2 * C_slice + 132) *
    (C_ν1 * ((16 * coeffSum c) ^ (1 / 2 : ℝ)) * (1 / (1 - r13)) +
      32 * C_νi * (4 * r23 / (r23 - 1)))
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₂_pos : 0 < A₂ := by
    have hg1 : 0 < 1 / (1 - r13) := div_pos (by norm_num) (by linarith)
    have hg2 : 0 < 4 * r23 / (r23 - 1) := div_pos (by linarith) (by linarith)
    dsimp [A₂]; positivity
  let C_shell : ℝ := 16 * (A₁ + A₂)
  have hCsh_pos : 0 < C_shell := by dsimp [C_shell]; positivity
  refine ⟨C_shell, hCsh_pos, fun ch {B} hB {Z₁ M_k} hZ₁ hMk {W_lo W_hi} hWlo hWle => ?_⟩
  have hWlo_pos : 0 < W_lo := zero_lt_one.trans_le hWlo
  have hW_rat1 : 1 ≤ W_hi / W_lo := (one_le_div hWlo_pos).mpr hWle
  have hlogW_nn : 0 ≤ Real.log (W_hi / W_lo) := Real.log_nonneg hW_rat1
  by_cases hemp : outerShell c Z₁ M_k = ∅
  · rw [hemp, Finset.sum_empty]
    have hite_nn : 0 ≤ (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) := by
      split_ifs <;> positivity
    positivity
  · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨_, _, hz₀_hi, hz₀_Mlo, _⟩ := mem_outerShell.mp hz₀
    have hZ₁_pos : (0 : ℝ) < (Z₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMk_pos : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hMk
    have hMk_le_8K : (M_k : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
      have hreal := abs_realCubic_le c (z₀.1, z₀.2)
      rw [max_abs_intCast_eq_height2 z₀] at hreal
      have hnr : ((evalCubic c z₀.1 z₀.2).natAbs : ℝ) = |realCubic c (z₀.1 : ℝ) (z₀.2 : ℝ)| := by
        have h1 : (evalCubic c z₀.1 z₀.2 : ℝ) = realCubic c (z₀.1 : ℝ) (z₀.2 : ℝ) := by
          unfold evalCubic realCubic; push_cast; ring
        rw [← h1]
        have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z₀.1 z₀.2))
        simp only [Int.cast_abs, Int.cast_natCast] at h2; exact h2.symm
      have hht_le : (height2 z₀ : ℝ) ≤ 2 * (Z₁ : ℝ) := by exact_mod_cast hz₀_hi.le
      calc (M_k : ℝ) ≤ ((evalCubic c z₀.1 z₀.2).natAbs : ℝ) := Nat.cast_le.mpr hz₀_Mlo
        _ = |realCubic c (z₀.1 : ℝ) (z₀.2 : ℝ)| := hnr
        _ ≤ coeffSum c * (height2 z₀ : ℝ) ^ 3 := hreal
        _ ≤ coeffSum c * (2 * (Z₁ : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hht_le 3) hK_pos.le
        _ = 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by ring
    have hpt_fib : ∀ z ∈ outerShell c Z₁ M_k,
        ∀ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
            (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
          ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
              (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ) ≤ shellFibWt ch c B Z₁ z := by
      intro z hz w₁ hw₁
      obtain ⟨hz_p, hz_lo, _, _, _⟩ := mem_outerShell.mp hz
      have hz_nz := prim_coords_ne_zero_of_two_le hz_p (hZ₁.trans hz_lo)
      have hz2_r_ne : (z.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz_nz.2
      have hw₁_div : w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors := (Finset.mem_filter.mp hw₁).1
      have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_mem_divisors hw₁_div
      have hw₁_r_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁_pos
      have hf_u_ne : realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 ≠ 0 := by
        intro h0
        have hhom : realCubic c (z.1 : ℝ) (z.2 : ℝ) =
            (z.2 : ℝ) ^ 3 * realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 := by
          unfold realCubic; field_simp [hz2_r_ne]
        rw [h0, mul_zero] at hhom
        have h1 := one_le_abs_realCubic_of_noRatRoot hc hz_p
        rw [hhom, abs_zero] at h1; norm_num at h1
      have hcard := card_innerSublatticeFinset_filter_ge_le ch hc hz_p hw₁_pos
        (mul_nonneg hw₁_r_pos.le hB)
      have hvol := volume_chamberStar_vec ch c (z := ((z.1 : ℝ), (z.2 : ℝ))) (R := (w₁ : ℝ) * B)
        hz2_r_ne hf_u_ne (mul_nonneg hw₁_r_pos.le hB)
      have hvol_toR : (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ (w₁ : ℝ) * B}).toReal /
          (w₁ : ℝ) = B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) := by
        rw [hvol, ENNReal.toReal_ofReal (mul_nonneg
          (div_nonneg (mul_nonneg hw₁_r_pos.le hB) (sq_nonneg _))
          (chamberKernelSlice_nonneg ch c _))]
        field_simp [hw₁_r_pos.ne', hz2_r_ne]
      have hmin_le : min (((w₁ : ℝ) * B) / ((w₁ : ℝ) * (height2 z : ℝ) ^ 2))
          (Real.sqrt (2 * ((w₁ : ℝ) * B)) / (w₁ : ℝ)) ≤ B / (Z₁ : ℝ) ^ 2 := by
        refine (min_le_left _ _).trans ?_
        have h1 : ((w₁ : ℝ) * B) / ((w₁ : ℝ) * (height2 z : ℝ) ^ 2) = B / (height2 z : ℝ) ^ 2 := by
          field_simp [hw₁_r_pos.ne']
        rw [h1]
        exact div_le_div_of_nonneg_left hB (sq_pos_of_pos hZ₁_pos)
          (pow_le_pow_left₀ hZ₁_pos.le (Nat.cast_le.mpr hz_lo) 2)
      have h66 : 66 * min (((w₁ : ℝ) * B) / ((w₁ : ℝ) * (height2 z : ℝ) ^ 2))
          (Real.sqrt (2 * ((w₁ : ℝ) * B)) / (w₁ : ℝ)) ≤ 66 * B / (Z₁ : ℝ) ^ 2 := by
        calc 66 * min _ _ ≤ 66 * (B / (Z₁ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hmin_le (by norm_num)
          _ = 66 * B / (Z₁ : ℝ) ^ 2 := by ring
      unfold shellFibWt; rw [mul_div_assoc, hvol_toR] at hcard; linarith
    set D_max : ℕ := Nat.sqrt (2 * M_k)
    have hD_ge1 : 1 ≤ D_max := Nat.le_sqrt.mpr (by omega)
    have hD_le_sqrt : (D_max : ℝ) ≤ ((2 * (M_k : ℝ)) ^ (1 / 2 : ℝ)) := by
      have hsq : (D_max : ℝ) ^ 2 ≤ 2 * (M_k : ℝ) := by
        have h := Nat.sqrt_le (2 * M_k)
        have hr : ((D_max * D_max : ℕ) : ℝ) ≤ ((2 * M_k : ℕ) : ℝ) := Nat.cast_le.mpr h
        push_cast at hr; nlinarith
      have hpow2 : (D_max : ℝ) ^ 2 ≤ (((2 * (M_k : ℝ)) ^ (1 / 2 : ℝ))) ^ 2 := by
        have hsq2 : (((2 * (M_k : ℝ)) ^ (1 / 2 : ℝ))) ^ 2 = 2 * (M_k : ℝ) := by
          rw [← Real.rpow_natCast ((2 * (M_k : ℝ)) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (M_k : ℝ))]
          norm_num
        rwa [hsq2]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hpow2
    let R₂_lo : ℝ := max 1 ((M_k : ℝ) / W_hi)
    let R₂_hi : ℝ := max 1 (2 * (M_k : ℝ) / W_lo)
    have hR2_1 : 1 ≤ R₂_lo := le_max_left _ _
    have hR2_le : R₂_lo ≤ R₂_hi := by
      dsimp [R₂_lo, R₂_hi]
      refine max_le_max le_rfl ?_
      have hWhi_pos : 0 < W_hi := hWlo_pos.trans_le hWle
      have hdiv_nn : 0 ≤ (M_k : ℝ) / W_lo := div_nonneg hMk_pos.le hWlo_pos.le
      calc (M_k : ℝ) / W_hi ≤ (M_k : ℝ) / W_lo :=
            div_le_div_of_nonneg_left hMk_pos.le hWlo_pos hWle
        _ ≤ 2 * (M_k : ℝ) / W_lo := by
            rw [show 2 * (M_k : ℝ) / W_lo = 2 * ((M_k : ℝ) / W_lo) by ring]
            linarith
    have hR2_rat : 1 + Real.log (R₂_hi / R₂_lo) ≤ 2 * (1 + Real.log (W_hi / W_lo)) := by
      have hR2_pos : 0 < R₂_lo := zero_lt_one.trans_le hR2_1
      have hrat_le : R₂_hi / R₂_lo ≤ 2 * (W_hi / W_lo) := by
        rw [div_le_iff₀ hR2_pos]
        dsimp [R₂_hi]
        refine max_le ?_ ?_
        · nlinarith
        · have hWhi_pos : 0 < W_hi := hWlo_pos.trans_le hWle
          have hm1 : (M_k : ℝ) / W_hi ≤ R₂_lo := le_max_right 1 _
          have hid : 2 * (M_k : ℝ) / W_lo = 2 * (W_hi / W_lo) * ((M_k : ℝ) / W_hi) := by
            field_simp [hWlo_pos.ne', hWhi_pos.ne']
          rw [hid]
          exact mul_le_mul_of_nonneg_left hm1 (by positivity)
      have hl : Real.log (R₂_hi / R₂_lo) ≤ Real.log 2 + Real.log (W_hi / W_lo) := by
        have h1 := Real.log_le_log (div_pos (zero_lt_one.trans_le (hR2_1.trans hR2_le)) hR2_pos) hrat_le
        rwa [Real.log_mul (by norm_num) (by positivity)] at h1
      linarith [log_two_le_one]
    have hsmall_int : ∀ {R_a R_b : ℝ}, 1 ≤ R_a → R_a ≤ R_b →
        (∑ z ∈ outerShell c Z₁ M_k, shellFibWt ch c B Z₁ z *
          (∑ d ∈ Finset.Icc (Nat.ceil R_a) (min D_max (Nat.floor R_b)),
            if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
        4 * (A₁ + A₂) * B *
          ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
            (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
            ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) := by
      intro R_a R_b hRa1 hRab
      have hRa_pos : 0 < R_a := zero_lt_one.trans_le hRa1
      have hLab_pos : 0 ≤ 1 + Real.log (R_b / R_a) := by
        linarith [Real.log_nonneg ((one_le_div hRa_pos).mpr hRab)]
      set I_d : Finset ℕ := Finset.Icc (Nat.ceil R_a) (min D_max (Nat.floor R_b))
      have hId_sub_D : I_d ⊆ Finset.Icc 1 D_max := by
        intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        have hceil1 : 1 ≤ Nat.ceil R_a := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hRa_pos).ne'
        exact Finset.mem_Icc.mpr ⟨hceil1.trans h1, h2.trans (min_le_left _ _)⟩
      have hId_pos : ∀ d ∈ I_d, 1 ≤ d := fun d hd => (Finset.mem_Icc.mp (hId_sub_D hd)).1
      have hId_sub_ab : I_d ⊆ Finset.Icc (Nat.ceil R_a) (Nat.floor R_b) :=
        Finset.Icc_subset_Icc_right (min_le_right _ _)
      have hsum_Id_1 : (∑ d ∈ I_d, (nuCubic c d : ℝ)) ≤
          C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ) := by
        calc (∑ d ∈ I_d, (nuCubic c d : ℝ))
            ≤ ∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hId_sub_D (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ C_ν1 * (D_max : ℝ) := hsum_ν1 D_max hD_ge1
          _ ≤ C_ν1 * ((2 * (M_k : ℝ)) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hD_le_sqrt hCν1_pos.le
          _ = C_ν1 * ((2 : ℝ) ^ (1 / 2 : ℝ)) * (M_k : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hMk_pos.le]; ring
      have hsum_Id_div : (∑ d ∈ I_d, (nuCubic c d : ℝ) / (d : ℝ)) ≤
          C_νi * (1 + Real.log (R_b / R_a)) := by
        have hi := hsum_νi hRa1 hRab
        have hlog_eq : 1 + Real.log R_b - Real.log R_a = 1 + Real.log (R_b / R_a) := by
          rw [add_sub_assoc, ← Real.log_div (hRa_pos.trans_le hRab).ne' hRa_pos.ne']
        rw [hlog_eq] at hi
        exact (Finset.sum_le_sum_of_subset_of_nonneg hId_sub_ab
          (fun _ _ _ => by positivity)).trans hi
      have hshell_split :
          (∑ z ∈ outerShell c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
          (∑ z ∈ outerShellI c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) +
          (∑ z ∈ outerShellII c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) := by
        have hcov_sh : outerShell c Z₁ M_k = outerShellI c Z₁ M_k ∪ outerShellII c Z₁ M_k := by
          ext z; simp only [Finset.mem_union, outerShellI, outerShellII, Finset.mem_filter]
          by_cases h : |(z.1 : ℝ) / (z.2 : ℝ)| ≤ 2 * coeffSum c
          · exact ⟨fun hz => Or.inl ⟨hz, h⟩, fun hr => hr.elim And.left And.left⟩
          · push Not at h
            exact ⟨fun hz => Or.inr ⟨hz, h⟩, fun hr => hr.elim And.left And.left⟩
        conv_lhs => rw [hcov_sh]
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ z ∈ outerShellI c Z₁ M_k ∩ outerShellII c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun z _ => mul_nonneg (shellFibWt_nonneg ch c hB Z₁ z)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        linarith
      have hPI := sum_shellI_le hc hCs_pos hCsl_pos hCν1_pos hCνi_pos hslice_main hsub_int
        ch hB hZ₁ hMk hMk_le_8K hId_pos hLab_pos hsum_Id_1 hsum_Id_div
      have hPII := sum_shellII_le hCs_pos hCν1_pos hCνi_pos hslice_tail
        ch hB hZ₁ hMk hMk_le_8K hId_pos hLab_pos hsum_Id_1 hsum_Id_div
      have hite_nn : 0 ≤ (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) := by
        split_ifs <;> positivity
      have hM16_nn : 0 ≤ (M_k : ℝ) ^ (-1 / 6 : ℝ) := by positivity
      have hMlog_nn : 0 ≤ ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a)) := by
        positivity
      have hPI' : (∑ z ∈ outerShellI c Z₁ M_k, shellFibWt ch c B Z₁ z *
          (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
          2 * A₁ * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
            ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) :=
        hPI.trans (le_of_eq (by dsimp [A₁]; ring))
      have hPII' : (∑ z ∈ outerShellII c Z₁ M_k, shellFibWt ch c B Z₁ z *
          (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) ≤
          4 * A₂ * B *
            ((if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
              ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) :=
        hPII.trans (le_of_eq (by dsimp [A₂, r23, r13]; ring))
      calc (∑ z ∈ outerShell c Z₁ M_k, shellFibWt ch c B Z₁ z *
              (∑ d ∈ I_d, if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0))
          ≤ 2 * A₁ * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) +
              4 * A₂ * B *
                ((if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) :=
            hshell_split.trans (add_le_add hPI' hPII')
        _ ≤ 4 * (A₁ + A₂) * B *
              ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) := by
            refine sub_nonneg.mp ?_
            have hid_diff :
                4 * (A₁ + A₂) * B *
                  ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                    (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                    ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) -
                (2 * A₁ * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                    ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) +
                  4 * A₂ * B *
                    ((if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                      ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a)))) =
                B * (2 * A₁ * (M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  4 * A₁ * (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  2 * A₁ * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R_b / R_a))) +
                  4 * A₂ * (M_k : ℝ) ^ (-1 / 6 : ℝ)) := by ring
            rw [hid_diff]
            exact mul_nonneg hB (add_nonneg (add_nonneg (add_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) hA₁_pos.le) hM16_nn)
              (mul_nonneg (mul_nonneg (by norm_num) hA₁_pos.le) hite_nn))
              (mul_nonneg (mul_nonneg (by norm_num) hA₁_pos.le) hMlog_nn))
              (mul_nonneg (mul_nonneg (by norm_num) hA₂_pos.le) hM16_nn))
    have hwin_z : ∀ z ∈ outerShell c Z₁ M_k,
        (∑ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
            (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
          ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
              (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)) ≤
        shellFibWt ch c B Z₁ z * (∑ d ∈ Finset.Icc (Nat.ceil W_lo) (min D_max (Nat.floor W_hi)),
            if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) +
        shellFibWt ch c B Z₁ z * (∑ d ∈ Finset.Icc (Nat.ceil R₂_lo) (min D_max (Nat.floor R₂_hi)),
            if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) := by
      intro z hz
      obtain ⟨_, _, _, hz_Mlo, hz_Mhi⟩ := mem_outerShell.mp hz
      have h1 : (∑ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
            (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
          ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
              (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)) ≤
          shellFibWt ch c B Z₁ z * ((#(((evalCubic c z.1 z.2).natAbs.divisors).filter
            (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi)) : ℕ) : ℝ) := by
        calc _ ≤ ∑ _w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
                (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi), shellFibWt ch c B Z₁ z :=
              Finset.sum_le_sum (hpt_fib z hz)
          _ = shellFibWt ch c B Z₁ z * ((#(((evalCubic c z.1 z.2).natAbs.divisors).filter
                (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi)) : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 := window_divisors_le_two_small hMk hz_Mlo hz_Mhi hWlo hWle
      have hdvd_iff : ∀ d : ℕ, ((d : ℤ) ∣ (((evalCubic c z.1 z.2).natAbs : ℕ) : ℤ)) ↔
          (d : ℤ) ∣ evalCubic c z.1 z.2 := fun d => by
        rw [Int.natCast_dvd_natCast, ← Int.natCast_dvd]
      simp_rw [hdvd_iff] at h2
      calc _ ≤ shellFibWt ch c B Z₁ z * ((#(((evalCubic c z.1 z.2).natAbs.divisors).filter
                (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi)) : ℕ) : ℝ) := h1
        _ ≤ shellFibWt ch c B Z₁ z * ((∑ d ∈ Finset.Icc (Nat.ceil W_lo) (min D_max (Nat.floor W_hi)),
              if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) +
            (∑ d ∈ Finset.Icc (Nat.ceil R₂_lo) (min D_max (Nat.floor R₂_hi)),
              if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left h2 (shellFibWt_nonneg ch c hB Z₁ z)
        _ = _ := mul_add _ _ _
    have hI1 := hsmall_int hWlo hWle
    have hI2 := hsmall_int hR2_1 hR2_le
    have hite_nn : 0 ≤ (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) := by
      split_ifs <;> positivity
    have hM16_nn : 0 ≤ (M_k : ℝ) ^ (-1 / 6 : ℝ) := by positivity
    have hM13_nn : 0 ≤ (M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ) := by positivity
    calc (∑ z ∈ outerShell c Z₁ M_k,
            ∑ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
                (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
              ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                  (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ))
        ≤ (∑ z ∈ outerShell c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ Finset.Icc (Nat.ceil W_lo) (min D_max (Nat.floor W_hi)),
              if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) +
          (∑ z ∈ outerShell c Z₁ M_k, shellFibWt ch c B Z₁ z *
            (∑ d ∈ Finset.Icc (Nat.ceil R₂_lo) (min D_max (Nat.floor R₂_hi)),
              if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hwin_z
      _ ≤ 4 * (A₁ + A₂) * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
              (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
              ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) +
            4 * (A₁ + A₂) * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
              (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
              ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R₂_hi / R₂_lo))) :=
          add_le_add hI1 hI2
      _ ≤ C_shell * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
              (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
              ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by
          have hCB : 0 ≤ (A₁ + A₂) * B := mul_nonneg (add_nonneg hA₁_pos.le hA₂_pos.le) hB
          have hM_rat : ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R₂_hi / R₂_lo)) ≤
              2 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by
            calc ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R₂_hi / R₂_lo))
                ≤ ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (2 * (1 + Real.log (W_hi / W_lo))) :=
                  mul_le_mul_of_nonneg_left hR2_rat hM13_nn
              _ = 2 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by ring
          have hWlog_nn : 0 ≤ ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo)) :=
            mul_nonneg hM13_nn (by linarith only [hlogW_nn])
          change 4 * (A₁ + A₂) * B * _ + 4 * (A₁ + A₂) * B * _ ≤ 16 * (A₁ + A₂) * B * _
          calc 4 * (A₁ + A₂) * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) +
                4 * (A₁ + A₂) * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R₂_hi / R₂_lo)))
              = ((A₁ + A₂) * B) * (8 * (M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  8 * (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  4 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) +
                  4 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (R₂_hi / R₂_lo)))) := by ring
            _ ≤ ((A₁ + A₂) * B) * (16 * (M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  16 * (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  16 * (((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo)))) :=
                mul_le_mul_of_nonneg_left
                  (by linarith only [hM16_nn, hite_nn, hWlog_nn, hM_rat]) hCB
            _ = 16 * (A₁ + A₂) * B * ((M_k : ℝ) ^ (-1 / 6 : ℝ) +
                  (if (Z₁ : ℝ) ^ 3 / 4 < (M_k : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
                  ((M_k : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by ring

/-- Global a priori invariants for every pair `(z, η) ∈ primChamber ch c B` (`NoRatRoot c`):
`height2 z ≤ height2 η`, `(height2 z)² ≤ B`, `1 ≤ w₁ ≤ 2 B`,
`(height2 z) · |f_c(z)| ≤ coeffBoundLb c · w₁ · B`, `w₁ ∈ |f_c(z)|.divisors`, and
`η ∈ (innerSublatticeFinset ch c z w₁ (w₁ · B)).filter (height2 z ≤ height2 ·)`. -/
theorem primChamber_apriori_bounds {ch : Bool} {c : CubicCoeffs} (hc : NoRatRoot c)
    {B : ℝ} {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ primChamber ch c B) :
    let z := p.1
    let η := p.2
    let w₁ := w1Nat c z η
    height2 z ≤ height2 η ∧
    (height2 z : ℝ) ^ 2 ≤ B ∧
    1 ≤ w₁ ∧
    (w₁ : ℝ) ≤ 2 * B ∧
    (height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ coeffBoundLb c * (w₁ : ℝ) * B ∧
    w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors ∧
    η ∈ (innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter (fun η' => height2 z ≤ height2 η') := by
  obtain ⟨hz_p, _, hdet_ne, hcmp, hden⟩ := mem_primChamber.mp hp
  set z := p.1
  set η := p.2
  set w₁ := w1Nat c z η
  have hht_le : height2 z ≤ height2 η := by
    cases ch
    · exact hcmp
    · exact Nat.le_of_lt hcmp
  have hfc_ne : (evalCubic c z.1 z.2).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc (isPrim2_ne_zero hz_p))
  have hdet_nat_pos : 1 ≤ (det2 z η).natAbs := Int.natAbs_pos.mpr hdet_ne
  have hw₁_dvd_det : w₁ ∣ (det2 z η).natAbs := Nat.gcd_dvd_left _ _
  have hw₁_dvd_fc : w₁ ∣ (evalCubic c z.1 z.2).natAbs := Nat.gcd_dvd_right _ _
  have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_dvd_of_pos hw₁_dvd_det hdet_nat_pos
  have hw₁_r_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁_pos
  have hw₁_le_det : (w₁ : ℝ) ≤ |(det2 z η : ℝ)| := by
    have h1 : w₁ ≤ (det2 z η).natAbs := Nat.le_of_dvd hdet_nat_pos hw₁_dvd_det
    have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (det2 z η))
    simp only [Int.cast_abs, Int.cast_natCast] at h2
    rw [h2]; exact Nat.cast_le.mpr h1
  have hdet_r_eq : (det2 z η : ℝ) = (η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ) := by
    unfold det2; push_cast; ring
  have hZ_sq_le_B : (height2 z : ℝ) ^ 2 ≤ B := by
    have habs_den := abs_det_mul_norms_le_chamberDenom ch c (z.1, z.2) (η.1, η.2)
    rw [max_abs_intCast_eq_height2 z, max_abs_intCast_eq_height2 η, ← hdet_r_eq] at habs_den
    have hprod : (w₁ : ℝ) * (height2 z : ℝ) ^ 2 ≤ (w₁ : ℝ) * B := by
      calc (w₁ : ℝ) * (height2 z : ℝ) ^ 2
          = (w₁ : ℝ) * (height2 z : ℝ) * (height2 z : ℝ) := by ring
        _ ≤ |(det2 z η : ℝ)| * (height2 z : ℝ) * (height2 η : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw₁_le_det (Nat.cast_nonneg _))
              (Nat.cast_le.mpr hht_le) (Nat.cast_nonneg _) (by positivity)
        _ ≤ chamberDenom ch c (z.1, z.2) (η.1, η.2) := habs_den
        _ ≤ (w₁ : ℝ) * B := hden
    exact le_of_mul_le_mul_left hprod hw₁_r_pos
  have hw₁_le_2B : (w₁ : ℝ) ≤ 2 * B := by
    have hdet2 := det_sq_le_two_chamberDenom ch c (z.1, z.2) (η.1, η.2)
    rw [← hdet_r_eq] at hdet2
    have hsq : (w₁ : ℝ) ^ 2 ≤ 2 * ((w₁ : ℝ) * B) := by
      calc (w₁ : ℝ) ^ 2 ≤ |(det2 z η : ℝ)| ^ 2 :=
            pow_le_pow_left₀ hw₁_r_pos.le hw₁_le_det 2
        _ = (det2 z η : ℝ) ^ 2 := sq_abs _
        _ ≤ 2 * chamberDenom ch c (z.1, z.2) (η.1, η.2) := hdet2
        _ ≤ 2 * ((w₁ : ℝ) * B) := mul_le_mul_of_nonneg_left hden (by norm_num)
    nlinarith
  have hcub_lb : (height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ) ≤
      coeffBoundLb c * (w₁ : ℝ) * B := by
    have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (z.1, z.2) (η.1, η.2)
    rw [max_abs_intCast_eq_height2 z, max_abs_intCast_eq_height2 η] at hcub
    have hfc_eq : ((evalCubic c z.1 z.2).natAbs : ℝ) = |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by
      have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
        unfold evalCubic realCubic; push_cast; ring
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
      simp only [Int.cast_abs, Int.cast_natCast] at h2
      rw [← h1, h2]
    have hZ_pos : (0 : ℝ) < (height2 z : ℝ) := Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz_p)
    have hmulZ : (height2 z : ℝ) * ((height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ)) ≤
        (height2 z : ℝ) * (coeffBoundLb c * (w₁ : ℝ) * B) := by
      calc (height2 z : ℝ) * ((height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ))
          = (height2 z : ℝ) ^ 2 * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by rw [hfc_eq]; ring
        _ ≤ (height2 η : ℝ) ^ 2 * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hht_le) 2) (abs_nonneg _)
        _ ≤ coeffBoundLb c * (height2 z : ℝ) * chamberDenom ch c (z.1, z.2) (η.1, η.2) := hcub
        _ ≤ coeffBoundLb c * (height2 z : ℝ) * ((w₁ : ℝ) * B) :=
            mul_le_mul_of_nonneg_left hden (mul_nonneg (coeffBoundLb_pos c).le hZ_pos.le)
        _ = (height2 z : ℝ) * (coeffBoundLb c * (w₁ : ℝ) * B) := by ring
    exact le_of_mul_le_mul_left hmulZ hZ_pos
  have hw₁_mem_div : w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨hw₁_dvd_fc, hfc_ne⟩
  have hη_mem : η ∈ (innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
      (fun η' => height2 z ≤ height2 η') :=
    Finset.mem_filter.mpr ⟨(mem_innerSublatticeFinset hc hz_p).mpr
      ⟨hdet_ne, Int.natCast_dvd.mpr hw₁_dvd_det, hden⟩, hht_le⟩
  exact ⟨hht_le, hZ_sq_le_B, hw₁_pos, hw₁_le_2B, hcub_lb, hw₁_mem_div, hη_mem⟩

/-- Small outer-height truncation (`height2 z < Z_min`, including all coordinate-axis vectors
`z.2 = 0`): for all `B ≥ 1` and `Z_min ≥ 1`,
`#((primChamber ch c B).filter (fun p => height2 p.1 < Z_min)) ≤ C_small * Z_min⁶ * B`. -/
theorem card_primChamber_small_z_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_small : ℝ, 0 < C_small ∧
      ∀ (ch : Bool) {B : ℝ}, 1 ≤ B →
        ∀ {Z_min : ℕ}, 1 ≤ Z_min →
          ((#((primChamber ch c B).filter (fun p => height2 p.1 < Z_min)) : ℕ) : ℝ) ≤
            C_small * (Z_min : ℝ) ^ 6 * B := by
  let C_small : ℝ := 9 * coeffSum c * (8 * coeffBoundLb c + 96)
  have hCs_pos : 0 < C_small := by
    have := coeffSum_pos c; have := coeffBoundLb_pos c
    dsimp [C_small]; positivity
  refine ⟨C_small, hCs_pos, fun ch {B} hB1 {Z_min} hZm1 => ?_⟩
  let B_Zm : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(Z_min : ℤ)) (Z_min : ℤ)) ×ˢ (Finset.Icc (-(Z_min : ℤ)) (Z_min : ℤ))).filter
      (fun z => IsPrim2 z ∧ height2 z < Z_min)
  let U : Finset (Σ z : ℤ × ℤ, Σ w₁ : ℕ, ℤ × ℤ) :=
    B_Zm.sigma fun z =>
      (evalCubic c z.1 z.2).natAbs.divisors.sigma fun w₁ =>
        innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)
  have hsub_inj : #((primChamber ch c B).filter (fun p => height2 p.1 < Z_min)) ≤ #U := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, ⟨w1Nat c p.1 p.2, p.2⟩⟩)
      (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_)
    · obtain ⟨hp_ch, hlt⟩ := Finset.mem_filter.mp hp
      have hz_p := (mem_primChamber.mp hp_ch).1
      obtain ⟨_, _, _, _, _, hw_div, hη_mem⟩ := primChamber_apriori_bounds hc hp_ch
      have hz1 : |(p.1.1 : ℤ)| ≤ (Z_min : ℤ) := by
        rw [Int.abs_eq_natAbs]
        have : p.1.1.natAbs ≤ Z_min := (le_max_left _ _).trans hlt.le
        exact_mod_cast this
      have hz2 : |(p.1.2 : ℤ)| ≤ (Z_min : ℤ) := by
        rw [Int.abs_eq_natAbs]
        have : p.1.2.natAbs ≤ Z_min := (le_max_right _ _).trans hlt.le
        exact_mod_cast this
      have hz_B : p.1 ∈ B_Zm := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hz1),
          Finset.mem_Icc.mpr (abs_le.mp hz2)⟩, hz_p, hlt⟩
      exact Finset.mem_sigma.mpr ⟨hz_B, Finset.mem_sigma.mpr
        ⟨hw_div, (Finset.mem_filter.mp hη_mem).1⟩⟩
    · simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      cases p₁ with | mk z₁ η₁ =>
      cases p₂ with | mk z₂ η₂ =>
      dsimp at h1 h2
      subst h1
      have h2' := eq_of_heq h2
      simp only [Sigma.mk.inj_iff] at h2'
      exact Prod.ext rfl (eq_of_heq h2'.2)
  have hvol_any : ∀ z ∈ B_Zm, ∀ w₁ : ℕ, 1 ≤ w₁ →
      ((#(innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)) : ℕ) : ℝ) ≤
        (8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B := by
    intro z hz w₁ hw₁
    obtain ⟨_, hz_p, hz_lt⟩ := Finset.mem_filter.mp hz
    have hw₁_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁
    have hR_nn : 0 ≤ (w₁ : ℝ) * B := by positivity
    have hle := card_innerSublatticeFinset_le ch hc hz_p hw₁ hR_nn
    set R : ℝ := (w₁ : ℝ) * B
    set S : ℝ := Real.sqrt (coeffBoundLb c * (height2 z : ℝ) * R)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hsub_box : {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R} ⊆
        Set.Icc (-S) S ×ˢ Set.Icc (-S) S := by
      intro η hη
      have hfc1 := one_le_abs_realCubic_of_noRatRoot hc hz_p
      have hcub := norm_sq_mul_cubic_le_chamberDenom ch c (z.1, z.2) η
      rw [max_abs_intCast_eq_height2 z] at hcub
      have hsq : (max |η.1| |η.2|) ^ 2 ≤ coeffBoundLb c * (height2 z : ℝ) * R := by
        calc (max |η.1| |η.2|) ^ 2
            ≤ (max |η.1| |η.2|) ^ 2 * |realCubic c (z.1 : ℝ) (z.2 : ℝ)| :=
              le_mul_of_one_le_right (sq_nonneg _) hfc1
          _ ≤ coeffBoundLb c * (height2 z : ℝ) * chamberDenom ch c (z.1, z.2) η := hcub
          _ ≤ coeffBoundLb c * (height2 z : ℝ) * R :=
              mul_le_mul_of_nonneg_left hη (mul_nonneg (coeffBoundLb_pos c).le (Nat.cast_nonneg _))
      have hmax_S : max |η.1| |η.2| ≤ S := Real.le_sqrt_of_sq_le hsq
      exact ⟨abs_le.mp ((le_max_left _ _).trans hmax_S),
        abs_le.mp ((le_max_right _ _).trans hmax_S)⟩
    have hbox_vol : volume (Set.Icc (-S) S ×ˢ Set.Icc (-S) S) =
        ENNReal.ofReal (4 * coeffBoundLb c * (height2 z : ℝ) * R) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        Measure.prod_prod, Real.volume_Icc,
        show S - (-S) = 2 * S by ring, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc (2 * S) * (2 * S) = 4 * (S * S) := by ring
        _ = 4 * (coeffBoundLb c * (height2 z : ℝ) * R) := by
            rw [Real.mul_self_sqrt (mul_nonneg (mul_nonneg (coeffBoundLb_pos c).le (Nat.cast_nonneg _)) hR_nn)]
        _ = 4 * coeffBoundLb c * (height2 z : ℝ) * R := by ring
    have hvol_le : (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal ≤
        4 * coeffBoundLb c * (height2 z : ℝ) * R := by
      have hm : volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R} ≤ volume (Set.Icc (-S) S ×ˢ Set.Icc (-S) S) := measure_mono hsub_box
      rw [hbox_vol] at hm
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coeffBoundLb_pos c).le)
          (Nat.cast_nonneg _)) hR_nn) hm
    have hterm1 : 2 * (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (w₁ : ℝ) ≤
        8 * coeffBoundLb c * (Z_min : ℝ) * B := by
      have h1 : 2 * (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R}).toReal / (w₁ : ℝ) ≤
          2 * (4 * coeffBoundLb c * (height2 z : ℝ) * ((w₁ : ℝ) * B)) / (w₁ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le (by norm_num)) hw₁_pos.le
      have h2 : 2 * (4 * coeffBoundLb c * (height2 z : ℝ) * ((w₁ : ℝ) * B)) / (w₁ : ℝ) =
          8 * coeffBoundLb c * (height2 z : ℝ) * B := by field_simp [hw₁_pos.ne']; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hz_lt.le)
          (mul_nonneg (by norm_num) (coeffBoundLb_pos c).le)) (by positivity))
    have hterm2 : 66 * Real.sqrt (2 * R) / (w₁ : ℝ) ≤ 96 * (Z_min : ℝ) * B := by
      have hsqrt_le : Real.sqrt (2 * R) ≤ (w₁ : ℝ) * (96 / 66) * B := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        dsimp [R]
        have hw1_1 : (1 : ℝ) ≤ (w₁ : ℝ) := Nat.one_le_cast.mpr hw₁
        nlinarith [mul_le_mul hw1_1 hB1 (by norm_num) hw₁_pos.le]
      have hdiv : 66 * Real.sqrt (2 * R) / (w₁ : ℝ) ≤ 96 * B := by
        rw [div_le_iff₀ hw₁_pos]; nlinarith
      have hZm1_r : (1 : ℝ) ≤ (Z_min : ℝ) := Nat.one_le_cast.mpr hZm1
      nlinarith
    linarith
  have hdiv_card : ∀ z ∈ B_Zm,
      ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ) ≤ coeffSum c * (Z_min : ℝ) ^ 3 := by
    intro z hz
    obtain ⟨_, hz_p, hz_lt⟩ := Finset.mem_filter.mp hz
    set n : ℕ := (evalCubic c z.1 z.2).natAbs
    have hn_ne : n ≠ 0 :=
      Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc (isPrim2_ne_zero hz_p))
    have hsub_n : n.divisors ⊆ Finset.Icc 1 n := by
      intro d hd; exact Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) (Nat.mem_divisors.mp hd).1⟩
    have hc_le_n : #n.divisors ≤ n := (Finset.card_le_card hsub_n).trans (by simp)
    have hnr : (n : ℝ) ≤ coeffSum c * (Z_min : ℝ) ^ 3 := by
      have hreal := abs_realCubic_le c (z.1, z.2)
      rw [max_abs_intCast_eq_height2 z] at hreal
      dsimp at hreal
      have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
        unfold evalCubic realCubic; push_cast; ring
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
      simp only [Int.cast_abs, Int.cast_natCast] at h2
      rw [← h1, h2] at hreal
      exact hreal.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hz_lt.le) 3) (coeffSum_pos c).le)
    exact (Nat.cast_le.mpr hc_le_n).trans hnr
  have hB_Zm_card : ((#B_Zm : ℕ) : ℝ) ≤ 9 * (Z_min : ℝ) ^ 2 := by
    have hsub : #B_Zm ≤ #((Finset.Icc (-(Z_min : ℤ)) (Z_min : ℤ)) ×ˢ
        (Finset.Icc (-(Z_min : ℤ)) (Z_min : ℤ))) := Finset.card_filter_le _ _
    rw [Finset.card_product, Int.card_Icc] at hsub
    have htoNat : ((Z_min : ℤ) + 1 - -(Z_min : ℤ)).toNat = 2 * Z_min + 1 := by omega
    rw [htoNat] at hsub
    have h9 : (2 * Z_min + 1) * (2 * Z_min + 1) ≤ 9 * Z_min ^ 2 := by nlinarith
    exact_mod_cast (hsub.trans h9)
  have hU_r : ((#U : ℕ) : ℝ) ≤ C_small * (Z_min : ℝ) ^ 6 * B := by
    dsimp [U]
    rw [Finset.card_sigma, Nat.cast_sum]
    have hz_bd : ∀ z ∈ B_Zm,
        ((#( (evalCubic c z.1 z.2).natAbs.divisors.sigma fun w₁ =>
            innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B) ) : ℕ) : ℝ) ≤
          (coeffSum c * (Z_min : ℝ) ^ 3) * ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B) := by
      intro z hz
      rw [Finset.card_sigma, Nat.cast_sum]
      calc ∑ w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
              ((#(innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)) : ℕ) : ℝ)
          ≤ ∑ _w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
              ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B) :=
            Finset.sum_le_sum fun w₁ hw₁ => hvol_any z hz w₁ (Nat.pos_of_mem_divisors hw₁)
        _ = ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ) *
              ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (coeffSum c * (Z_min : ℝ) ^ 3) * ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B) :=
            mul_le_mul_of_nonneg_right (hdiv_card z hz)
              (by have := coeffBoundLb_pos c; positivity)
    calc ∑ z ∈ B_Zm, ((#( (evalCubic c z.1 z.2).natAbs.divisors.sigma fun w₁ =>
            innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B) ) : ℕ) : ℝ)
        ≤ ∑ _z ∈ B_Zm, (coeffSum c * (Z_min : ℝ) ^ 3) *
            ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B) := Finset.sum_le_sum hz_bd
      _ = ((#B_Zm : ℕ) : ℝ) * ((coeffSum c * (Z_min : ℝ) ^ 3) *
            ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (Z_min : ℝ) ^ 2) * ((coeffSum c * (Z_min : ℝ) ^ 3) *
            ((8 * coeffBoundLb c + 96) * (Z_min : ℝ) * B)) :=
          mul_le_mul_of_nonneg_right hB_Zm_card
            (by have := coeffSum_pos c; have := coeffBoundLb_pos c; positivity)
      _ = C_small * (Z_min : ℝ) ^ 6 * B := by dsimp [C_small]; ring
  exact (Nat.cast_le.mpr hsub_inj).trans hU_r

end QuinticDelPezzoOneThreeManin
