import TruthMines.FanoThreefold43Manin.XZQuadPartition
import TruthMines.FanoThreefold43Manin.XZRegimeAssembly

/-!
# Regime 2 (`Z_lo < X_lo`) Inner `x`-Sublattice & Quadratic Multiplicity Infrastructure

For dyadic boxes `(X_lo, X_hi) × (Z_lo, Z_hi)` with `Z_lo < X_lo`, we fix each primitive
non-square `z ∈ canonNonSqZFinset Z_lo Z_hi` and partition `{x | m ∣ sQuad z x}` across the
exact disjoint cyclic linear sublattices `(d, v) ∈ quadSublats z m` from `XZQuadPartition.lean`.

This module establishes:
1. Auxiliary divisor-square and `64`-th root log-dominance bounds (`log_exp32_mul_pow24_le_q64`,
   `sum_divisors_sq_div_Icc_le`, `sum_inv_mul_sum_divisors_sq_le`),
2. Non-vanishing `sQuad z u ≠ 0` whenever `¬ IsSquare (z₁ z₂)` and `u ≠ (0, 0)`,
3. Mod-`m₂` period bounds and coprime dilation identities for `modQuadWeight`,
4. Constructive CRT candidate enumeration `quadSublatPairsOfDet` proving that for fixed
   `(z, u₀, R, q_d)` with `d = R * q_d`, at most `τ(R)² · τ(q_d)` pairs `(m, dv)` satisfy
   `dv ∈ quadSublats z m`, `dv.1 = d`, and `(q_d : ℤ) ∣ F1Int dv.2 u₀`,
5. Unweighted average bound `sum_Icc_zNsq_quadSublatWeight_le` over `1 ≤ n ≤ N₁`, and
6. Complete Regime 2 inner `x`-sublattice reduction `abs_regime2_discHyp_sub_quadWeight_slice_le`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Arithmetic Helpers, `modQuadWeight` Periodicity & CRT Multiplicity -/

lemma pow_add_eq_r2 {a : ℝ} {m n k : ℕ} (h : m + n = k) :
    a ^ m * a ^ n = a ^ k := by
  subst h; exact (pow_add a m n).symm

lemma pow_mul_eq_r2 {a : ℝ} {m n k : ℕ} (h : m * n = k) :
    (a ^ m) ^ n = a ^ k := by
  subst h; exact (pow_mul a m n).symm

/-- Pure `Real.exp` + nested `Real.sqrt` bound `(log (exp 32 * (3 R)))²⁴ ≤ 1600²⁴ · R^(1/64)`
for all `R ≥ 1` (zero `rpow`). -/
lemma log_exp32_mul_pow24_le_q64 {R : ℕ} (hR : 1 ≤ R) :
    (Real.log (Real.exp 32 * (3 * (R : ℝ)))) ^ 24 ≤
      ((1600 : ℝ) ^ 24) *
        Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (R : ℝ)))))) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
  set q64 := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (R : ℝ))))))
  have hq64_nn : 0 ≤ q64 := Real.sqrt_nonneg _
  have hq64_pow : q64 ^ 64 = (R : ℝ) := by
    have h64 : q64 ^ 64 = (((((q64 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    dsimp [q64]
    rw [h64,
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hR_pos.le]
  let y : ℝ := (1 / 1536 : ℝ) * Real.log (R : ℝ)
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp y := by
    have := Real.add_one_le_exp y; linarith only [hy_nn, this]
  have hy_le_exp : y ≤ Real.exp y := by
    have := Real.add_one_le_exp y; linarith only [this]
  have hlogR_le : Real.log (R : ℝ) ≤ 1536 * Real.exp y := by
    have : Real.log (R : ℝ) = 1536 * y := by dsimp [y]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hy_le_exp (by norm_num)
  have hexp24_eq : (Real.exp y) ^ 24 = q64 := by
    have hpow64 : ((Real.exp y) ^ 24) ^ 64 = q64 ^ 64 := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      have hmul : ((24 * 64 : ℕ) : ℝ) * y = Real.log (R : ℝ) := by
        dsimp [y]; ring
      rw [hmul, Real.exp_log hR_pos, hq64_pow]
    have hexp_nn : 0 ≤ (Real.exp y) ^ 24 := by positivity
    by_contra hne
    rcases lt_trichotomy ((Real.exp y) ^ 24) q64 with hlt | heq | hgt
    · exact (pow_lt_pow_left₀ hlt hexp_nn (by omega : 64 ≠ 0)).ne hpow64
    · exact hne heq
    · exact (pow_lt_pow_left₀ hgt hq64_nn (by omega : 64 ≠ 0)).ne' hpow64
  have hlog3 : Real.log 3 ≤ 2 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 :=
      (by norm_num : (3 : ℝ) ≤ 2 + 1).trans (Real.add_one_le_exp 2)
    calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
      _ = 2 := Real.log_exp 2
  have hlog_eq : Real.log (Real.exp 32 * (3 * (R : ℝ))) = 32 + Real.log 3 + Real.log (R : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 32).ne' (by positivity),
        Real.log_mul (by norm_num) hR_pos.ne', Real.log_exp]
    ring
  have hlog_le : Real.log (Real.exp 32 * (3 * (R : ℝ))) ≤ 1600 * Real.exp y := by
    rw [hlog_eq]
    linarith only [hlog3, hlogR_le, hexp_ge1]
  have hlog_nn : 0 ≤ Real.log (Real.exp 32 * (3 * (R : ℝ))) := by
    rw [hlog_eq]; linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3), hlogR_nn]
  calc (Real.log (Real.exp 32 * (3 * (R : ℝ)))) ^ 24
      ≤ (1600 * Real.exp y) ^ 24 := pow_le_pow_left₀ hlog_nn hlog_le 24
    _ = ((1600 : ℝ) ^ 24) * ((Real.exp y) ^ 24) := mul_pow 1600 (Real.exp y) 24
    _ = ((1600 : ℝ) ^ 24) * q64 := by rw [hexp24_eq]
/-- Exact `4`-factor `lcm` bound `∑_{d=1}^N τ(d)² / d ≤ (1 + log N)⁴`. -/
lemma sum_divisors_sq_div_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (((d.divisors.card : ℕ) : ℝ) ^ 2) / (d : ℝ)) ≤
      (1 + Real.log (N : ℝ)) ^ 4 := by
  let S : Finset (ℕ × (ℕ × ℕ)) :=
    (Finset.Icc 1 N).biUnion fun d =>
      (d.divisors ×ˢ d.divisors).image fun ab => (d, ab)
  have hlhs :
      (∑ d ∈ Finset.Icc 1 N, (((d.divisors.card : ℕ) : ℝ) ^ 2) / (d : ℝ)) =
        ∑ dab ∈ S, (1 : ℝ) / (dab.1 : ℝ) := by
    dsimp [S]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      dsimp only
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      push_cast; ring
    · intro d₁ _ d₂ _ hne
      unfold Function.onFun
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
      exact hne (congrArg Prod.fst h2).symm
  let Grid4 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
  let Φ (dab : ℕ × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
    let d := dab.1
    let a := dab.2.1
    let b := dab.2.2
    let g := Nat.gcd a b
    let a' := a / g
    let b' := b / g
    let c := d / (g * a' * b')
    ((g, a'), (b', c))
  have hΦ_props : ∀ dab ∈ S,
      Φ dab ∈ Grid4 ∧
      dab.2.1 = (Φ dab).1.1 * (Φ dab).1.2 ∧
      dab.2.2 = (Φ dab).1.1 * (Φ dab).2.1 ∧
      dab.1 = (Φ dab).1.1 * (Φ dab).1.2 * (Φ dab).2.1 * (Φ dab).2.2 := by
    intro ⟨d, ⟨a, b⟩⟩ hmem
    obtain ⟨d₀, hd₀, himg⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨⟨a₀, b₀⟩, hab₀, heq⟩ := Finset.mem_image.mp himg
    obtain ⟨hd0_eq, hab_eq⟩ := Prod.mk.inj heq
    obtain ⟨ha0_eq, hb0_eq⟩ := Prod.mk.inj hab_eq
    rw [hd0_eq] at hd₀ hab₀; rw [ha0_eq, hb0_eq] at hab₀
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd₀
    obtain ⟨ha_div, hb_div⟩ := Finset.mem_product.mp hab₀
    have ha_dvd : a ∣ d := (Nat.mem_divisors.mp ha_div).1
    have hb_dvd : b ∣ d := (Nat.mem_divisors.mp hb_div).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd hd1
    have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hb_dvd hd1
    set g := Nat.gcd a b
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left b ha_pos
    set a' := a / g
    set b' := b / g
    have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)) hg_pos
    have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right a b)) hg_pos
    have hlcm_eq : g * a' * b' = Nat.lcm a b := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (g * a' * b') = (g * a') * (g * b') := by ring
        _ = a * b := by rw [ha_eq, hb_eq]
        _ = g * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
    have hlcm_dvd : g * a' * b' ∣ d := by
      rw [hlcm_eq]; exact Nat.lcm_dvd ha_dvd hb_dvd
    set c := d / (g * a' * b')
    have hd_eq : g * a' * b' * c = d := Nat.mul_div_cancel' hlcm_dvd
    have hc_pos : 1 ≤ c :=
      Nat.div_pos (Nat.le_of_dvd hd1 hlcm_dvd)
        (Nat.mul_pos (Nat.mul_pos hg_pos ha'_pos) hb'_pos)
    have hg_N : g ≤ N := (Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)).trans
      ((Nat.le_of_dvd hd1 ha_dvd).trans hdN)
    have ha'_N : a' ≤ N := (Nat.div_le_self a g).trans ((Nat.le_of_dvd hd1 ha_dvd).trans hdN)
    have hb'_N : b' ≤ N := (Nat.div_le_self b g).trans ((Nat.le_of_dvd hd1 hb_dvd).trans hdN)
    have hc_N : c ≤ N := (Nat.div_le_self d _).trans hdN
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_N⟩, Finset.mem_Icc.mpr ⟨ha'_pos, ha'_N⟩⟩,
       Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb'_pos, hb'_N⟩, Finset.mem_Icc.mpr ⟨hc_pos, hc_N⟩⟩⟩,
      ha_eq.symm, hb_eq.symm, hd_eq.symm⟩
  have hΦ_inj : Set.InjOn Φ (S : Set (ℕ × (ℕ × ℕ))) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, ha1, hb1, hd1⟩ := hΦ_props x₁ hx₁
    obtain ⟨_, ha2, hb2, hd2⟩ := hΦ_props x₂ hx₂
    rcases x₁ with ⟨d₁, a₁, b₁⟩
    rcases x₂ with ⟨d₂, a₂, b₂⟩
    dsimp only at ha1 hb1 hd1 ha2 hb2 hd2
    rw [heq] at ha1 hb1 hd1
    exact Prod.ext (hd1.trans hd2.symm) (Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm))
  have hΦ_sub : S.image Φ ⊆ Grid4 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hΦ_props x hx).1
  let wt (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
    ((1 : ℝ) / (q.1.1 : ℝ)) * ((1 : ℝ) / (q.1.2 : ℝ)) *
      ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ))
  have hsum_eq : (∑ dab ∈ S, (1 : ℝ) / (dab.1 : ℝ)) = ∑ q ∈ S.image Φ, wt q := by
    rw [Finset.sum_image hΦ_inj]
    refine Finset.sum_congr rfl fun dab hdab => ?_
    obtain ⟨_, _, _, hd_eq⟩ := hΦ_props dab hdab
    dsimp only [wt]
    rw [hd_eq]; push_cast; ring
  have hgrid_eq : (∑ q ∈ Grid4, wt q) = (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ 4 := by
    set S1 : ℝ := ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
    have h2 : (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) = S1 ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [S1]; ring
    dsimp only [Grid4, wt]
    rw [Finset.sum_product]
    have houter :
        (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ∑ r ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) * ((1 : ℝ) / (r.1 : ℝ)) * ((1 : ℝ) / (r.2 : ℝ))) =
        (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) *
        (∑ r ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ((1 : ℝ) / (r.1 : ℝ)) * ((1 : ℝ) / (r.2 : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [houter, h2]; ring
  rw [hlhs, hsum_eq]
  calc (∑ q ∈ S.image Φ, wt q)
      ≤ ∑ q ∈ Grid4, wt q :=
        Finset.sum_le_sum_of_subset_of_nonneg hΦ_sub (fun q _ _ => by dsimp [wt]; positivity)
    _ = (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ 4 := hgrid_eq
    _ ≤ (1 + Real.log (N : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (sum_inv_Icc_le_one_add_log hN) 4

/-- Swapped divisor-square harmonic bound:
`∑_{ℓ = 1}^L (1 / ℓ) ∑_{g ∣ ℓ} τ(g)² ≤ (1 + log L)⁵`. -/
lemma sum_inv_mul_sum_divisors_sq_le {L : ℕ} (hL : 1 ≤ L) :
    (∑ ℓ ∈ Finset.Icc 1 L,
        ((1 : ℝ) / (ℓ : ℝ)) *
          (∑ g ∈ ℓ.divisors, (((g.divisors.card : ℕ) : ℝ) ^ 2))) ≤
      (1 + Real.log (L : ℝ)) ^ 5 := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 L).biUnion fun ℓ =>
      ℓ.divisors.image fun g => (g, ℓ / g)
  have hlhs :
      (∑ ℓ ∈ Finset.Icc 1 L,
          ((1 : ℝ) / (ℓ : ℝ)) *
            (∑ g ∈ ℓ.divisors, (((g.divisors.card : ℕ) : ℝ) ^ 2))) =
        ∑ gm ∈ S, ((((gm.1.divisors.card : ℕ) : ℝ) ^ 2) / (gm.1 : ℝ)) * ((1 : ℝ) / (gm.2 : ℝ)) := by
    dsimp [S]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      rw [Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun g hg => ?_
        have hg_dvd : g ∣ ℓ := (Nat.mem_divisors.mp hg).1
        have hmul : g * (ℓ / g) = ℓ := Nat.mul_div_cancel' hg_dvd
        conv_lhs => rw [← hmul]
        push_cast; ring
      · intro g₁ _ g₂ _ heq
        exact (Prod.mk.inj heq).1
    · intro ℓ₁ h1 ℓ₂ h2 hne
      unfold Function.onFun
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_image.mp hx2
      obtain ⟨hg_eq, hq_eq⟩ := Prod.mk.inj heq
      rw [hg_eq] at hg₂ hq_eq
      have hmul1 : g₁ * (ℓ₁ / g₁) = ℓ₁ := Nat.mul_div_cancel' (Nat.mem_divisors.mp hg₁).1
      have hmul2 : g₁ * (ℓ₂ / g₁) = ℓ₂ := Nat.mul_div_cancel' (Nat.mem_divisors.mp hg₂).1
      exact hne (by rw [← hmul1, ← hq_eq, hmul2])
  have hS_sub : S ⊆ Finset.Icc 1 L ×ˢ Finset.Icc 1 L := by
    intro gm hgm
    obtain ⟨ℓ, hℓ, himg⟩ := Finset.mem_biUnion.mp hgm
    obtain ⟨hℓ1, hℓL⟩ := Finset.mem_Icc.mp hℓ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp himg
    have hg_dvd : g ∣ ℓ := (Nat.mem_divisors.mp hg).1
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd hℓ1
    have hgL : g ≤ L := (Nat.le_of_dvd hℓ1 hg_dvd).trans hℓL
    have hq1 : 1 ≤ ℓ / g := Nat.div_pos (Nat.le_of_dvd hℓ1 hg_dvd) hg1
    have hqL : ℓ / g ≤ L := (Nat.div_le_self ℓ g).trans hℓL
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgL⟩, Finset.mem_Icc.mpr ⟨hq1, hqL⟩⟩
  rw [hlhs]
  calc (∑ gm ∈ S, ((((gm.1.divisors.card : ℕ) : ℝ) ^ 2) / (gm.1 : ℝ)) * ((1 : ℝ) / (gm.2 : ℝ)))
      ≤ ∑ gm ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L,
          ((((gm.1.divisors.card : ℕ) : ℝ) ^ 2) / (gm.1 : ℝ)) * ((1 : ℝ) / (gm.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
    _ = (∑ g ∈ Finset.Icc 1 L, (((g.divisors.card : ℕ) : ℝ) ^ 2) / (g : ℝ)) *
          (∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ((1 + Real.log (L : ℝ)) ^ 4) * (1 + Real.log (L : ℝ)) :=
        mul_le_mul (sum_divisors_sq_div_Icc_le hL) (sum_inv_Icc_le_one_add_log hL)
          (Finset.sum_nonneg fun _ _ => by positivity)
          (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hL))) 4)
    _ = (1 + Real.log (L : ℝ)) ^ 5 := by ring

/-- Pointwise bound `modQuadWeight m₂ z ≤ m₂` for all `m₂ ≥ 1` and `z ∈ ℤ²`. -/
lemma modQuadWeight_le_self {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (z : ℤ × ℤ) :
    modQuadWeight m₂ z ≤ (m₂ : ℝ) := by
  let u₀ : ℕ × ℕ := (intModNat m₂ z.1, intModNat m₂ z.2)
  have hu₀_mem : u₀ ∈ Finset.range m₂ ×ˢ Finset.range m₂ :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (intModNat_lt hm₂ z.1),
      Finset.mem_range.mpr (intModNat_lt hm₂ z.2)⟩
  have hper : modQuadWeight m₂ z = modQuadWeight m₂ ((u₀.1 : ℤ), (u₀.2 : ℤ)) :=
    modQuadWeight_periodic hm₂ (dvd_sub_intModNat hm₂ z.1) (dvd_sub_intModNat hm₂ z.2)
  have hprod_le1 : (∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1 := by
    refine Finset.induction_on m₂.primeFactors le_rfl fun p s hp ih => ?_
    rw [Finset.prod_insert hp]
    have hp1 : (1 - 1 / ((p : ℝ) ^ 2)) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
      linarith
    have hs_nn : 0 ≤ ∏ q ∈ s, (1 - 1 / ((q : ℝ) ^ 2)) := by
      refine Finset.prod_nonneg fun q _ => ?_
      rcases eq_zero_or_pos q with rfl | hq_pos
      · norm_num
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq_pos)
        have : 1 / ((q : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hq1
        linarith
    exact (mul_le_mul hp1 ih hs_nn zero_le_one).trans (by norm_num)
  rw [hper]
  calc modQuadWeight m₂ ((u₀.1 : ℤ), (u₀.2 : ℤ))
      ≤ ∑ u ∈ Finset.range m₂ ×ˢ Finset.range m₂, modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ)) :=
        Finset.single_le_sum (f := fun u : ℕ × ℕ => modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ))) (fun u _ => modQuadWeight_nonneg m₂ _) hu₀_mem
    _ = (m₂ : ℝ) * ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2)) :=
        sum_modQuadWeight_period_eq hm₂
    _ ≤ (m₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (Nat.cast_nonneg m₂)
    _ = (m₂ : ℝ) := mul_one _

/-- If `¬ Nat.Coprime ℓ m₂`, then `modQuadWeight m₂ (ℓ • z') = 0` identically. -/
lemma modQuadWeight_smul_eq_zero_of_not_coprime {m₂ ℓ : ℕ} (hm₂ : 1 ≤ m₂)
    (hnot : ¬ Nat.Coprime ℓ m₂) (z' : ℤ × ℤ) :
    modQuadWeight m₂ (((ℓ : ℤ) * z'.1, (ℓ : ℤ) * z'.2)) = 0 := by
  have hg_ne1 : Nat.gcd ℓ m₂ ≠ 1 := hnot
  have hg_pos : 1 ≤ Nat.gcd ℓ m₂ := Nat.gcd_pos_of_pos_right ℓ hm₂
  set p := (Nat.gcd ℓ m₂).minFac
  have hp_pr : p.Prime := Nat.minFac_prime hg_ne1
  have hp_g : p ∣ Nat.gcd ℓ m₂ := Nat.minFac_dvd _
  have hp_ℓ : p ∣ ℓ := hp_g.trans (Nat.gcd_dvd_left ℓ m₂)
  have hp_m₂ : p ∣ m₂ := hp_g.trans (Nat.gcd_dvd_right ℓ m₂)
  have hp_mem : p ∈ m₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_m₂, by omega⟩
  unfold modQuadWeight
  refine Finset.prod_eq_zero hp_mem ?_
  set a := m₂.factorization p
  have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) hp_m₂
  set Q := p ^ a
  have hQ1 : 1 ≤ Q := Nat.one_le_pow a p hp_pr.pos
  have hp_Q : (p : ℤ) ∣ (Q : ℤ) := by
    dsimp [Q]; exact_mod_cast dvd_pow_self p (by omega : a ≠ 0)
  have hdvd_mod : ∀ w : ℤ, p ∣ intModNat Q ((ℓ : ℤ) * w) := by
    intro w
    have h1 : (p : ℤ) ∣ ((ℓ : ℤ) * w) :=
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hp_ℓ) w
    have h2 : (p : ℤ) ∣ (((ℓ : ℤ) * w) - (intModNat Q ((ℓ : ℤ) * w) : ℤ)) :=
      hp_Q.trans (dvd_sub_intModNat hQ1 ((ℓ : ℤ) * w))
    have h3 : (p : ℤ) ∣ (intModNat Q ((ℓ : ℤ) * w) : ℤ) := by
      simpa using dvd_sub h1 h2
    exact Int.ofNat_dvd.mp h3
  have hnot_prim : ¬ isPPPrimNat p
      (intModNat Q ((ℓ : ℤ) * z'.1), intModNat Q ((ℓ : ℤ) * z'.2)) := by
    unfold isPPPrimNat
    exact not_not.mpr ⟨hdvd_mod z'.1, hdvd_mod z'.2⟩
  unfold ppModWeightNat
  dsimp only
  simp only [hnot_prim, ↓reduceIte]

/-- Coprime dilation invariance of the `m₂ × m₂` period sum of `modQuadWeight m₂`. -/
lemma sum_modQuadWeight_smul_period_eq {m₂ ℓ : ℕ} (hm₂ : 1 ≤ m₂)
    (hcop : Nat.Coprime ℓ m₂) :
    (∑ u ∈ Finset.range m₂ ×ˢ Finset.range m₂,
        modQuadWeight m₂ (((ℓ : ℤ) * (u.1 : ℤ), (ℓ : ℤ) * (u.2 : ℤ)))) =
      (m₂ : ℝ) * ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2)) := by
  rw [← sum_modQuadWeight_period_eq hm₂]
  refine Finset.sum_bij
    (fun u _ => (intModNat m₂ ((ℓ : ℤ) * (u.1 : ℤ)), intModNat m₂ ((ℓ : ℤ) * (u.2 : ℤ))))
    ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (intModNat_lt hm₂ ((ℓ : ℤ) * (u.1 : ℤ))),
      Finset.mem_range.mpr (intModNat_lt hm₂ ((ℓ : ℤ) * (u.2 : ℤ)))⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨h11, h12⟩ := Finset.mem_product.mp hu₁
    obtain ⟨h21, h22⟩ := Finset.mem_product.mp hu₂
    have hcoord : ∀ a b : ℕ, a < m₂ → b < m₂ →
        intModNat m₂ ((ℓ : ℤ) * (a : ℤ)) = intModNat m₂ ((ℓ : ℤ) * (b : ℤ)) → a = b := by
      intro a b ha hb hmod_eq
      have hd1 := dvd_sub_intModNat hm₂ ((ℓ : ℤ) * (a : ℤ))
      have hd2 := dvd_sub_intModNat hm₂ ((ℓ : ℤ) * (b : ℤ))
      rw [hmod_eq] at hd1
      have hdiff : (m₂ : ℤ) ∣ ((ℓ : ℤ) * ((a : ℤ) - (b : ℤ))) := by
        have := dvd_sub hd1 hd2
        convert this using 1; ring
      have hnat : m₂ ∣ ℓ * ((a : ℤ) - (b : ℤ)).natAbs := by
        have h' := Int.ofNat_dvd_left.mp hdiff
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
      have hd_abs : m₂ ∣ ((a : ℤ) - (b : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hnat
      have hlt_abs : ((a : ℤ) - (b : ℤ)).natAbs < m₂ := by omega
      by_cases h0 : ((a : ℤ) - (b : ℤ)).natAbs = 0
      · omega
      · exfalso
        exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd_abs) hlt_abs
    exact Prod.ext
      (hcoord u₁.1 u₂.1 (Finset.mem_range.mp h11) (Finset.mem_range.mp h21) (congrArg Prod.fst heq))
      (hcoord u₁.2 u₂.2 (Finset.mem_range.mp h12) (Finset.mem_range.mp h22) (congrArg Prod.snd heq))
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
    let a_inv : ℤ := Int.gcdA (ℓ : ℤ) (m₂ : ℤ)
    have hbez : (ℓ : ℤ) * a_inv + (m₂ : ℤ) * Int.gcdB (ℓ : ℤ) (m₂ : ℤ) = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (ℓ : ℤ) (m₂ : ℤ)
      have h2 : Int.gcd (ℓ : ℤ) (m₂ : ℤ) = 1 := by
        rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop
      rw [h2, Nat.cast_one] at h1; exact h1.symm
    let u : ℕ × ℕ := (intModNat m₂ (a_inv * (v.1 : ℤ)), intModNat m₂ (a_inv * (v.2 : ℤ)))
    refine ⟨u, Finset.mem_product.mpr ⟨Finset.mem_range.mpr (intModNat_lt hm₂ _),
      Finset.mem_range.mpr (intModNat_lt hm₂ _)⟩, ?_⟩
    have hinv_coord : ∀ c : ℕ, c < m₂ →
        intModNat m₂ ((ℓ : ℤ) * (intModNat m₂ (a_inv * (c : ℤ)) : ℤ)) = c := by
      intro c hc
      conv_rhs => rw [← intModNat_natCast_of_lt hc]
      refine intModNat_eq_of_dvd_sub hm₂ ?_
      rcases dvd_sub_intModNat hm₂ (a_inv * (c : ℤ)) with ⟨q, hq⟩
      have hmod_eq : (intModNat m₂ (a_inv * (c : ℤ)) : ℤ) = a_inv * (c : ℤ) - (m₂ : ℤ) * q := by
        linarith
      rw [hmod_eq]
      refine ⟨-(c : ℤ) * Int.gcdB (ℓ : ℤ) (m₂ : ℤ) - (ℓ : ℤ) * q, ?_⟩
      calc (ℓ : ℤ) * (a_inv * (c : ℤ) - (m₂ : ℤ) * q) - (c : ℤ)
          = (c : ℤ) * ((ℓ : ℤ) * a_inv - 1) - (m₂ : ℤ) * ((ℓ : ℤ) * q) := by ring
        _ = (c : ℤ) * (-((m₂ : ℤ) * Int.gcdB (ℓ : ℤ) (m₂ : ℤ))) - (m₂ : ℤ) * ((ℓ : ℤ) * q) := by
            have : (ℓ : ℤ) * a_inv - 1 = -((m₂ : ℤ) * Int.gcdB (ℓ : ℤ) (m₂ : ℤ)) := by
              linarith only [hbez]
            rw [this]
        _ = (m₂ : ℤ) * (-(c : ℤ) * Int.gcdB (ℓ : ℤ) (m₂ : ℤ) - (ℓ : ℤ) * q) := by ring
    exact Prod.ext (hinv_coord v.1 (Finset.mem_range.mp hv1))
      (hinv_coord v.2 (Finset.mem_range.mp hv2))
  · intro u _
    exact modQuadWeight_periodic hm₂
      (dvd_sub_intModNat hm₂ ((ℓ : ℤ) * (u.1 : ℤ)))
      (dvd_sub_intModNat hm₂ ((ℓ : ℤ) * (u.2 : ℤ)))

/-- Period-tiling bound on `intBox2 Z_hi`: when `1 ≤ m₂ ≤ Z_hi`,
`∑_{z ∈ intBox2 Z_hi} modQuadWeight m₂ z ≤ 16 Z_hi² / m₂` (zero divisor factors!). -/
lemma sum_intBox2_modQuadWeight_le {m₂ Z_hi : ℕ} (hm₂ : 1 ≤ m₂) (hle : m₂ ≤ Z_hi) :
    (∑ z ∈ intBox2 Z_hi, modQuadWeight m₂ z) ≤ (16 * ((Z_hi : ℝ) ^ 2)) / (m₂ : ℝ) := by
  let K : ℕ := Z_hi / m₂
  have hK1 : 1 ≤ K := Nat.div_pos hle hm₂
  let Q_box : Finset (ℤ × ℤ) :=
    Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ)
  let R_box : Finset (ℕ × ℕ) := Finset.range m₂ ×ˢ Finset.range m₂
  let Φ (z : ℤ × ℤ) : (ℤ × ℤ) × (ℕ × ℕ) :=
    ((z.1 / (m₂ : ℤ), z.2 / (m₂ : ℤ)), (intModNat m₂ z.1, intModNat m₂ z.2))
  have hm₂_z : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
  have hdecomp : ∀ x : ℤ, (m₂ : ℤ) * (x / (m₂ : ℤ)) + (intModNat m₂ x : ℤ) = x := by
    intro x
    unfold intModNat
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x hm₂_z.ne'), add_comm]
    exact Int.emod_add_mul_ediv x (m₂ : ℤ)
  have hΦ_maps : (intBox2 Z_hi).image Φ ⊆ Q_box ×ˢ R_box := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz_norm := mem_intBox2_iff.mp hz
    have h1_abs : z.1.natAbs ≤ Z_hi := (le_max_left _ _).trans hz_norm
    have h2_abs : z.2.natAbs ≤ Z_hi := (le_max_right _ _).trans hz_norm
    have hq_mem : ∀ x : ℤ, x.natAbs ≤ Z_hi →
        x / (m₂ : ℤ) ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) := by
      intro x hx
      have hlo : -(Z_hi : ℤ) ≤ x := by omega
      have hhi : x ≤ (Z_hi : ℤ) := by omega
      have hdiv_eq := hdecomp x
      have hr_nn : (0 : ℤ) ≤ (intModNat m₂ x : ℤ) := Nat.cast_nonneg _
      have hr_lt : (intModNat m₂ x : ℤ) < (m₂ : ℤ) := by exact_mod_cast intModNat_lt hm₂ x
      have hZ_lt : (Z_hi : ℤ) < (m₂ : ℤ) * ((K + 1 : ℕ) : ℤ) := by
        dsimp [K]
        have hlt_nat : Z_hi < m₂ * (Z_hi / m₂ + 1) := by
          have h1 := Nat.mod_add_div Z_hi m₂
          have h2 := Nat.mod_lt Z_hi (by omega : 0 < m₂)
          linarith
        exact_mod_cast hlt_nat
      have hK_mul : (m₂ : ℤ) * (K : ℤ) ≤ (Z_hi : ℤ) := by
        dsimp [K]; exact_mod_cast Nat.mul_div_le Z_hi m₂
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra hlt_q
        push Not at hlt_q
        have hq_le : x / (m₂ : ℤ) ≤ -((K + 1 : ℕ) : ℤ) - 1 := by omega
        have hm_le : (m₂ : ℤ) * (x / (m₂ : ℤ)) ≤ (m₂ : ℤ) * (-((K + 1 : ℕ) : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left hq_le hm₂_z.le
        linarith
      · by_contra hgt_q
        push Not at hgt_q
        have hq_ge : (K : ℤ) + 1 ≤ x / (m₂ : ℤ) := by omega
        have hm_ge : (m₂ : ℤ) * ((K : ℤ) + 1) ≤ (m₂ : ℤ) * (x / (m₂ : ℤ)) :=
          mul_le_mul_of_nonneg_left hq_ge hm₂_z.le
        push_cast at hZ_lt
        linarith
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hq_mem z.1 h1_abs, hq_mem z.2 h2_abs⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr (intModNat_lt hm₂ z.1),
         Finset.mem_range.mpr (intModNat_lt hm₂ z.2)⟩⟩
  have hΦ_inj : Set.InjOn Φ (intBox2 Z_hi : Set (ℤ × ℤ)) := by
    intro z₁ _ z₂ _ heq
    have hq_eq := congrArg Prod.fst heq
    have hr_eq := congrArg Prod.snd heq
    dsimp only [Φ] at hq_eq hr_eq
    have hq1 : z₁.1 / (m₂ : ℤ) = z₂.1 / (m₂ : ℤ) := congrArg Prod.fst hq_eq
    have hq2 : z₁.2 / (m₂ : ℤ) = z₂.2 / (m₂ : ℤ) := congrArg Prod.snd hq_eq
    have hr1 : intModNat m₂ z₁.1 = intModNat m₂ z₂.1 := congrArg Prod.fst hr_eq
    have hr2 : intModNat m₂ z₁.2 = intModNat m₂ z₂.2 := congrArg Prod.snd hr_eq
    have h1 : z₁.1 = z₂.1 := by
      rw [← hdecomp z₁.1, ← hdecomp z₂.1, hq1, hr1]
    have h2 : z₁.2 = z₂.2 := by
      rw [← hdecomp z₁.2, ← hdecomp z₂.2, hq2, hr2]
    exact Prod.ext h1 h2
  have hlhs : (∑ z ∈ intBox2 Z_hi, modQuadWeight m₂ z) =
      ∑ qr ∈ (intBox2 Z_hi).image Φ, modQuadWeight m₂ ((qr.2.1 : ℤ), (qr.2.2 : ℤ)) := by
    rw [Finset.sum_image hΦ_inj]
    refine Finset.sum_congr rfl fun z _ =>
      modQuadWeight_periodic hm₂ (dvd_sub_intModNat hm₂ z.1) (dvd_sub_intModNat hm₂ z.2)
  have hQ_card : (Q_box.card : ℝ) ≤ (4 * (Z_hi : ℝ) / (m₂ : ℝ)) ^ 2 := by
    have hI_card : (Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ)).card = 2 * K + 2 := by
      rw [Int.card_Icc]; omega
    have hK_r : (K : ℝ) ≤ (Z_hi : ℝ) / (m₂ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp [K]
      have : K * m₂ ≤ Z_hi := Nat.div_mul_le_self Z_hi m₂
      exact_mod_cast this
    have h2K2 : ((2 * K + 2 : ℕ) : ℝ) ≤ 4 * (Z_hi : ℝ) / (m₂ : ℝ) := by
      have h1 : 2 * K + 2 ≤ 4 * K := by omega
      calc ((2 * K + 2 : ℕ) : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by exact_mod_cast h1
        _ = 4 * (K : ℝ) := by push_cast; ring
        _ ≤ 4 * ((Z_hi : ℝ) / (m₂ : ℝ)) := mul_le_mul_of_nonneg_left hK_r (by norm_num)
        _ = 4 * (Z_hi : ℝ) / (m₂ : ℝ) := by ring
    have hQ_eq : Q_box.card = (2 * K + 2) * (2 * K + 2) := by
      change (Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) ×ˢ
        Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ)).card = _
      rw [Finset.card_product, hI_card]
    rw [hQ_eq, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2K2 2
  have hR_sum : (∑ u ∈ R_box, modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ))) ≤ (m₂ : ℝ) := by
    have hprod_le1 : (∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1 := by
      refine Finset.induction_on m₂.primeFactors le_rfl fun p s hp ih => ?_
      rw [Finset.prod_insert hp]
      have hp1 : (1 - 1 / ((p : ℝ) ^ 2)) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
        linarith
      have hs_nn : 0 ≤ ∏ q ∈ s, (1 - 1 / ((q : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg fun q _ => ?_
        rcases eq_zero_or_pos q with rfl | hq_pos
        · norm_num
        · have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq_pos)
          have : 1 / ((q : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hq1
          linarith
      exact (mul_le_mul hp1 ih hs_nn zero_le_one).trans (by norm_num)
    dsimp [R_box]
    rw [sum_modQuadWeight_period_eq hm₂]
    exact (mul_le_mul_of_nonneg_left hprod_le1 (Nat.cast_nonneg m₂)).trans_eq (mul_one _)
  rw [hlhs]
  have hm₂_r : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
  calc (∑ qr ∈ (intBox2 Z_hi).image Φ, modQuadWeight m₂ ((qr.2.1 : ℤ), (qr.2.2 : ℤ)))
      ≤ ∑ qr ∈ Q_box ×ˢ R_box, modQuadWeight m₂ ((qr.2.1 : ℤ), (qr.2.2 : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hΦ_maps (fun _ _ _ => modQuadWeight_nonneg m₂ _)
    _ = (Q_box.card : ℝ) * (∑ u ∈ R_box, modQuadWeight m₂ ((u.1 : ℤ), (u.2 : ℤ))) := by
        rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 * (Z_hi : ℝ) / (m₂ : ℝ)) ^ 2) * (m₂ : ℝ) :=
        mul_le_mul hQ_card hR_sum
          (Finset.sum_nonneg fun _ _ => modQuadWeight_nonneg m₂ _) (sq_nonneg _)
    _ = (16 * ((Z_hi : ℝ) ^ 2)) / (m₂ : ℝ) := by field_simp [hm₂_r.ne']; ring
/-- Powerset injection `2^(#S) ≤ τ(n)` for any subset `S ⊆ n.primeFactors` (`1 ≤ n`). -/
lemma two_pow_card_le_divisors_card {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) :
    2 ^ S.card ≤ n.divisors.card := by
  have hpr : ∀ p ∈ S, p.Prime ∧ p ∣ n := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hS hp), Nat.dvd_of_mem_primeFactors (hS hp)⟩
  have hprod_dvd : ∀ A : Finset ℕ, A ⊆ S → (∏ p ∈ A, p) ∣ n := by
    intro A hAS
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p B hpB ih =>
      rw [Finset.prod_insert hpB]
      have hpS : p ∈ S := hAS (Finset.mem_insert_self p B)
      have hBS : B ⊆ S := fun q hq => hAS (Finset.mem_insert_of_mem hq)
      have hp_prime : p.Prime := (hpr p hpS).1
      have hcop : Nat.Coprime p (∏ q ∈ B, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime : q.Prime := (hpr q (hBS hq)).1
        exact hp_prime.coprime_iff_not_dvd.mpr fun hdv =>
          hpB ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hdv ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd (hpr p hpS).2 (ih hBS)
  have hmaps : ∀ A ∈ S.powerset, (∏ p ∈ A, p) ∈ n.divisors := by
    intro A hA
    exact Nat.mem_divisors.mpr ⟨hprod_dvd A (Finset.mem_powerset.mp hA), by omega⟩
  have hinj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (S.powerset : Set (Finset ℕ)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have h1S : A₁ ⊆ S := Finset.mem_powerset.mp hA₁
    have h2S : A₂ ⊆ S := Finset.mem_powerset.mp hA₂
    have hsub : ∀ X Y : Finset ℕ, X ⊆ S → Y ⊆ S →
        (∏ p ∈ X, p) = (∏ q ∈ Y, q) → X ⊆ Y := by
      intro X Y hXS hYS hpeq p hpX
      have hp_prime : p.Prime := (hpr p (hXS hpX)).1
      have hdvd : p ∣ ∏ q ∈ Y, q := hpeq ▸ Finset.dvd_prod_of_mem _ hpX
      obtain ⟨q, hqY, hpq⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hdvd
      have hq_prime : q.Prime := (hpr q (hYS hqY)).1
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hqY
    exact Finset.Subset.antisymm (hsub A₁ A₂ h1S h2S heq) (hsub A₂ A₁ h2S h1S heq.symm)
  calc 2 ^ S.card = S.powerset.card := (Finset.card_powerset S).symm
    _ ≤ n.divisors.card := Finset.card_le_card_of_injOn _ hmaps hinj

/-- Every `(d, v)` satisfying `IsQuadCyclicSublat z m (d, v)` (`1 ≤ m`) has the exact same prime
factors as `m`. -/
lemma primeFactors_dv_eq_of_isQuadCyclicSublat {z : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    {dv : ℕ × (ℤ × ℤ)} (hsub : IsQuadCyclicSublat z m dv) :
    dv.1.primeFactors = m.primeFactors := by
  have hd1 : 1 ≤ dv.1 := hsub.1
  ext p
  simp only [Nat.mem_primeFactors]
  refine ⟨fun ⟨hp, hpd, _⟩ => ⟨hp, hpd.trans hsub.2.1, by omega⟩,
    fun ⟨hp, hpm, _⟩ => ⟨hp, hsub.2.2.1 p hp hpm, by omega⟩⟩

/-- For any prime `p`, exponent `r : ℕ`, and `c : ℤ` coprime to `p`,
`{t ∈ ZMod (p ^ r) | t ^ 2 = c}` has cardinality at most `4`. -/
private lemma card_zmodSqrts_prime_pow_le_four {c : ℤ} {p r : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime p c.natAbs) :
    (zmodSqrts c (p ^ r)).card ≤ 4 := by
  by_cases hr0 : r = 0
  · subst hr0; rw [pow_zero]; unfold zmodSqrts; simp
    exact (Finset.card_filter_le _ _).trans (by simp)
  · by_cases hp2 : p = 2
    · subst hp2
      rcases r with _ | _ | k'
      · contradiction
      · rw [show 2 ^ (0 + 1) = 2 from rfl]; unfold zmodSqrts; simp
        exact (Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, ZMod.card 2]; norm_num)
      · set m := k' + 2
        have hpr0 : 2 ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        let _ : NeZero (2 ^ m) := ⟨hpr0⟩
        unfold zmodSqrts
        simp only [hpr0, ↓reduceDIte]
        set F := (Finset.univ : Finset (ZMod (2 ^ m))).filter fun t => t ^ 2 = (c : ZMod (2 ^ m))
        by_cases hne : F.Nonempty
        · obtain ⟨t₀, ht₀⟩ := hne
          have ht₀_sq : t₀ ^ 2 = (c : ZMod (2 ^ m)) := (Finset.mem_filter.mp ht₀).2
          let h : ℕ := 2 ^ (k' + 1)
          let hz : ZMod (2 ^ m) := (h : ZMod (2 ^ m))
          have hsub : F ⊆ ({t₀, t₀ + hz, -t₀, -t₀ + hz} : Finset (ZMod (2 ^ m))) := by
            intro t ht
            have ht_sq : t ^ 2 = (c : ZMod (2 ^ m)) := (Finset.mem_filter.mp ht).2
            have hdvd_int : ((2 ^ m : ℕ) : ℤ) ∣
                ((t.val : ℤ) - (t₀.val : ℤ)) * ((t.val : ℤ) + (t₀.val : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
              have hdiff : (t - t₀) * (t + t₀) = 0 := by
                calc (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
                  _ = 0 := by rw [ht_sq, ht₀_sq, sub_self]
              simpa [ZMod.natCast_zmod_val] using hdiff
            have ht₀_odd : ¬ ((2 : ℤ) ∣ (t₀.val : ℤ)) := by
              intro h2t0
              have h2_pk : (2 : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
                dsimp [m]; exact_mod_cast dvd_pow_self 2 (by omega)
              have hdiff_c : ((2 ^ m : ℕ) : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [ht₀_sq]
              have h2c : (2 : ℤ) ∣ c := by
                have h1' := h2_pk.trans hdiff_c
                have h2' : (2 : ℤ) ∣ (t₀.val : ℤ) ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h2t0 _
                simpa using dvd_sub h2' h1'
              have : 2 ∣ Nat.gcd 2 c.natAbs := Nat.dvd_gcd (dvd_refl 2) (Int.ofNat_dvd_left.mp h2c)
              rw [hcop.gcd_eq_one] at this; omega
            have hnot4 : ¬ ((4 : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) ∧
                (4 : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))) := by
              rintro ⟨h1, h2⟩
              have h4_2t0 : (4 : ℤ) ∣ 2 * (t₀.val : ℤ) := by
                have := dvd_sub h2 h1; convert this using 1; ring
              rcases h4_2t0 with ⟨q, hq⟩
              exact ht₀_odd ⟨2 * q, by omega⟩
            have hdvd_h : ∀ A B : ℤ, ¬ ((4 : ℤ) ∣ B) →
                ((2 ^ m : ℕ) : ℤ) ∣ A * B → ((h : ℕ) : ℤ) ∣ A := by
              intro A B hn4 hAB
              by_cases h2B : (2 : ℤ) ∣ B
              · rcases h2B with ⟨B', rfl⟩
                have hodd_B' : ¬ ((2 : ℤ) ∣ B') := fun ⟨q, hq⟩ => hn4 ⟨q, by rw [hq]; ring⟩
                have hcop_B' : Nat.Coprime h B'.natAbs := by
                  dsimp [h]
                  refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv => hodd_B' ?_).pow_left _
                  exact Int.ofNat_dvd_left.mpr hdv
                have hAB' : ((h : ℕ) : ℤ) ∣ A * B' := by
                  rcases hAB with ⟨q, hq⟩
                  refine ⟨q, ?_⟩
                  have h2m : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by
                    dsimp [m, h]; push_cast; ring
                  rw [h2m] at hq
                  linarith
                have hnat : h ∣ A.natAbs * B'.natAbs := by
                  rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hAB'
                exact Int.ofNat_dvd_left.mpr (hcop_B'.dvd_of_dvd_mul_right hnat)
              · have hcop_B : Nat.Coprime (2 ^ m) B.natAbs := by
                  refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv => h2B ?_).pow_left m
                  exact Int.ofNat_dvd_left.mpr hdv
                have hnat : 2 ^ m ∣ A.natAbs * B.natAbs := by
                  rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hAB
                have hd1 : ((2 ^ m : ℕ) : ℤ) ∣ A :=
                  Int.ofNat_dvd_left.mpr (hcop_B.dvd_of_dvd_mul_right hnat)
                have hd0 : ((h : ℕ) : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
                  dsimp [h, m]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : k' + 1 ≤ k' + 2)
                exact hd0.trans hd1
            have hzmod_two_vals : ∀ U : ℤ, ((h : ℕ) : ℤ) ∣ U →
                (U : ZMod (2 ^ m)) = 0 ∨ (U : ZMod (2 ^ m)) = hz := by
              intro U ⟨q, hq⟩
              rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
              · left
                rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
                let r' : ℤ := q / 2
                have hq2 : 2 * r' = q := by dsimp [r']; omega
                refine ⟨r', ?_⟩
                have h2m : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by
                  dsimp [h, m]; push_cast; ring
                rw [hq, h2m, ← hq2]; ring
              · right
                rw [← sub_eq_zero]
                have : (U : ZMod (2 ^ m)) - hz = (((U - (h : ℕ)) : ℤ) : ZMod (2 ^ m)) := by
                  dsimp [hz]; push_cast; ring
                rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
                let r' : ℤ := (q - 1) / 2
                have hq2 : 2 * r' + 1 = q := by dsimp [r']; omega
                refine ⟨r', ?_⟩
                have h2m : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by
                  dsimp [h, m]; push_cast; ring
                rw [hq, h2m, ← hq2]; ring
            by_cases h4_plus : (4 : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))
            · have hn4_minus : ¬ ((4 : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ))) :=
                fun hm4 => hnot4 ⟨hm4, h4_plus⟩
              have hdvh_add := hdvd_h ((t.val : ℤ) + (t₀.val : ℤ))
                ((t.val : ℤ) - (t₀.val : ℤ)) hn4_minus (by rw [mul_comm]; exact hdvd_int)
              rcases hzmod_two_vals _ hdvh_add with hz0 | hzh
              · have hteq : t = -t₀ := by
                  push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
                  exact eq_neg_of_add_eq_zero_left hz0
                simp [hteq]
              · have hteq : t = -t₀ + hz := by
                  push_cast at hzh; simp only [ZMod.natCast_zmod_val] at hzh
                  linear_combination hzh
                simp [hteq]
            · have hdvh_sub := hdvd_h ((t.val : ℤ) - (t₀.val : ℤ))
                ((t.val : ℤ) + (t₀.val : ℤ)) h4_plus hdvd_int
              rcases hzmod_two_vals _ hdvh_sub with hz0 | hzh
              · have hteq : t = t₀ := by
                  push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
                  exact sub_eq_zero.mp hz0
                simp [hteq]
              · have hteq : t = t₀ + hz := by
                  push_cast at hzh; simp only [ZMod.natCast_zmod_val] at hzh
                  linear_combination hzh
                simp [hteq]
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num
    · have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
      let _ : NeZero (p ^ r) := ⟨hpr0⟩
      unfold zmodSqrts
      simp only [hpr0, ↓reduceDIte]
      set F := (Finset.univ : Finset (ZMod (p ^ r))).filter fun t => t ^ 2 = (c : ZMod (p ^ r))
      by_cases hne : F.Nonempty
      · obtain ⟨t₀, ht₀⟩ := hne
        have ht₀_sq : t₀ ^ 2 = (c : ZMod (p ^ r)) := (Finset.mem_filter.mp ht₀).2
        have hsub : F ⊆ ({t₀, -t₀} : Finset (ZMod (p ^ r))) := by
          intro t ht
          have ht_sq : t ^ 2 = (c : ZMod (p ^ r)) := (Finset.mem_filter.mp ht).2
          have hdvd_int : ((p ^ r : ℕ) : ℤ) ∣
              ((t.val : ℤ) - (t₀.val : ℤ)) * ((t.val : ℤ) + (t₀.val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            have hdiff : (t - t₀) * (t + t₀) = 0 := by
              calc (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
                _ = 0 := by rw [ht_sq, ht₀_sq, sub_self]
            simpa [ZMod.natCast_zmod_val] using hdiff
          have hnot_both : ¬ ((p : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) ∧
              (p : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))) := by
            rintro ⟨h1, h2⟩
            have hp_2t0 : (p : ℤ) ∣ 2 * (t₀.val : ℤ) := by
              have := dvd_sub h2 h1; convert this using 1; ring
            have hcop2 : Nat.Coprime p 2 :=
              hp.coprime_iff_not_dvd.mpr fun hdv =>
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdv)
            have hnat_t0 : p ∣ t₀.val := by
              have h' : p ∣ 2 * t₀.val := Int.ofNat_dvd.mp hp_2t0
              exact hcop2.dvd_of_dvd_mul_left h'
            have hp_t0 : (p : ℤ) ∣ (t₀.val : ℤ) := Int.ofNat_dvd.mpr hnat_t0
            have hp_pr : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by
              exact_mod_cast dvd_pow_self p hr0
            have hdiff_c : ((p ^ r : ℕ) : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [ht₀_sq]
            have hpc : (p : ℤ) ∣ c := by
              have h1' := hp_pr.trans hdiff_c
              have h2' : (p : ℤ) ∣ (t₀.val : ℤ) ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hp_t0 _
              simpa using dvd_sub h2' h1'
            have : p ∣ Nat.gcd p c.natAbs := Nat.dvd_gcd (dvd_refl p) (Int.ofNat_dvd_left.mp hpc)
            rw [hcop.gcd_eq_one] at this
            exact hp.not_dvd_one this
          by_cases hp_plus : (p : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))
          · have hnp_minus : ¬ ((p : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ))) :=
              fun hm => hnot_both ⟨hm, hp_plus⟩
            have hcop_m : Nat.Coprime (p ^ r) ((t.val : ℤ) - (t₀.val : ℤ)).natAbs :=
              (hp.coprime_iff_not_dvd.mpr fun hdv =>
                hnp_minus (Int.ofNat_dvd_left.mpr hdv)).pow_left r
            have hnat : p ^ r ∣ ((t.val : ℤ) - (t₀.val : ℤ)).natAbs *
                ((t.val : ℤ) + (t₀.val : ℤ)).natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_int
            have hdv_p : ((p ^ r : ℕ) : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ)) :=
              Int.ofNat_dvd_left.mpr (hcop_m.dvd_of_dvd_mul_left hnat)
            have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mpr hdv_p
            push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
            have hteq : t = -t₀ := eq_neg_of_add_eq_zero_left hz0
            simp [hteq]
          · have hcop_pl : Nat.Coprime (p ^ r) ((t.val : ℤ) + (t₀.val : ℤ)).natAbs :=
              (hp.coprime_iff_not_dvd.mpr fun hdv =>
                hp_plus (Int.ofNat_dvd_left.mpr hdv)).pow_left r
            have hnat : p ^ r ∣ ((t.val : ℤ) - (t₀.val : ℤ)).natAbs *
                ((t.val : ℤ) + (t₀.val : ℤ)).natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_int
            have hdv_m : ((p ^ r : ℕ) : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) :=
              Int.ofNat_dvd_left.mpr (hcop_pl.dvd_of_dvd_mul_right hnat)
            have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mpr hdv_m
            push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
            have hteq : t = t₀ := sub_eq_zero.mp hz0
            simp [hteq]
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by norm_num))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num

private lemma length_primePowQuadSublatsUnram1_le_four {z : ℤ × ℤ} {p : ℕ}
    (hp : p.Prime) (hpz1 : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0) (a : ℕ) :
    (primePowQuadSublatsUnram1 z p a).length ≤ 4 := by
  unfold primePowQuadSublatsUnram1
  by_cases ha0 : a = 0
  · simp [ha0]
  · simp only [ha0, ↓reduceIte]
    by_cases hle : a ≤ z.2.natAbs.factorization p
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      by_cases hodd : z.2.natAbs.factorization p % 2 = 1
      · simp [hodd]
      · simp only [hodd, ↓reduceIte, List.length_map, Finset.length_toList]
        set k := z.2.natAbs.factorization p
        set s := k / 2
        have hk_eq : k = 2 * s := by omega
        set z₂' : ℤ := z.2 / ((p ^ (2 * s) : ℕ) : ℤ)
        have hp2s_z2 : ((p ^ (2 * s) : ℕ) : ℤ) ∣ z.2 :=
          Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization
            (Int.natAbs_ne_zero.mpr hz2)).mpr (by omega))
        have hz2_eq : z.2 = ((p ^ (2 * s) : ℕ) : ℤ) * z₂' :=
          (Int.mul_ediv_cancel' hp2s_z2).symm
        have hp_ndvd_z2' : ¬ (p ∣ z₂'.natAbs) := by
          intro hdv
          have hpk1 : ((p ^ (2 * s + 1) : ℕ) : ℤ) ∣ z.2 := by
            rw [hz2_eq, pow_succ]; push_cast
            exact mul_dvd_mul_left _ (Int.ofNat_dvd_left.mpr hdv)
          have hfac := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz2)).mp
            (Int.ofNat_dvd_left.mp hpk1)
          omega
        have hcop_prod : Nat.Coprime p (z.1 * z₂').natAbs := by
          rw [Int.natAbs_mul]
          exact (hp.coprime_iff_not_dvd.mpr fun hdv =>
            hpz1 (Int.ofNat_dvd_left.mpr hdv)).mul_right (hp.coprime_iff_not_dvd.mpr hp_ndvd_z2')
        exact card_zmodSqrts_prime_pow_le_four hp hcop_prod

lemma length_primePowQuadSublats_le_four {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (primePowQuadSublats z p a).length ≤ 4 := by
  unfold primePowQuadSublats
  by_cases hpz1 : (p : ℤ) ∣ z.1
  · simp only [hpz1, ↓reduceIte, List.length_map]
    have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := by
      intro hpz2
      have : p ∣ Int.gcd z.1 z.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
      rw [hz_cop] at this; exact hp.not_dvd_one this
    exact length_primePowQuadSublatsUnram1_le_four hp hp_ndvd_z2 hz1 a
  · simp only [hpz1, ↓reduceIte]
    exact length_primePowQuadSublatsUnram1_le_four hp hpz1 hz2 a

/-- At fixed modulus `m ≥ 1`, primitive `z` (`z₁ ≠ 0, z₂ ≠ 0`), primitive `u₀`, and `R ≥ 1`,
at most `τ(R)²` sublattices `dv ∈ (quadSublats z m).toFinset` satisfy
`(dv.1 : ℤ) ∣ (R : ℤ) * F1Int dv.2 u₀`. -/
lemma card_quadSublats_dvd_mul_le {z u₀ : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hu₀ : Int.gcd u₀.1 u₀.2 = 1) {m R : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R) :
    (((quadSublats z m).toFinset).filter
      (fun dv => (dv.1 : ℤ) ∣ (R : ℤ) * F1Int dv.2 u₀)).card ≤
      (R.divisors.card) ^ 2 := by
  let uR : ℤ × ℤ := ((R : ℤ) * u₀.1, (R : ℤ) * u₀.2)
  have hf1_uR : ∀ v : ℤ × ℤ, (R : ℤ) * F1Int v u₀ = F1Int v uR := by
    intro v; unfold F1Int; dsimp [uR]; ring
  have haux : ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime) →
      (((quadSublatsAux z m ps).toFinset).filter
        (fun dv => (dv.1 : ℤ) ∣ F1Int dv.2 uR)).card ≤
      4 ^ ((ps.toFinset.filter (fun p => p ∣ R)).card) := by
    intro ps hnod hpr
    induction ps with
    | nil =>
      simp only [quadSublatsAux, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      exact (Finset.card_filter_le _ _).trans (by simp)
    | cons p rs ih =>
      obtain ⟨hp_not, hrs_nod⟩ := List.nodup_cons.mp hnod
      have hp_pr : p.Prime := hpr p List.mem_cons_self
      have hrs_pr : ∀ q ∈ rs, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      set L₁ := primePowQuadSublats z p (m.factorization p)
      set L₂ := quadSublatsAux z m rs
      have hspec₁ : IsQuadSublatPartition z (p ^ (m.factorization p)) L₁ :=
        primePowQuadSublats_spec hz_cop hz1 hz2 hp_pr (m.factorization p)
      have hspec₂ : IsQuadSublatPartition z
          ((rs.map fun q => q ^ (m.factorization q)).prod) L₂ := by
        have hrec : ∀ (qs : List ℕ), qs.Nodup → (∀ q ∈ qs, q.Prime) →
            IsQuadSublatPartition z ((qs.map fun q => q ^ (m.factorization q)).prod)
              (quadSublatsAux z m qs) := by
          intro qs hqn hqp
          induction qs with
          | nil =>
            simp only [List.map_nil, List.prod_nil, quadSublatsAux]
            refine ⟨List.nodup_singleton _, by simp, ?_, ?_, ?_⟩
            · intro dv hdv; rw [List.mem_singleton] at hdv; subst hdv
              exact ⟨le_rfl, dvd_refl 1, fun q hq hqd => absurd hqd hq.not_dvd_one,
                by simp, fun _ _ => one_dvd _⟩
            · intro x _ _; exact ⟨(1, (1, 0)), List.mem_singleton_self _, one_dvd _⟩
            · intro dv₁ h₁ dv₂ h₂ _ _ _ _; rw [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]
          | cons q ts iht =>
            obtain ⟨hq_not, hts_n⟩ := List.nodup_cons.mp hqn
            have hq_p : q.Prime := hqp q List.mem_cons_self
            have hts_p : ∀ r ∈ ts, r.Prime := fun r hr => hqp r (List.mem_cons_of_mem _ hr)
            have hcop_qt : Nat.Coprime (q ^ (m.factorization q))
                ((ts.map fun r => r ^ (m.factorization r)).prod) := by
              refine (Nat.coprime_list_prod_right_iff.mpr fun y hy => ?_).pow_left _
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
              exact (hq_p.coprime_iff_not_dvd.mpr fun hdv =>
                hq_not ((Nat.prime_dvd_prime_iff_eq hq_p (hts_p r hr)).mp hdv ▸ hr)).pow_right _
            simp only [List.map_cons, List.prod_cons, quadSublatsAux]
            exact isQuadSublatPartition_combine hcop_qt
              (primePowQuadSublats_spec hz_cop hz1 hz2 hq_p _) (iht hts_n hts_p)
        exact hrec rs hrs_nod hrs_pr
      have hcop_12 : Nat.Coprime (p ^ (m.factorization p))
          ((rs.map fun q => q ^ (m.factorization q)).prod) := by
        refine (Nat.coprime_list_prod_right_iff.mpr fun y hy => ?_).pow_left _
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact (hp_pr.coprime_iff_not_dvd.mpr fun hdv =>
          hp_not ((Nat.prime_dvd_prime_iff_eq hp_pr (hrs_pr q hq)).mp hdv ▸ hq)).pow_right _
      let F₁ := L₁.toFinset.filter (fun dv₁ => (dv₁.1 : ℤ) ∣ F1Int dv₁.2 uR)
      let F₂ := L₂.toFinset.filter (fun dv₂ => (dv₂.1 : ℤ) ∣ F1Int dv₂.2 uR)
      have hsub_comb :
          (((quadSublatsAux z m (p :: rs)).toFinset).filter
            (fun dv => (dv.1 : ℤ) ∣ F1Int dv.2 uR)) ⊆
          (F₁ ×ˢ F₂).image (fun pair => crtQuadSublat pair.1 pair.2) := by
        intro dv hdv
        obtain ⟨hmem_tf, hdvd_dv⟩ := Finset.mem_filter.mp hdv
        have hmem_l : dv ∈ combineQuadSublatLists L₁ L₂ := List.mem_toFinset.mp hmem_tf
        unfold combineQuadSublatLists at hmem_l
        obtain ⟨dv₁, hdv₁, hmap⟩ := List.mem_flatMap.mp hmem_l
        obtain ⟨dv₂, hdv₂, rfl⟩ := List.mem_map.mp hmap
        have hs₁ := hspec₁.2.2.1 dv₁ hdv₁
        have hs₂ := hspec₂.2.2.1 dv₂ hdv₂
        have hcop_d : Nat.Coprime dv₁.1 dv₂.1 :=
          (hcop_12.coprime_dvd_left hs₁.2.1).coprime_dvd_right hs₂.2.1
        obtain ⟨_, hiff⟩ := crtPrimVec_spec hcop_d hs₁.2.2.2.1 hs₂.2.2.2.1
        obtain ⟨hf₁, hf₂⟩ := (hiff uR).mp hdvd_dv
        exact Finset.mem_image.mpr ⟨(dv₁, dv₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdv₁, hf₁⟩,
           Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdv₂, hf₂⟩⟩, rfl⟩
      have hcard_comb :
          (((quadSublatsAux z m (p :: rs)).toFinset).filter
            (fun dv => (dv.1 : ℤ) ∣ F1Int dv.2 uR)).card ≤ F₁.card * F₂.card :=
        (Finset.card_le_card hsub_comb).trans
          (Finset.card_image_le.trans (Finset.card_product F₁ F₂).le)
      have hp_not_tf : p ∉ rs.toFinset := fun h => hp_not (List.mem_toFinset.mp h)
      by_cases hpR : p ∣ R
      · have hF1_le : F₁.card ≤ 4 :=
          (Finset.card_filter_le _ _).trans
            ((List.toFinset_card_le L₁).trans
              (length_primePowQuadSublats_le_four hz_cop hz1 hz2 hp_pr _))
        have hfilt_eq : ((p :: rs).toFinset.filter (fun q => q ∣ R)).card =
            1 + (rs.toFinset.filter (fun q => q ∣ R)).card := by
          rw [List.toFinset_cons, Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true hpR),
              Finset.card_insert_of_notMem (fun h => hp_not_tf (Finset.mem_filter.mp h).1)]
          omega
        rw [hfilt_eq, pow_add, pow_one]
        exact hcard_comb.trans (Nat.mul_le_mul hF1_le (ih hrs_nod hrs_pr))
      · have hF1_le : F₁.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun dv₁ h₁ dv₁' h₁' => ?_
          obtain ⟨hm₁, hf₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hm₁', hf₁'⟩ := Finset.mem_filter.mp h₁'
          have hl₁ := List.mem_toFinset.mp hm₁
          have hl₁' := List.mem_toFinset.mp hm₁'
          have hs₁ := hspec₁.2.2.1 dv₁ hl₁
          have hs₁' := hspec₁.2.2.1 dv₁' hl₁'
          have hcop_R1 : Nat.Coprime dv₁.1 R :=
            ((hp_pr.coprime_iff_not_dvd.mpr hpR).pow_left _).coprime_dvd_left hs₁.2.1
          have hcop_R1' : Nat.Coprime dv₁'.1 R :=
            ((hp_pr.coprime_iff_not_dvd.mpr hpR).pow_left _).coprime_dvd_left hs₁'.2.1
          have hd1 : (dv₁.1 : ℤ) ∣ F1Int dv₁.2 u₀ := by
            rw [← hf1_uR] at hf₁
            have hnat : dv₁.1 ∣ R * (F1Int dv₁.2 u₀).natAbs := by
              have h' := Int.ofNat_dvd_left.mp hf₁
              rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
            exact Int.ofNat_dvd_left.mpr (hcop_R1.dvd_of_dvd_mul_left hnat)
          have hd1' : (dv₁'.1 : ℤ) ∣ F1Int dv₁'.2 u₀ := by
            rw [← hf1_uR] at hf₁'
            have hnat : dv₁'.1 ∣ R * (F1Int dv₁'.2 u₀).natAbs := by
              have h' := Int.ofNat_dvd_left.mp hf₁'
              rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
            exact Int.ofNat_dvd_left.mpr (hcop_R1'.dvd_of_dvd_mul_left hnat)
          exact hspec₁.2.2.2.2 dv₁ hl₁ dv₁' hl₁' u₀ hu₀ hd1 hd1'
        have hfilt_eq : ((p :: rs).toFinset.filter (fun q => q ∣ R)).card =
            (rs.toFinset.filter (fun q => q ∣ R)).card := by
          rw [List.toFinset_cons, Finset.filter_insert, ite_eq_right_of_eq_false _ _ (eq_false hpR)]
        rw [hfilt_eq]
        calc (((quadSublatsAux z m (p :: rs)).toFinset).filter _).card
            ≤ F₁.card * F₂.card := hcard_comb
          _ ≤ 1 * (4 ^ ((rs.toFinset.filter (fun q => q ∣ R)).card)) :=
              Nat.mul_le_mul hF1_le (ih hrs_nod hrs_pr)
          _ = 4 ^ ((rs.toFinset.filter (fun q => q ∣ R)).card) := one_mul _
  have hm0 : m ≠ 0 := by omega
  unfold quadSublats
  simp only [hm0, ↓reduceIte, hf1_uR]
  let S_p := (m.primeFactors.toList.toFinset).filter (fun p => p ∣ R)
  have hS_sub : S_p ⊆ R.primeFactors := by
    intro p hp
    obtain ⟨hpm, hpR⟩ := Finset.mem_filter.mp hp
    have hpm' : p ∈ m.primeFactors := by simpa using hpm
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpm', hpR, by omega⟩
  have h2pow : 2 ^ S_p.card ≤ R.divisors.card := two_pow_card_le_divisors_card hR hS_sub
  calc (((quadSublatsAux z m m.primeFactors.toList).toFinset).filter
          (fun dv => (dv.1 : ℤ) ∣ F1Int dv.2 uR)).card
      ≤ 4 ^ S_p.card :=
        haux m.primeFactors.toList (Finset.nodup_toList _)
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp))
    _ = (2 ^ S_p.card) ^ 2 := by
        calc 4 ^ S_p.card = (2 ^ 2) ^ S_p.card := by norm_num
          _ = 2 ^ (2 * S_p.card) := (pow_mul 2 2 S_p.card).symm
          _ = 2 ^ (S_p.card * 2) := by rw [mul_comm]
          _ = (2 ^ S_p.card) ^ 2 := pow_mul 2 S_p.card 2
    _ ≤ (R.divisors.card) ^ 2 := Nat.pow_le_pow_left h2pow 2

/-- Local exponent valuation `k_p(z)` matching the branch split in `primePowQuadSublats z p a`. -/
private def zPrimeVal (z : ℤ × ℤ) (p : ℕ) : ℕ :=
  if (p : ℤ) ∣ z.1 then z.1.natAbs.factorization p else z.2.natAbs.factorization p

/-- At most two candidate prime-power exponents `a ≥ 1` producing `dv_p.1 = p ^ t`. -/
private def candQuadExps (z : ℤ × ℤ) (p t : ℕ) : Finset ℕ :=
  let k := zPrimeVal z p
  if 2 * t - 1 ≤ k then ({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·)
  else ({t + k / 2} : Finset ℕ).filter (1 ≤ ·)

/-- Local candidate pairs `(p ^ a, dv_p)` with `dv_p ∈ primePowQuadSublats z p a`, `dv_p.1 = p ^ t`,
and `(dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀`. -/
private def localQuadPairs (z u₀ : ℤ × ℤ) (R p t : ℕ) : Finset (ℕ × (ℕ × (ℤ × ℤ))) :=
  (candQuadExps z p t).biUnion fun a =>
    (((primePowQuadSublats z p a).toFinset).filter
      (fun dv_p => dv_p.1 = p ^ t ∧
        (dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀)).image (fun dv_p => (p ^ a, dv_p))

/-- Recursive CRT enumeration of candidate pairs `(m_ps, dv_ps)` along a prime list `ps`. -/
private def quadSublatPairsAux (z u₀ : ℤ × ℤ) (R d : ℕ) :
    List ℕ → Finset (ℕ × (ℕ × (ℤ × ℤ)))
  | [] => {(1, (1, (1, 0)))}
  | p :: rs =>
      (localQuadPairs z u₀ R p (d.factorization p) ×ˢ quadSublatPairsAux z u₀ R d rs).image
        fun pair => (pair.1.1 * pair.2.1, crtQuadSublat pair.1.2 pair.2.2)

/-- Constructive Finset of all pairs `(m, dv)` (`1 ≤ m`, `dv ∈ quadSublats z m`) having
determinant `dv.1 = R * q_d` and satisfying `(q_d : ℤ) ∣ F1Int dv.2 u₀`. -/
def quadSublatPairsOfDet (z u₀ : ℤ × ℤ) (R q_d : ℕ) : Finset (ℕ × (ℕ × (ℤ × ℤ))) :=
  let d := R * q_d
  quadSublatPairsAux z u₀ R d d.primeFactors.toList

private lemma mem_localQuadPairs_of_primePow {z u₀ : ℤ × ℤ} {p a t R : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (ht : 1 ≤ t)
    {dv_p : ℕ × (ℤ × ℤ)} (hmem : dv_p ∈ primePowQuadSublats z p a)
    (hdet : dv_p.1 = p ^ t) (hdvd : (dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀) :
    (p ^ a, dv_p) ∈ localQuadPairs z u₀ R p t := by
  have ha0 : a ≠ 0 := by omega
  have ha_cand : a ∈ candQuadExps z p t := by
    have hunram : ∀ (w : ℤ × ℤ),
        (∃ dv' ∈ primePowQuadSublatsUnram1 w p a, dv'.1 = p ^ t) →
          let k := w.2.natAbs.factorization p
          a ∈ (if 2 * t - 1 ≤ k then ({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·)
               else ({t + k / 2} : Finset ℕ).filter (1 ≤ ·)) := by
      intro w ⟨dv', hdv', hdet'⟩
      dsimp only
      unfold primePowQuadSublatsUnram1 at hdv'
      simp only [ha0, ↓reduceIte] at hdv'
      set k := w.2.natAbs.factorization p
      by_cases hle : a ≤ k
      · simp only [hle, ↓reduceIte, List.mem_singleton] at hdv'
        subst hdv'
        have hexp : (a + 1) / 2 = t := Nat.pow_right_injective hp.two_le hdet'
        have h2t_k : 2 * t - 1 ≤ k := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2t_k)]
        refine Finset.mem_filter.mpr ⟨?_, ha⟩
        have hor : a = 2 * t - 1 ∨ a = 2 * t := by omega
        rcases hor with rfl | rfl <;> simp
      · simp only [hle, ↓reduceIte] at hdv'
        by_cases hodd : k % 2 = 1
        · simp only [hodd, ↓reduceIte, List.not_mem_nil] at hdv'
        · simp only [hodd, ↓reduceIte, List.mem_map] at hdv'
          obtain ⟨_, _, rfl⟩ := hdv'
          dsimp only at hdet'
          have heven : k % 2 = 0 := by omega
          have hexp : k / 2 + (a - 2 * (k / 2)) = t := Nat.pow_right_injective hp.two_le hdet'
          have hgt : k < a := Nat.lt_of_not_ge hle
          have hnot_le : ¬ (2 * t - 1 ≤ k) := by omega
          have ha_eq : a = t + k / 2 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_le)]
          exact Finset.mem_filter.mpr ⟨by simp [ha_eq], ha⟩
    unfold candQuadExps zPrimeVal
    unfold primePowQuadSublats at hmem
    by_cases hpz1 : (p : ℤ) ∣ z.1
    · simp only [hpz1, ↓reduceIte, List.mem_map] at hmem ⊢
      obtain ⟨dv', hdv', rfl⟩ := hmem
      exact hunram (z.2, z.1) ⟨dv', hdv', hdet⟩
    · simp only [hpz1, ↓reduceIte] at hmem ⊢
      exact hunram z ⟨dv_p, hmem, hdet⟩
  unfold localQuadPairs
  refine Finset.mem_biUnion.mpr ⟨a, ha_cand, ?_⟩
  exact Finset.mem_image.mpr ⟨dv_p,
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hdet, hdvd⟩, rfl⟩

private lemma card_localQuadPairs_le_of_dvd {z u₀ : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {p t R : ℕ} (hp : p.Prime) (_ht : 1 ≤ t) :
    (localQuadPairs z u₀ R p t).card ≤ 4 := by
  unfold localQuadPairs candQuadExps
  set k := zPrimeVal z p
  by_cases hcond : 2 * t - 1 ≤ k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hpt : ∀ a ∈ ({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·),
        ((((primePowQuadSublats z p a).toFinset).filter
          (fun dv_p => dv_p.1 = p ^ t ∧
            (dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀)).image
              (fun dv_p => (p ^ a, dv_p))).card ≤ 1 := by
      intro a ha
      obtain ⟨ha_pair, ha1⟩ := Finset.mem_filter.mp ha
      have ha0 : a ≠ 0 := by omega
      have hlen_le1 : (primePowQuadSublats z p a).length ≤ 1 := by
        have hunram_le1 : ∀ (w : ℤ × ℤ), k = w.2.natAbs.factorization p →
            (primePowQuadSublatsUnram1 w p a).length ≤ 1 := by
          intro w hkw
          unfold primePowQuadSublatsUnram1
          simp only [ha0, ↓reduceIte, ← hkw]
          by_cases hle : a ≤ k
          · simp [hle]
          · simp only [hle, ↓reduceIte]
            have ha_2t : a = 2 * t := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_pair
              rcases ha_pair with rfl | rfl
              · exfalso; exact hle hcond
              · rfl
            have hk_eq : k = 2 * t - 1 := by omega
            have hodd : k % 2 = 1 := by omega
            simp [hodd]
        unfold primePowQuadSublats
        by_cases hpz1 : (p : ℤ) ∣ z.1
        · simp only [hpz1, ↓reduceIte, List.length_map]
          exact hunram_le1 (z.2, z.1) (by dsimp only [k, zPrimeVal]; simp [hpz1])
        · simp only [hpz1, ↓reduceIte]
          exact hunram_le1 z (by dsimp only [k, zPrimeVal]; simp [hpz1])
      exact Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hlen_le1))
    have hcard_cand : (({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by norm_num))
    calc (Finset.biUnion _ _).card
        ≤ ∑ a ∈ ({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·), 1 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum hpt)
      _ = (({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·)).card := by simp
      _ ≤ 4 := hcard_cand.trans (by norm_num)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hcard_cand : (({t + k / 2} : Finset ℕ).filter (1 ≤ ·)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hpt : ∀ a ∈ ({t + k / 2} : Finset ℕ).filter (1 ≤ ·),
        ((((primePowQuadSublats z p a).toFinset).filter
          (fun dv_p => dv_p.1 = p ^ t ∧
            (dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀)).image
              (fun dv_p => (p ^ a, dv_p))).card ≤ 4 := by
      intro a _
      exact Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans
          ((List.toFinset_card_le _).trans
            (length_primePowQuadSublats_le_four hz_cop hz1 hz2 hp a)))
    calc (Finset.biUnion _ _).card
        ≤ ∑ _a ∈ ({t + k / 2} : Finset ℕ).filter (1 ≤ ·), 4 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum hpt)
      _ = (({t + k / 2} : Finset ℕ).filter (1 ≤ ·)).card * 4 := by simp
      _ ≤ 1 * 4 := Nat.mul_le_mul_right 4 hcard_cand
      _ = 4 := one_mul 4

private lemma card_localQuadPairs_le_of_not_dvd {z u₀ : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hu₀ : Int.gcd u₀.1 u₀.2 = 1)
    {p t R : ℕ} (hp : p.Prime) (hpR : ¬ (p ∣ R)) :
    (localQuadPairs z u₀ R p t).card ≤ 2 := by
  have hpt : ∀ a ∈ candQuadExps z p t,
      ((((primePowQuadSublats z p a).toFinset).filter
        (fun dv_p => dv_p.1 = p ^ t ∧
          (dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀)).image
            (fun dv_p => (p ^ a, dv_p))).card ≤ 1 := by
    intro a _
    have hspec := primePowQuadSublats_spec hz_cop hz1 hz2 hp a
    refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun dv₁ h₁ dv₂ h₂ => ?_)
    obtain ⟨hm₁, hd₁, hf₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hm₂, hd₂, hf₂⟩ := Finset.mem_filter.mp h₂
    have hl₁ := List.mem_toFinset.mp hm₁
    have hl₂ := List.mem_toFinset.mp hm₂
    have hcop_pt : Nat.Coprime (p ^ t) R := (hp.coprime_iff_not_dvd.mpr hpR).pow_left t
    have hg₁ : (dv₁.1 : ℤ) ∣ F1Int dv₁.2 u₀ := by
      have hnat : p ^ t ∣ R * (F1Int dv₁.2 u₀).natAbs := by
        rw [← hd₁]
        have h' := Int.ofNat_dvd_left.mp hf₁
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
      rw [hd₁]; exact Int.ofNat_dvd_left.mpr (hcop_pt.dvd_of_dvd_mul_left hnat)
    have hg₂ : (dv₂.1 : ℤ) ∣ F1Int dv₂.2 u₀ := by
      have hnat : p ^ t ∣ R * (F1Int dv₂.2 u₀).natAbs := by
        rw [← hd₂]
        have h' := Int.ofNat_dvd_left.mp hf₂
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
      rw [hd₂]; exact Int.ofNat_dvd_left.mpr (hcop_pt.dvd_of_dvd_mul_left hnat)
    exact hspec.2.2.2.2 dv₁ hl₁ dv₂ hl₂ u₀ hu₀ hg₁ hg₂
  have hcand_le2 : (candQuadExps z p t).card ≤ 2 := by
    unfold candQuadExps; dsimp only
    split_ifs
    · exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by norm_num))
    · exact (Finset.card_filter_le _ _).trans (by simp)
  unfold localQuadPairs
  calc (Finset.biUnion _ _).card
      ≤ ∑ _a ∈ candQuadExps z p t, 1 := Finset.card_biUnion_le.trans (Finset.sum_le_sum hpt)
    _ = (candQuadExps z p t).card := by simp
    _ ≤ 2 := hcand_le2

/-- Coverage of `quadSublatPairsOfDet`: every `(m, dv)` (`1 ≤ m`, `dv ∈ quadSublats z m`)
with `dv.1 = R * q_d` and `(q_d : ℤ) ∣ F1Int dv.2 u₀` lies in `quadSublatPairsOfDet z u₀ R q_d`. -/
lemma mem_quadSublatPairsOfDet {z u₀ : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {R q_d m : ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q_d) (hm : 1 ≤ m)
    {dv : ℕ × (ℤ × ℤ)} (hdv : dv ∈ quadSublats z m)
    (hdet : dv.1 = R * q_d) (hdvd : (q_d : ℤ) ∣ F1Int dv.2 u₀) :
    (m, dv) ∈ quadSublatPairsOfDet z u₀ R q_d := by
  set d := R * q_d
  have hd_pos : 1 ≤ d := Nat.mul_pos hR hq
  have hm0 : m ≠ 0 := by omega
  have hspec_m := (quadSublats_spec hz_cop hz1 hz2 hm).1
  have hsub_dv := hspec_m.2.2.1 dv hdv
  have hpf_eq : m.primeFactors = d.primeFactors := by
    rw [← hdet, primeFactors_dv_eq_of_isQuadCyclicSublat hm hsub_dv]
  have hlist_eq : m.primeFactors.toList = d.primeFactors.toList :=
    congrArg Finset.toList hpf_eq
  let uR : ℤ × ℤ := ((R : ℤ) * u₀.1, (R : ℤ) * u₀.2)
  have hf1_uR : ∀ v : ℤ × ℤ, (R : ℤ) * F1Int v u₀ = F1Int v uR := by
    intro v; unfold F1Int; dsimp [uR]; ring
  have hdvd_uR : (dv.1 : ℤ) ∣ F1Int dv.2 uR := by
    rw [← hf1_uR, hdet, Nat.cast_mul]
    exact mul_dvd_mul_left (R : ℤ) hdvd
  have hrec_isPart : ∀ (qs : List ℕ), qs.Nodup → (∀ q ∈ qs, q.Prime) →
      IsQuadSublatPartition z ((qs.map fun q => q ^ (m.factorization q)).prod)
        (quadSublatsAux z m qs) := by
    intro qs hqn hqp
    induction qs with
    | nil =>
      simp only [List.map_nil, List.prod_nil, quadSublatsAux]
      refine ⟨List.nodup_singleton _, by simp, ?_, ?_, ?_⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx
        exact ⟨le_rfl, dvd_refl 1, fun q hq hqd => absurd hqd hq.not_dvd_one,
          by simp, fun _ _ => one_dvd _⟩
      · intro x _ _; exact ⟨(1, (1, 0)), List.mem_singleton_self _, one_dvd _⟩
      · intro dv₁ h₁ dv₂ h₂ _ _ _ _; rw [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]
    | cons q ts iht =>
      obtain ⟨hq_not, hts_n⟩ := List.nodup_cons.mp hqn
      have hq_p : q.Prime := hqp q List.mem_cons_self
      have hts_p : ∀ r ∈ ts, r.Prime := fun r hr => hqp r (List.mem_cons_of_mem _ hr)
      have hcop_qt : Nat.Coprime (q ^ (m.factorization q))
          ((ts.map fun r => r ^ (m.factorization r)).prod) := by
        refine (Nat.coprime_list_prod_right_iff.mpr fun y hy => ?_).pow_left _
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact (hq_p.coprime_iff_not_dvd.mpr fun hdv =>
          hq_not ((Nat.prime_dvd_prime_iff_eq hq_p (hts_p r hr)).mp hdv ▸ hr)).pow_right _
      simp only [List.map_cons, List.prod_cons, quadSublatsAux]
      exact isQuadSublatPartition_combine hcop_qt
        (primePowQuadSublats_spec hz_cop hz1 hz2 hq_p _) (iht hts_n hts_p)
  have haux : ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, p ∈ m.primeFactors) →
      ∀ dv_ps ∈ quadSublatsAux z m ps,
        (∀ p ∈ ps, dv_ps.1.factorization p = d.factorization p) →
        (dv_ps.1 : ℤ) ∣ F1Int dv_ps.2 uR →
        (((ps.map fun p => p ^ (m.factorization p)).prod), dv_ps) ∈
          quadSublatPairsAux z u₀ R d ps := by
    intro ps hnod hpm_sub
    induction ps with
    | nil =>
      intro dv_ps hmem _ _
      simp only [quadSublatsAux, List.mem_singleton] at hmem
      subst hmem
      simp [quadSublatPairsAux]
    | cons p rs ih =>
      obtain ⟨hp_not, hrs_nod⟩ := List.nodup_cons.mp hnod
      have hp_mf : p ∈ m.primeFactors := hpm_sub p List.mem_cons_self
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mf
      have ha1 : 1 ≤ m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hm0 (Nat.dvd_of_mem_primeFactors hp_mf)
      have hrs_mf : ∀ q ∈ rs, q ∈ m.primeFactors :=
        fun q hq => hpm_sub q (List.mem_cons_of_mem _ hq)
      have hrs_pr : ∀ q ∈ rs, q.Prime :=
        fun q hq => Nat.prime_of_mem_primeFactors (hrs_mf q hq)
      intro dv_ps hmem hfac_eq hdvd_ps
      simp only [quadSublatsAux, combineQuadSublatLists, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨dv₁, hdv₁, dv₂, hdv₂, rfl⟩ := hmem
      have hspec₁ := primePowQuadSublats_spec hz_cop hz1 hz2 hp_pr (m.factorization p)
      have hspec₂ := hrec_isPart rs hrs_nod hrs_pr
      have hs₁ := hspec₁.2.2.1 dv₁ hdv₁
      have hs₂ := hspec₂.2.2.1 dv₂ hdv₂
      have hcop_12 : Nat.Coprime (p ^ (m.factorization p))
          ((rs.map fun q => q ^ (m.factorization q)).prod) := by
        refine (Nat.coprime_list_prod_right_iff.mpr fun y hy => ?_).pow_left _
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact (hp_pr.coprime_iff_not_dvd.mpr fun hdv =>
          hp_not ((Nat.prime_dvd_prime_iff_eq hp_pr (hrs_pr q hq)).mp hdv ▸ hq)).pow_right _
      have hcop_d : Nat.Coprime dv₁.1 dv₂.1 :=
        (hcop_12.coprime_dvd_left hs₁.2.1).coprime_dvd_right hs₂.2.1
      obtain ⟨_, hiff⟩ := crtPrimVec_spec hcop_d hs₁.2.2.2.1 hs₂.2.2.2.1
      obtain ⟨hf₁, hf₂⟩ := (hiff uR).mp hdvd_ps
      have hp_ndvd_d2 : ¬ (p ∣ dv₂.1) := fun hpd2 => by
        have : p ∣ Nat.gcd (p ^ (m.factorization p)) dv₂.1 :=
          Nat.dvd_gcd (dvd_pow_self p (by omega : m.factorization p ≠ 0)) hpd2
        rw [(hcop_12.coprime_dvd_right hs₂.2.1).gcd_eq_one] at this
        exact hp_pr.not_dvd_one this
      have hd2_fac_p : dv₂.1.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_d2
      have hd1_ne0 : dv₁.1 ≠ 0 := by have := hs₁.1; omega
      have hd2_ne0 : dv₂.1 ≠ 0 := by have := hs₂.1; omega
      have hfac_p : dv₁.1.factorization p = d.factorization p := by
        have h1 := hfac_eq p List.mem_cons_self
        change (dv₁.1 * dv₂.1).factorization p = d.factorization p at h1
        rw [Nat.factorization_mul hd1_ne0 hd2_ne0, Finsupp.add_apply, hd2_fac_p, add_zero] at h1
        exact h1
      have ht_pos : 1 ≤ d.factorization p := by
        have hp_df : p ∈ d.primeFactors := hpf_eq ▸ hp_mf
        exact Nat.Prime.factorization_pos_of_dvd hp_pr (by omega)
          (Nat.dvd_of_mem_primeFactors hp_df)
      have hdv1_eq_pt : dv₁.1 = p ^ (d.factorization p) := by
        obtain ⟨k₁, _, hdv1_k⟩ := (Nat.dvd_prime_pow hp_pr).mp hs₁.2.1
        rw [hdv1_k, Nat.Prime.factorization_pow hp_pr, Finsupp.single_eq_same] at hfac_p
        rw [hdv1_k, hfac_p]
      have hfac_rs : ∀ q ∈ rs, dv₂.1.factorization q = d.factorization q := by
        intro q hq
        have hq_ne_p : q ≠ p := fun heq => hp_not (heq ▸ hq)
        have hq_pr : q.Prime := hrs_pr q hq
        have hq_ndvd_d1 : ¬ (q ∣ dv₁.1) := by
          rw [hdv1_eq_pt]
          intro hqd
          exact hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp (hq_pr.dvd_of_dvd_pow hqd))
        have h1 := hfac_eq q (List.mem_cons_of_mem _ hq)
        change (dv₁.1 * dv₂.1).factorization q = d.factorization q at h1
        rw [Nat.factorization_mul hd1_ne0 hd2_ne0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hq_ndvd_d1, zero_add] at h1
        exact h1
      have hloc1 : (p ^ (m.factorization p), dv₁) ∈
          localQuadPairs z u₀ R p (d.factorization p) := by
        rw [← hf1_uR] at hf₁
        exact mem_localQuadPairs_of_primePow hp_pr ha1 ht_pos hdv₁ hdv1_eq_pt hf₁
      have hloc2 := ih hrs_nod hrs_mf dv₂ hdv₂ hfac_rs hf₂
      simp only [List.map_cons, List.prod_cons, quadSublatPairsAux]
      exact Finset.mem_image.mpr ⟨((p ^ (m.factorization p), dv₁),
        ((rs.map fun q => q ^ (m.factorization q)).prod, dv₂)),
        Finset.mem_product.mpr ⟨hloc1, hloc2⟩, rfl⟩
  unfold quadSublatPairsOfDet
  dsimp only
  rw [← hlist_eq]
  have hdv_aux : dv ∈ quadSublatsAux z m m.primeFactors.toList := by
    unfold quadSublats at hdv; simpa [hm0] using hdv
  have hm_prod : (m.primeFactors.toList.map fun p => p ^ (m.factorization p)).prod = m := by
    rw [Finset.prod_map_toList m.primeFactors]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have hmem_res := haux m.primeFactors.toList (Finset.nodup_toList _)
    (fun _ hp => Finset.mem_toList.mp hp) dv hdv_aux
    (fun p _ => by rw [hdet]) hdvd_uR
  rwa [hm_prod] at hmem_res

/-- Cardinality bound on `quadSublatPairsOfDet`:
`(quadSublatPairsOfDet z u₀ R q_d).card ≤ τ(R)² · τ(q_d)`. -/
lemma card_quadSublatPairsOfDet_le {z u₀ : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hu₀ : Int.gcd u₀.1 u₀.2 = 1) {R q_d : ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q_d) :
    (quadSublatPairsOfDet z u₀ R q_d).card ≤ (R.divisors.card) ^ 2 * q_d.divisors.card := by
  set d := R * q_d
  have hd1 : 1 ≤ d := Nat.mul_pos hR hq
  have haux : ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, p ∈ d.primeFactors) →
      (quadSublatPairsAux z u₀ R d ps).card ≤
        4 ^ ((ps.toFinset.filter (fun p => p ∣ R)).card) *
          2 ^ ((ps.toFinset.filter (fun p => ¬ (p ∣ R))).card) := by
    intro ps hnod hpd
    induction ps with
    | nil => simp [quadSublatPairsAux]
    | cons p rs ih =>
      obtain ⟨hp_not, hrs_nod⟩ := List.nodup_cons.mp hnod
      have hp_df : p ∈ d.primeFactors := hpd p List.mem_cons_self
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_df
      have ht_pos : 1 ≤ d.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) (Nat.dvd_of_mem_primeFactors hp_df)
      have hrs_df : ∀ q ∈ rs, q ∈ d.primeFactors :=
        fun q hq => hpd q (List.mem_cons_of_mem _ hq)
      have hp_not_tf : p ∉ rs.toFinset := fun h => hp_not (List.mem_toFinset.mp h)
      have hcard_step :
          (quadSublatPairsAux z u₀ R d (p :: rs)).card ≤
            (localQuadPairs z u₀ R p (d.factorization p)).card *
              (quadSublatPairsAux z u₀ R d rs).card := by
        simp only [quadSublatPairsAux]
        exact Finset.card_image_le.trans (Finset.card_product _ _).le
      by_cases hpR : p ∣ R
      · have hloc_le : (localQuadPairs z u₀ R p (d.factorization p)).card ≤ 4 :=
          card_localQuadPairs_le_of_dvd hz_cop hz1 hz2 hp_pr ht_pos
        have hf1 : ((p :: rs).toFinset.filter (fun q => q ∣ R)).card =
            1 + (rs.toFinset.filter (fun q => q ∣ R)).card := by
          rw [List.toFinset_cons, Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true hpR),
              Finset.card_insert_of_notMem (fun h => hp_not_tf (Finset.mem_filter.mp h).1)]
          omega
        have hf2 : ((p :: rs).toFinset.filter (fun q => ¬ (q ∣ R))).card =
            (rs.toFinset.filter (fun q => ¬ (q ∣ R))).card := by
          rw [List.toFinset_cons, Finset.filter_insert, ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hpR))]
        rw [hf1, hf2, pow_add, pow_one, mul_assoc]
        exact hcard_step.trans (Nat.mul_le_mul hloc_le (ih hrs_nod hrs_df))
      · have hloc_le : (localQuadPairs z u₀ R p (d.factorization p)).card ≤ 2 :=
          card_localQuadPairs_le_of_not_dvd hz_cop hz1 hz2 hu₀ hp_pr hpR
        have hf1 : ((p :: rs).toFinset.filter (fun q => q ∣ R)).card =
            (rs.toFinset.filter (fun q => q ∣ R)).card := by
          rw [List.toFinset_cons, Finset.filter_insert, ite_eq_right_of_eq_false _ _ (eq_false hpR)]
        have hf2 : ((p :: rs).toFinset.filter (fun q => ¬ (q ∣ R))).card =
            1 + (rs.toFinset.filter (fun q => ¬ (q ∣ R))).card := by
          rw [List.toFinset_cons, Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true hpR),
              Finset.card_insert_of_notMem (fun h => hp_not_tf (Finset.mem_filter.mp h).1)]
          omega
        rw [hf1, hf2, pow_add, pow_one]
        calc (quadSublatPairsAux z u₀ R d (p :: rs)).card
            ≤ (localQuadPairs z u₀ R p (d.factorization p)).card *
                (quadSublatPairsAux z u₀ R d rs).card := hcard_step
          _ ≤ 2 * (4 ^ ((rs.toFinset.filter (fun q => q ∣ R)).card) *
                2 ^ ((rs.toFinset.filter (fun q => ¬ (q ∣ R))).card)) :=
              Nat.mul_le_mul hloc_le (ih hrs_nod hrs_df)
          _ = 4 ^ ((rs.toFinset.filter (fun q => q ∣ R)).card) *
                (2 * 2 ^ ((rs.toFinset.filter (fun q => ¬ (q ∣ R))).card)) := by ring
  unfold quadSublatPairsOfDet
  dsimp only
  let S_R := (d.primeFactors.toList.toFinset).filter (fun p => p ∣ R)
  let S_Q := (d.primeFactors.toList.toFinset).filter (fun p => ¬ (p ∣ R))
  have hSR_sub : S_R ⊆ R.primeFactors := by
    intro p hp
    obtain ⟨hpd, hpR⟩ := Finset.mem_filter.mp hp
    have hpd' : p ∈ d.primeFactors := by simpa using hpd
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpd', hpR, by omega⟩
  have hSQ_sub : S_Q ⊆ q_d.primeFactors := by
    intro p hp
    obtain ⟨hpd, hnpR⟩ := Finset.mem_filter.mp hp
    have hpd' : p ∈ d.primeFactors := by simpa using hpd
    have hp_pr := Nat.prime_of_mem_primeFactors hpd'
    have hp_mul : p ∣ R * q_d := Nat.dvd_of_mem_primeFactors hpd'
    rcases hp_pr.dvd_mul.mp hp_mul with hpR | hpq
    · exact absurd hpR hnpR
    · exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpq, by omega⟩
  have h4_le : 4 ^ S_R.card ≤ (R.divisors.card) ^ 2 := by
    have h2 := two_pow_card_le_divisors_card hR hSR_sub
    calc 4 ^ S_R.card = (2 ^ S_R.card) ^ 2 := by
          calc 4 ^ S_R.card = (2 ^ 2) ^ S_R.card := by norm_num
            _ = 2 ^ (2 * S_R.card) := (pow_mul 2 2 S_R.card).symm
            _ = 2 ^ (S_R.card * 2) := by rw [mul_comm]
            _ = (2 ^ S_R.card) ^ 2 := pow_mul 2 S_R.card 2
      _ ≤ (R.divisors.card) ^ 2 := Nat.pow_le_pow_left h2 2
  have h2_le : 2 ^ S_Q.card ≤ q_d.divisors.card := two_pow_card_le_divisors_card hq hSQ_sub
  exact (haux d.primeFactors.toList (Finset.nodup_toList _)
    (fun _ hp => Finset.mem_toList.mp hp)).trans (Nat.mul_le_mul h4_le h2_le)

end TruthMines.FanoThreefold43Manin

end
