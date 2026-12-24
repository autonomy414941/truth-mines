module

public import TruthMines.Results.FanoThreefold43Manin.XZQuadPartition
public import TruthMines.Results.FanoThreefold43Manin.XZRegimeAssembly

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

@[expose] public noncomputable section

open scoped BigOperators Classical
open MeasureTheory

namespace TruthMines.Results.FanoThreefold43Manin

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
                    dsimp [m, h]; ring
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
                  dsimp [h, m]; ring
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
                  dsimp [h, m]; ring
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
def zPrimeVal (z : ℤ × ℤ) (p : ℕ) : ℕ :=
  if (p : ℤ) ∣ z.1 then z.1.natAbs.factorization p else z.2.natAbs.factorization p

/-- At most two candidate prime-power exponents `a ≥ 1` producing `dv_p.1 = p ^ t`. -/
def candQuadExps (z : ℤ × ℤ) (p t : ℕ) : Finset ℕ :=
  let k := zPrimeVal z p
  if 2 * t - 1 ≤ k then ({2 * t - 1, 2 * t} : Finset ℕ).filter (1 ≤ ·)
  else ({t + k / 2} : Finset ℕ).filter (1 ≤ ·)

/-- Local candidate pairs `(p ^ a, dv_p)` with `dv_p ∈ primePowQuadSublats z p a`, `dv_p.1 = p ^ t`,
and `(dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀`. -/
def localQuadPairs (z u₀ : ℤ × ℤ) (R p t : ℕ) : Finset (ℕ × (ℕ × (ℤ × ℤ))) :=
  (candQuadExps z p t).biUnion fun a =>
    (((primePowQuadSublats z p a).toFinset).filter
      (fun dv_p => dv_p.1 = p ^ t ∧
        (dv_p.1 : ℤ) ∣ (R : ℤ) * F1Int dv_p.2 u₀)).image (fun dv_p => (p ^ a, dv_p))

/-- Recursive CRT enumeration of candidate pairs `(m_ps, dv_ps)` along a prime list `ps`. -/
def quadSublatPairsAux (z u₀ : ℤ × ℤ) (R d : ℕ) :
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

/-! ### Section 2: Regime 2 (`Z_lo < X_lo`) Inner `x`-Sublattice Decomposition & Möbius Tail -/

/-- Canonical primitive non-square `z`-annulus `{z ∈ canonAnnulusFinset Z_lo Z_hi | ¬ IsSquare (z₁ z₂)}`. -/
def canonNonSqZFinset (Z_lo Z_hi : ℕ) : Finset (ℤ × ℤ) :=
  (canonAnnulusFinset Z_lo Z_hi).filter (fun z => ¬ IsSquare (z.1 * z.2))

lemma canonNonSqZFinset_props {Z_lo Z_hi : ℕ} (hZ_lo : 1 ≤ Z_lo) {z : ℤ × ℤ}
    (hz : z ∈ canonNonSqZFinset Z_lo Z_hi) :
    z ∈ intBox2 Z_hi ∧
    IsCanon2 z ∧
    Int.gcd z.1 z.2 = 1 ∧
    z.1 ≠ 0 ∧
    z.2 ≠ 0 ∧
    Z_lo < MaxNorm2 z ∧
    MaxNorm2 z ≤ Z_hi ∧
    ¬ IsSquare (z.1 * z.2) := by
  obtain ⟨hcan_ann, hnsq⟩ := Finset.mem_filter.mp hz
  obtain ⟨hbox, hcan, hlo, hhi⟩ := Finset.mem_filter.mp hcan_ann
  have hgt1 : 1 < MaxNorm2 z := lt_of_le_of_lt hZ_lo hlo
  obtain ⟨hgcd, hz2_pos⟩ := (isCanon2_iff_of_one_lt_maxNorm2 hgt1).mp hcan
  have hz1_ne : z.1 ≠ 0 := fun h0 => hnsq ⟨0, by rw [h0]; ring⟩
  exact ⟨hbox, hcan, hgcd, hz1_ne, hz2_pos.ne', hlo, hhi, hnsq⟩

lemma quadSublatWeight_eq_sum_toFinset {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    quadSublatWeight z m =
      ∑ dv ∈ (quadSublats z m).toFinset, (1 : ℝ) / (dv.1 : ℝ) := by
  have hnodup : (quadSublats z m).Nodup := (quadSublats_spec hz_cop hz1 hz2 hm).1.1
  unfold quadSublatWeight quadSublatListWeight
  exact (List.sum_toFinset _ hnodup).symm

/-- Linear `x`-sublattice sum on a fixed `z`-slice in Regime 2. -/
def xSublatZSlice (B : ℝ) (X_lo X_hi d' ℓ_x : ℕ) (E₀ c_inv S_cut : ℝ) (z v : ℤ × ℤ) : ℝ :=
  ∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
      ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut (intCast2 z) ∧
        (d' : ℤ) ∣ F1Int v x'),
    normShavedYArea B (Nat.floor B : ℝ)
      (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') (intCast2 z))
      ((ℓ_x : ℝ) • intCast2 x') (intCast2 z)

/-- Continuous `x`-slice integral at a fixed integer lattice point `z`. -/
def xContZSlice (B : ℝ) (X_lo X_hi : ℕ) (E₀ c_inv S_cut : ℝ) (z : ℤ × ℤ) : ℝ :=
  ∫ ξ in contXSliceSet X_lo X_hi S_cut (intCast2 z),
    normShavedYArea B (Nat.floor B : ℝ)
      (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z)

lemma xContZSlice_bounds {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo : ℕ} (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hZ_lo : 2 ≤ Z_lo)
    (E₀ c_inv S_cut : ℝ) {z : ℤ × ℤ} (hz_lo : Z_lo ≤ MaxNorm2 z) :
    0 ≤ xContZSlice B X_lo X_hi E₀ c_inv S_cut z ∧
      xContZSlice B X_lo X_hi E₀ c_inv S_cut z ≤
        (1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hnn : 0 ≤ xContZSlice B X_lo X_hi E₀ c_inv S_cut z := by
    unfold xContZSlice
    refine MeasureTheory.setIntegral_nonneg
      (measurableSet_contXSliceSet X_lo X_hi S_cut (intCast2 z)) fun ξ _ => ?_
    unfold normShavedYArea
    split_ifs with hE
    · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
    · exact le_rfl
  refine ⟨hnn, ?_⟩
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  let BoxX : Set (ℝ × ℝ) := Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ)
  have hBox_meas : MeasurableSet BoxX := measurableSet_Icc.prod measurableSet_Icc
  have hBox_vol : volume BoxX =
      ENNReal.ofReal (2 * (X_hi : ℝ)) * ENNReal.ofReal (2 * (X_hi : ℝ)) := by
    dsimp [BoxX]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    ring_nf
  have hBox_fin : volume BoxX ≠ ⊤ := by
    rw [hBox_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsub_box : contXSliceSet X_lo X_hi S_cut (intCast2 z) ⊆ BoxX := by
    intro ξ ⟨_, _, hhi, _⟩
    have h1 : |ξ.1| ≤ (X_hi : ℝ) := (le_max_left _ _).trans hhi
    have h2 : |ξ.2| ≤ (X_hi : ℝ) := (le_max_right _ _).trans hhi
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hslice_fin : volume (contXSliceSet X_lo X_hi S_cut (intCast2 z)) ≠ ⊤ :=
    ne_top_of_le_ne_top hBox_fin (measure_mono hsub_box)
  have hvol_le : MeasureTheory.volume.real (contXSliceSet X_lo X_hi S_cut (intCast2 z)) ≤
      16 * ((X_lo : ℝ) ^ 2) := by
    have hv1 : MeasureTheory.volume.real (contXSliceSet X_lo X_hi S_cut (intCast2 z)) ≤
        MeasureTheory.volume.real BoxX :=
      MeasureTheory.measureReal_mono hsub_box hBox_fin
    have hv2 : MeasureTheory.volume.real BoxX = 4 * ((X_hi : ℝ) ^ 2) := by
      rw [MeasureTheory.measureReal_def, hBox_vol, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
      ring
    have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
    have hv3 : 4 * ((X_hi : ℝ) ^ 2) ≤ 16 * ((X_lo : ℝ) ^ 2) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hXhi_r 2
      linarith
    exact hv1.trans (hv2.trans_le hv3)
  have hf_meas : Measurable (fun ξ : ℝ × ℝ =>
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z)) :=
    (measurable_normShavedYArea B (Nat.floor B : ℝ)).comp
      (((measurable_hypScaleE E₀ c_inv).comp (measurable_id.prodMk measurable_const)).prodMk
        (measurable_id.prodMk measurable_const))
  have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 (intCast2 z) := by
    rw [realNorm2_intCast2]; exact_mod_cast hz_lo
  have hζ2 : 2 ≤ realNorm2 (intCast2 z) :=
    (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo
  have hpt_le : ∀ ξ ∈ contXSliceSet X_lo X_hi S_cut (intCast2 z),
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z) ≤ M_sup := by
    intro ξ ⟨_, hξ_lo, _, _⟩
    have hξ1 : 1 ≤ realNorm2 ξ :=
      (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
    calc normShavedYArea B (Nat.floor B : ℝ) _ ξ (intCast2 z)
        ≤ (64 * (Nat.floor B : ℝ) * Real.log B) /
            ((realNorm2 ξ) ^ 2 * (realNorm2 (intCast2 z)) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
      _ ≤ M_sup :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
            (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_lo.le 2)
              (pow_le_pow_left₀ (by positivity) hζ_lo 2) (by positivity) (by positivity))
  have hint : IntegrableOn
      (fun ξ : ℝ × ℝ =>
        normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z))
      (contXSliceSet X_lo X_hi S_cut (intCast2 z)) volume := by
    refine Integrable.mono' (integrableOn_const (hs := hslice_fin) (C := M_sup))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_contXSliceSet X_lo X_hi S_cut (intCast2 z))]
      with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      unfold normShavedYArea; split_ifs with hE
      · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
      · exact le_rfl)]
    exact hpt_le ξ hξ
  unfold xContZSlice
  calc (∫ ξ in contXSliceSet X_lo X_hi S_cut (intCast2 z),
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z))
      ≤ ∫ _ξ in contXSliceSet X_lo X_hi S_cut (intCast2 z), M_sup :=
        MeasureTheory.setIntegral_mono_on hint (integrableOn_const (hs := hslice_fin) (C := M_sup))
          (measurableSet_contXSliceSet X_lo X_hi S_cut (intCast2 z)) hpt_le
    _ = MeasureTheory.volume.real (contXSliceSet X_lo X_hi S_cut (intCast2 z)) * M_sup := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ (16 * ((X_lo : ℝ) ^ 2)) * M_sup :=
        mul_le_mul_of_nonneg_right hvol_le (by dsimp [M_sup]; positivity)
    _ = (1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2) := by
        dsimp [M_sup]; field_simp [hX_pos.ne', hZ_pos.ne']; ring

lemma dvd_mul_F1Int_iff_quot_dvd {d ℓ_x : ℕ} (hd : 1 ≤ d) (_hℓ : 1 ≤ ℓ_x)
    (v x' : ℤ × ℤ) :
    ((d : ℤ) ∣ F1Int v (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2))) ↔
      (((d / Nat.gcd d ℓ_x : ℕ) : ℤ) ∣ F1Int v x') := by
  have hf : F1Int v (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) = (ℓ_x : ℤ) * F1Int v x' := by
    unfold F1Int; dsimp; ring
  rw [hf]
  set g := Nat.gcd d ℓ_x
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d ℓ_x) hd
  set d' := d / g
  set ℓ' := ℓ_x / g
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d ℓ_x)).symm
  have hℓ_eq : ℓ_x = g * ℓ' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d ℓ_x)).symm
  have hcop : Nat.Coprime d' ℓ' := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro h
    have hnat : d ∣ ℓ_x * (F1Int v x').natAbs := by
      have h1 := Int.ofNat_dvd_left.mp h
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hdiv : d' ∣ ℓ' * (F1Int v x').natAbs := by
      rw [hd_eq, hℓ_eq, mul_assoc] at hnat
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hnat
    exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hdiv)
  · intro h
    have hnat : d' ∣ (F1Int v x').natAbs := Int.ofNat_dvd_left.mp h
    have hnat2 : d ∣ (ℓ_x * (F1Int v x').natAbs) := by
      rcases hnat with ⟨k, hk⟩
      refine ⟨ℓ' * k, ?_⟩
      rw [hd_eq, hℓ_eq, hk]; ring
    have hnat3 : d ∣ ((ℓ_x : ℤ) * F1Int v x').natAbs := by
      rwa [Int.natAbs_mul, Int.natAbs_natCast]
    exact Int.ofNat_dvd_left.mpr hnat3
/-- **Step R2-0**: Exact decomposition of `discHypTerm` in Regime 2 into `z ∈ canonNonSqZFinset`,
disjoint cyclic quadratic sublattices `dv ∈ (quadSublats z m).toFinset`, and linear `x`-Möbius
sublattices `xSublatZSlice`. -/
lemma discHypTerm_eq_sum_zNsq_moebius_xSublat (B : ℝ)
    {X_lo X_hi Z_lo Z_hi m : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 1 ≤ Z_lo) (hm : 1 ≤ m)
    (E₀ c_inv S_cut : ℝ) :
    discHypTerm B X_lo X_hi Z_lo Z_hi m E₀ c_inv S_cut =
      ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        ∑ dv ∈ (quadSublats z m).toFinset,
          ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x E₀ c_inv S_cut z dv.2 := by
  let XSet := canonAnnulusFinset X_lo X_hi
  let ZSet := canonNonSqZFinset Z_lo Z_hi
  let fTerm (x z : ℤ × ℤ) : ℝ :=
    if S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
      normShavedYArea B (Nat.floor B : ℝ)
        (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
    else 0
  have hdisc_swap :
      discHypTerm B X_lo X_hi Z_lo Z_hi m E₀ c_inv S_cut =
        ∑ z ∈ ZSet,
          ∑ x ∈ XSet.filter (fun x => (m : ℤ) ∣ sQuad z x), fTerm x z := by
    unfold discHypTerm
    have hset_eq :
        (discDyadXZPairs X_lo X_hi Z_lo Z_hi m).filter
          (fun xz => S_cut ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|) =
        (XSet ×ˢ ZSet).filter
          (fun xz => (m : ℤ) ∣ sQuad xz.2 xz.1 ∧
            S_cut ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|) := by
      ext ⟨x, z⟩
      simp only [discDyadXZPairs, XSet, ZSet, canonNonSqZFinset, canonAnnulusFinset,
        Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hset_eq, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [fTerm]
    by_cases hm_dvd : (m : ℤ) ∣ sQuad z x
    · simp [hm_dvd]
    · simp [hm_dvd]
  rw [hdisc_swap]
  have hX_prim : ∀ x ∈ XSet, Int.gcd x.1 x.2 = 1 := by
    intro x hx
    obtain ⟨_, hcan, hlo, _⟩ := Finset.mem_filter.mp hx
    exact ((isCanon2_iff_of_one_lt_maxNorm2 (lt_of_le_of_lt hX_lo hlo)).mp hcan).1
  let XAll := (intBox2 X_hi).filter fun x =>
    0 < x.2 ∧ X_lo < MaxNorm2 x ∧ MaxNorm2 x ≤ X_hi
  have hX_can : XSet = XAll.filter (fun x => Int.gcd x.1 x.2 = 1) := by
    ext x
    simp only [XSet, canonAnnulusFinset, XAll, Finset.mem_filter]
    constructor
    · rintro ⟨hbox, hcan, hlo, hhi⟩
      obtain ⟨hgcd, hx2⟩ := (isCanon2_iff_of_one_lt_maxNorm2 (lt_of_le_of_lt hX_lo hlo)).mp hcan
      exact ⟨⟨hbox, hx2, hlo, hhi⟩, hgcd⟩
    · rintro ⟨⟨hbox, hx2, hlo, hhi⟩, hgcd⟩
      exact ⟨hbox, ⟨hgcd, Or.inl hx2⟩, hlo, hhi⟩
  have hmoeb_x : ∀ x ∈ XAll,
      (if Int.gcd x.1 x.2 = 1 then (1 : ℝ) else 0) =
        ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
          if ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) then
            (ArithmeticFunction.moebius ℓ_x : ℝ)
          else 0 := by
    intro x hx
    obtain ⟨_, hx2_pos, _, hx_hi⟩ := Finset.mem_filter.mp hx
    set g := Int.gcd x.1 x.2
    have hg_pos : 1 ≤ g := by
      apply Nat.pos_of_ne_zero; intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).2; omega
    have hg_hi : g ≤ X_hi := by
      have h1 : g ≤ x.2.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx2_pos.ne')
        (Int.gcd_dvd_natAbs_right x.1 x.2)
      exact h1.trans ((le_max_right _ _).trans hx_hi)
    have hfilt : (Finset.Icc (1 : ℕ) X_hi).filter
        (fun ℓ_x : ℕ => ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2)) = g.divisors := by
      ext ℓ_x
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2), by omega⟩
      · rintro ⟨hdvd, _⟩
        have hd1 : ℓ_x ∣ x.1.natAbs := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
        have hd2 : ℓ_x ∣ x.2.natAbs := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hg_pos, (Nat.le_of_dvd hg_pos hdvd).trans hg_hi⟩,
          Int.ofNat_dvd_left.mpr hd1, Int.ofNat_dvd_left.mpr hd2⟩
    rw [← Finset.sum_filter, hfilt]
    have hmz :=
      congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hc := congrArg (Int.cast (R := ℝ)) hmz
    by_cases hg1 : g = 1
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨_, _, hz_cop, hz1, hz2, _, _, _⟩ := canonNonSqZFinset_props hZ_lo hz
  have hpart := (quadSublats_spec hz_cop hz1 hz2 hm).1
  rw [sum_filter_dvd_sQuad_eq_sum_quadSublats hz_cop hz1 hz2 hm hX_prim (fun x => fTerm x z),
      ← List.sum_toFinset _ hpart.1]
  refine Finset.sum_congr rfl fun dv hdv_tf => ?_
  have hdv_sub := hpart.2.2.1 dv (List.mem_toFinset.mp hdv_tf)
  have hd_pos : 1 ≤ dv.1 := hdv_sub.1
  rw [hX_can, Finset.filter_filter]
  have hmoeb_dv :
      (∑ x ∈ XAll.filter (fun x => Int.gcd x.1 x.2 = 1 ∧ (dv.1 : ℤ) ∣ F1Int dv.2 x), fTerm x z) =
        ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x ∈ XAll.filter (fun x => ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) ∧
                (dv.1 : ℤ) ∣ F1Int dv.2 x), fTerm x z := by
    rw [Finset.sum_filter]
    calc (∑ x ∈ XAll,
            if Int.gcd x.1 x.2 = 1 ∧ (dv.1 : ℤ) ∣ F1Int dv.2 x then fTerm x z else 0)
        = ∑ x ∈ XAll,
            (if Int.gcd x.1 x.2 = 1 then (1 : ℝ) else 0) *
              (if (dv.1 : ℤ) ∣ F1Int dv.2 x then fTerm x z else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hg : Int.gcd x.1 x.2 = 1 <;> by_cases hd : (dv.1 : ℤ) ∣ F1Int dv.2 x <;>
            simp [hg, hd]
      _ = ∑ x ∈ XAll,
            ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
              (ArithmeticFunction.moebius ℓ_x : ℝ) *
                (if ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) ∧ (dv.1 : ℤ) ∣ F1Int dv.2 x then
                  fTerm x z else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hmoeb_x x hx, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ_x _ => ?_
          by_cases h1 : ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) <;>
            by_cases h2 : (dv.1 : ℤ) ∣ F1Int dv.2 x <;> simp [h1, h2]
      _ = ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              ∑ x ∈ XAll.filter (fun x => ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) ∧
                  (dv.1 : ℤ) ∣ F1Int dv.2 x), fTerm x z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ_x _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
  rw [hmoeb_dv]
  refine Finset.sum_congr rfl fun ℓ_x hℓ => ?_
  have hℓ1 : 1 ≤ ℓ_x := (Finset.mem_Icc.mp hℓ).1
  congr 1
  unfold xSublatZSlice
  dsimp only [fTerm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ))) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxf, hs_cut⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx_all, ⟨hd1, hd2⟩, hdv_f1⟩ := Finset.mem_filter.mp hxf
    obtain ⟨_, hx2_pos, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx_all
    set x' : ℤ × ℤ := (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ))
    have hx_eq : x = ((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2) :=
      Prod.ext (Int.mul_ediv_cancel' hd1).symm (Int.mul_ediv_cancel' hd2).symm
    have hcast_eq : intCast2 x = (ℓ_x : ℝ) • intCast2 x' := by
      conv_lhs => rw [hx_eq]
      unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
    have hnorm_x : MaxNorm2 x = ℓ_x * MaxNorm2 x' := by
      conv_lhs => rw [hx_eq]
      unfold MaxNorm2; dsimp
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    have hx'_box : x' ∈ intBox2 X_hi := by
      rw [mem_intBox2_iff]
      calc MaxNorm2 x' ≤ ℓ_x * MaxNorm2 x' := Nat.le_mul_of_pos_left _ hℓ1
        _ = MaxNorm2 x := hnorm_x.symm
        _ ≤ X_hi := hx_hi
    refine Finset.mem_filter.mpr ⟨hx'_box, ?_, ?_⟩
    · rw [← hcast_eq]
      refine ⟨by unfold intCast2; dsimp; exact_mod_cast hx2_pos, ?_, ?_, hs_cut⟩
      · rw [realNorm2_intCast2]; exact_mod_cast hx_lo
      · rw [realNorm2_intCast2]; exact_mod_cast hx_hi
    · rw [← dvd_mul_F1Int_iff_quot_dvd hd_pos hℓ1, ← hx_eq]
      exact hdv_f1
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx1_f, _⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, ⟨h11, h12⟩, _⟩ := Finset.mem_filter.mp hx1_f
    obtain ⟨hx2_f, _⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨_, ⟨h21, h22⟩, _⟩ := Finset.mem_filter.mp hx2_f
    have he1 : x₁.1 / (ℓ_x : ℤ) = x₂.1 / (ℓ_x : ℤ) := congrArg Prod.fst heq
    have he2 : x₁.2 / (ℓ_x : ℤ) = x₂.2 / (ℓ_x : ℤ) := congrArg Prod.snd heq
    ext
    · calc x₁.1 = (ℓ_x : ℤ) * (x₁.1 / (ℓ_x : ℤ)) := (Int.mul_ediv_cancel' h11).symm
        _ = (ℓ_x : ℤ) * (x₂.1 / (ℓ_x : ℤ)) := by rw [he1]
        _ = x₂.1 := Int.mul_ediv_cancel' h21
    · calc x₁.2 = (ℓ_x : ℤ) * (x₁.2 / (ℓ_x : ℤ)) := (Int.mul_ediv_cancel' h12).symm
        _ = (ℓ_x : ℤ) * (x₂.2 / (ℓ_x : ℤ)) := by rw [he2]
        _ = x₂.2 := Int.mul_ediv_cancel' h22
  · intro x' hx'
    obtain ⟨_, hslice, hquot_dvd⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hx'2_r, hx'_lo, hx'_hi, hs_cut⟩ := hslice
    let x : ℤ × ℤ := ((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)
    have hcast_eq : intCast2 x = (ℓ_x : ℝ) • intCast2 x' := by
      unfold intCast2; ext <;> dsimp [x] <;> push_cast <;> ring
    have hℓ_ne : (ℓ_x : ℤ) ≠ 0 := by omega
    have hdiv_x : (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ)) = x' := by
      dsimp [x]
      rw [Int.mul_ediv_cancel_left _ hℓ_ne, Int.mul_ediv_cancel_left _ hℓ_ne]
    have hx_lo_n : X_lo < MaxNorm2 x := by
      rw [← hcast_eq, realNorm2_intCast2] at hx'_lo; exact_mod_cast hx'_lo
    have hx_hi_n : MaxNorm2 x ≤ X_hi := by
      rw [← hcast_eq, realNorm2_intCast2] at hx'_hi; exact_mod_cast hx'_hi
    have hx2_pos : 0 < x.2 := by
      have : (0 : ℝ) < (x.2 : ℝ) := by
        have h2 : (intCast2 x).2 = ((ℓ_x : ℝ) • intCast2 x').2 := congrArg Prod.snd hcast_eq
        unfold intCast2 at h2; dsimp at h2
        rw [h2]; exact hx'2_r
      exact_mod_cast this
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hx_hi_n, hx2_pos, hx_lo_n, hx_hi_n⟩,
       ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
       (dvd_mul_F1Int_iff_quot_dvd hd_pos hℓ1 dv.2 x').mpr hquot_dvd⟩,
      by rwa [hcast_eq]⟩, hdiv_x⟩
  · intro x hx
    obtain ⟨hxf, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, ⟨hd1, hd2⟩, _⟩ := Finset.mem_filter.mp hxf
    have hx_eq : x = ((ℓ_x : ℤ) * (x.1 / (ℓ_x : ℤ)), (ℓ_x : ℤ) * (x.2 / (ℓ_x : ℤ))) :=
      Prod.ext (Int.mul_ediv_cancel' hd1).symm (Int.mul_ediv_cancel' hd2).symm
    have hcast_eq : intCast2 x =
        (ℓ_x : ℝ) • intCast2 (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ)) := by
      conv_lhs => rw [hx_eq]
      unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
    rw [hcast_eq]

/-- **Step R2-1**: Truncating the inner `x`-Möbius sum at `ℓ_x > L_sub B = ⌊(log B)⁸⁰⌋₊`
across all `1 ≤ n ≤ N_max`, `z ∈ canonNonSqZFinset Z_lo Z_hi`, and `dv ∈ quadSublats z (M₀ * n)`
incurs total error `O((divisorsPow16Const ^ 3) * B / (log B)⁶)`. -/
lemma abs_regime2_x_moebius_tail_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (E₀ c_inv S_cut : ℕ → ℝ) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
              (ArithmeticFunction.moebius ℓ_x : ℝ) *
                xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2)| ≤
      ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  by_cases hbox_ne : X_lo < X_hi ∧ Z_lo < Z_hi
  · obtain ⟨hX_lt, hZ_lt⟩ := hbox_ne
    have hX_ge1 : 1 ≤ X_lo := by
      refine le_trans ?_ hX_cut; unfold X_cut
      exact Nat.floor_pos.mpr
        (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
    have hZ_ge2 : 2 ≤ Z_lo := by
      refine le_trans ?_ hZ_cut; unfold Z_cut
      exact Nat.le_floor
        (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
    have hH_pos : 0 < (Nat.floor B : ℝ) := by
      have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      exact_mod_cast Nat.floor_pos.mpr this
    have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
    let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
    have hMsup_nn : 0 ≤ M_sup := by dsimp [M_sup]; positivity
    let Active (n ℓ_x : ℕ) : Finset ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)) × (ℤ × ℤ)) :=
      (canonNonSqZFinset Z_lo Z_hi).biUnion fun z =>
        ((quadSublats z (M₀ * n)).toFinset).biUnion fun dv =>
          ((intBox2 X_hi).filter (fun x' =>
            ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi (S_cut n) (intCast2 z) ∧
              (((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℤ) ∣ F1Int dv.2 x'))).image
            fun x' => (z, dv, x')
    have hpt_slice : ∀ n ∈ Finset.Icc 1 N_max, ∀ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
        |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
              (ArithmeticFunction.moebius ℓ_x : ℝ) *
                xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2)| ≤
          ((Active n ℓ_x).card : ℝ) * M_sup := by
      intro n _ ℓ_x _
      have hmu_le : |(ArithmeticFunction.moebius ℓ_x : ℝ)| ≤ 1 :=
        abs_moebius_cast_le_one ℓ_x
      have hcard_act : ((Active n ℓ_x).card : ℝ) =
          ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
              (((intBox2 X_hi).filter (fun x' =>
                ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi (S_cut n) (intCast2 z) ∧
                  (((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℤ) ∣ F1Int dv.2 x'))).card : ℝ) := by
        dsimp only [Active]
        rw [Finset.card_biUnion]
        · push_cast
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_biUnion]
          · push_cast
            refine Finset.sum_congr rfl fun dv _ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
          · intro dv₁ _ dv₂ _ hne
            unfold Function.onFun; rw [Finset.disjoint_left]
            intro t h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (congrArg (fun w => w.2.1) heq).symm
        · intro z₁ _ z₂ _ hne
          unfold Function.onFun; rw [Finset.disjoint_left]
          intro t h1 h2
          obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
          obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2'
          exact hne (congrArg Prod.fst heq).symm
      rw [hcard_act, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      have hz_props := canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz
      have hζ2 : 2 ≤ realNorm2 (intCast2 z) := by
        rw [realNorm2_intCast2]; exact_mod_cast (le_trans hZ_ge2 hz_props.2.2.2.2.2.1.le)
      have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 (intCast2 z) := by
        rw [realNorm2_intCast2]; exact_mod_cast hz_props.2.2.2.2.2.1.le
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun dv _ => ?_)
      rw [abs_mul]
      have hslice_le :
          |xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
              (E₀ n) (c_inv n) (S_cut n) z dv.2| ≤
            (((intBox2 X_hi).filter (fun x' =>
              ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi (S_cut n) (intCast2 z) ∧
                (((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℤ) ∣ F1Int dv.2 x'))).card : ℝ) * M_sup := by
        unfold xSublatZSlice
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ x' ∈ _, |normShavedYArea B (Nat.floor B : ℝ) _ _ _|)
            ≤ ∑ _x' ∈ _, M_sup := by
              refine Finset.sum_le_sum fun x' hx' => ?_
              obtain ⟨_, ⟨_, hξ_lo, _, _⟩, _⟩ := Finset.mem_filter.mp hx'
              have hξ1 : 1 ≤ realNorm2 ((ℓ_x : ℝ) • intCast2 x') :=
                (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
              rw [abs_of_nonneg (by
                unfold normShavedYArea; split_ifs with hE
                · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
                · exact le_rfl)]
              calc normShavedYArea B (Nat.floor B : ℝ) _ _ _
                  ≤ (64 * (Nat.floor B : ℝ) * Real.log B) /
                      ((realNorm2 ((ℓ_x : ℝ) • intCast2 x')) ^ 2 *
                        (realNorm2 (intCast2 z)) ^ 2) :=
                    normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
                _ ≤ M_sup :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num))
                        hL_pos.le)
                      (by positivity)
                      (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_lo.le 2)
                        (pow_le_pow_left₀ (by positivity) hζ_lo 2)
                        (by positivity) (by positivity))
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc |(ArithmeticFunction.moebius ℓ_x : ℝ)| * |xSublatZSlice _ _ _ _ _ _ _ _ _ _|
          ≤ 1 * (_ * M_sup) := mul_le_mul hmu_le hslice_le (abs_nonneg _) zero_le_one
        _ = _ * M_sup := one_mul _
    let TotalActive : Finset ((ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)) × (ℤ × ℤ))) :=
      (Finset.Icc 1 N_max ×ˢ Finset.Ioc (L_sub B) X_hi).biUnion fun nl =>
        (Active nl.1 nl.2).image fun t => (nl, t)
    have htot_sum :
        (∑ n ∈ Finset.Icc 1 N_max,
          ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi, ((Active n ℓ_x).card : ℝ)) =
        (TotalActive.card : ℝ) := by
      dsimp only [TotalActive]
      rw [Finset.card_biUnion]
      · rw [Finset.sum_product]; push_cast
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun ℓ_x _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro nl₁ _ nl₂ _ hne
        unfold Function.onFun; rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    let Z₀ : ℕ := Z_lo + 1
    have hZ₀_ge1 : 1 ≤ Z₀ := by omega
    have hZ₀_B : Z₀ ≤ Nat.floor B := (show Z₀ ≤ Z_hi by omega).trans hZ_B
    have hZ₀_r : (Z₀ : ℝ) ≤ 2 * (Z_lo : ℝ) := by
      dsimp [Z₀]; exact_mod_cast (show Z_lo + 1 ≤ 2 * Z_lo by omega)
    let Z_shell : Finset (ℤ × ℤ) :=
      (intBox2 (2 * Z₀)).filter fun z =>
        IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀
    have hZ_sub : canonNonSqZFinset Z_lo Z_hi ⊆ Z_shell := by
      intro z hz
      obtain ⟨_, hcan, _, _, _, hlo, hhi, hnsq⟩ := canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (by omega), hcan, hnsq, by omega, by omega⟩
    let U₀ (r : ℕ) : ℕ := X_lo / r + 1
    let Pairs_r (r : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
      Z_shell ×ˢ ((intBox2 (2 * U₀ r)).filter fun u =>
        IsCanon2 u ∧ U₀ r ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ r)
    let Target : Finset (ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ) × (ℕ × (ℤ × ℤ))) :=
      (Finset.Ioc (L_sub B) X_hi).biUnion fun r =>
        (Pairs_r r).biUnion fun zu =>
          (r.divisors ×ˢ (r ^ 2 * (sQuad zu.1 zu.2).natAbs).divisors).biUnion fun lm =>
            (((quadSublats zu.1 lm.2).toFinset).filter
              (fun dv => (dv.1 : ℤ) ∣ (r : ℤ) * F1Int dv.2 zu.2)).image fun dv =>
                (r, zu, lm, dv)
    let Φ (p : (ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)) × (ℤ × ℤ))) :
        ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ) × (ℕ × (ℤ × ℤ)) :=
      let n := p.1.1
      let ℓ_x := p.1.2
      let z := p.2.1
      let dv := p.2.2.1
      let x' := p.2.2.2
      let r := ℓ_x * Int.gcd x'.1 x'.2
      (r, (z, posPrimVec2 x'), (ℓ_x, M₀ * n), dv)
    obtain ⟨hLs_pos, hLs_lo, _⟩ := L_sub_bounds hB
    have hΦ_maps : TotalActive.image Φ ⊆ Target := by
      intro q hq
      obtain ⟨⟨⟨n, ℓ_x⟩, ⟨z, dv, x'⟩⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨nl₀, hnl₀, himg₀⟩ := Finset.mem_biUnion.mp hp_mem
      obtain ⟨t₀, ht₀, heq₀⟩ := Finset.mem_image.mp himg₀
      obtain ⟨hnl_eq, ht_eq⟩ := Prod.mk.inj heq₀
      rw [hnl_eq] at hnl₀ ht₀
      rw [ht_eq] at ht₀
      obtain ⟨hn_icc, hℓ_ioc⟩ := Finset.mem_product.mp hnl₀
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
      obtain ⟨hℓ_gt, _⟩ := Finset.mem_Ioc.mp hℓ_ioc
      have hℓ_pos : 1 ≤ ℓ_x := le_trans hLs_pos (le_of_lt hℓ_gt)
      obtain ⟨z₁, hz₁, hbi₁⟩ := Finset.mem_biUnion.mp ht₀
      obtain ⟨dv₁, hdv₁, himg₁⟩ := Finset.mem_biUnion.mp hbi₁
      obtain ⟨x₁', hx₁', heq₁⟩ := Finset.mem_image.mp himg₁
      obtain ⟨hz_eq1, hdvx_eq⟩ := Prod.mk.inj heq₁
      obtain ⟨hdv_eq1, hx'_eq1⟩ := Prod.mk.inj hdvx_eq
      rw [hz_eq1] at hz₁ hdv₁ hx₁'
      rw [hdv_eq1] at hdv₁ hx₁'
      rw [hx'_eq1] at hx₁'
      obtain ⟨_, ⟨hx'2_r, hx'_lo, hx'_hi, _⟩, hquot_dvd⟩ := Finset.mem_filter.mp hx₁'
      have hx'2_pos : 0 < x'.2 := by
        have hℓ_r : (0 : ℝ) < (ℓ_x : ℝ) := by exact_mod_cast hℓ_pos
        have : (0 : ℝ) < (ℓ_x : ℝ) * (x'.2 : ℝ) := by simpa [intCast2] using hx'2_r
        have hx2r : (0 : ℝ) < (x'.2 : ℝ) := pos_of_mul_pos_right this hℓ_r.le
        exact_mod_cast hx2r
      obtain ⟨hd'_pos, hx'_rep, _, hu_can, hx'_norm, _⟩ := posPrimVec2_spec hx'2_pos
      set d' := Int.gcd x'.1 x'.2
      set u := posPrimVec2 x'
      set r := ℓ_x * d'
      have hr_gt : L_sub B < r :=
        lt_of_lt_of_le hℓ_gt (Nat.le_mul_of_pos_right ℓ_x hd'_pos)
      have hnorm_lx : MaxNorm2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) = r * MaxNorm2 u := by
        unfold MaxNorm2; dsimp
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        change ℓ_x * MaxNorm2 x' = r * MaxNorm2 u
        rw [hx'_norm]; dsimp [r]; ring
      have hcast_lx : (ℓ_x : ℝ) • intCast2 x' = intCast2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) := by
        unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
      have hrm_lo : X_lo < r * MaxNorm2 u := by
        rw [hcast_lx, realNorm2_intCast2, hnorm_lx] at hx'_lo; exact_mod_cast hx'_lo
      have hrm_hi : r * MaxNorm2 u ≤ X_hi := by
        rw [hcast_lx, realNorm2_intCast2, hnorm_lx] at hx'_hi; exact_mod_cast hx'_hi
      have hu_pos : 1 ≤ MaxNorm2 u := hu_can.maxNorm2_pos
      have hr_hi : r ≤ X_hi := (Nat.le_mul_of_pos_right r hu_pos).trans hrm_hi
      have hr_pos : 1 ≤ r := Nat.mul_pos hℓ_pos hd'_pos
      obtain ⟨hu_lo_sh, hu_hi_sh, _⟩ := dyadic_quot_shell_bounds hr_pos hX_hi hrm_lo hrm_hi
      obtain ⟨_, _, hz_cop, hz1_ne, hz2_ne, _, _, hnsq⟩ :=
        canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz₁
      have hs_ne0 : sQuad z u ≠ 0 := sQuad_ne_zero_of_not_isSquare hu_can.ne_zero hnsq
      have hm_pos : 1 ≤ M₀ * n := Nat.mul_pos hM₀ hn1
      have hpart := (quadSublats_spec hz_cop hz1_ne hz2_ne hm_pos).1
      have hsub_dv := hpart.2.2.1 dv (List.mem_toFinset.mp hdv₁)
      have hdv_r_dvd : (dv.1 : ℤ) ∣ (r : ℤ) * F1Int dv.2 u := by
        have h1 : ((dv.1 : ℤ)) ∣ ((ℓ_x : ℤ) * F1Int dv.2 x') := by
          have hd_iff := (dvd_mul_F1Int_iff_quot_dvd hsub_dv.1 hℓ_pos dv.2 x').mpr hquot_dvd
          have hf_eq : F1Int dv.2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) =
              (ℓ_x : ℤ) * F1Int dv.2 x' := by unfold F1Int; dsimp; ring
          rwa [hf_eq] at hd_iff
        have hf_u : F1Int dv.2 x' = (d' : ℤ) * F1Int dv.2 u := by
          conv_lhs => rw [hx'_rep]
          unfold F1Int; dsimp; ring
        rw [hf_u] at h1
        have hr_z : (r : ℤ) = (ℓ_x : ℤ) * (d' : ℤ) := Nat.cast_mul ℓ_x d'
        rw [hr_z, mul_assoc]; exact h1
      have hm_dvd_r2s : ((M₀ * n : ℕ) : ℤ) ∣ ((r ^ 2 : ℕ) : ℤ) * sQuad z u := by
        have hf_ru : F1Int dv.2 (((r : ℤ) * u.1, (r : ℤ) * u.2)) = (r : ℤ) * F1Int dv.2 u := by
          unfold F1Int; dsimp; ring
        have h1 := hsub_dv.2.2.2.2 (((r : ℤ) * u.1, (r : ℤ) * u.2)) (by rw [hf_ru]; exact hdv_r_dvd)
        have hs_ru : sQuad z (((r : ℤ) * u.1, (r : ℤ) * u.2)) = ((r ^ 2 : ℕ) : ℤ) * sQuad z u := by
          unfold sQuad; dsimp; ring
        rwa [hs_ru] at h1
      have hm_nat_dvd : M₀ * n ∣ r ^ 2 * (sQuad z u).natAbs := by
        have h1 : M₀ * n ∣ (((r ^ 2 : ℕ) : ℤ) * sQuad z u).natAbs :=
          Int.ofNat_dvd_left.mp hm_dvd_r2s
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨hr_gt, hr_hi⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(z, u),
        Finset.mem_product.mpr ⟨hZ_sub hz₁,
          Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (le_of_lt hu_hi_sh), hu_can, hu_lo_sh, hu_hi_sh⟩⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(ℓ_x, M₀ * n),
        Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨⟨d', rfl⟩, by omega⟩,
           Nat.mem_divisors.mpr ⟨hm_nat_dvd,
             Nat.mul_ne_zero (pow_ne_zero 2 (by omega)) (Int.natAbs_ne_zero.mpr hs_ne0)⟩⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨dv, Finset.mem_filter.mpr ⟨hdv₁, hdv_r_dvd⟩, rfl⟩
    have hΦ_inj : Set.InjOn Φ (TotalActive : Set ((ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)) × (ℤ × ℤ)))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨⟨n₁, ℓ₁⟩, ⟨z₁, dv₁, x₁'⟩⟩
      rcases p₂ with ⟨⟨n₂, ℓ₂⟩, ⟨z₂, dv₂, x₂'⟩⟩
      have hr_eq : ℓ₁ * Int.gcd x₁'.1 x₁'.2 = ℓ₂ * Int.gcd x₂'.1 x₂'.2 := congrArg Prod.fst heq
      have hzu_eq := congrArg (fun t => t.2.1) heq
      have hlm_eq := congrArg (fun t => t.2.2.1) heq
      have hdv_eq : dv₁ = dv₂ := congrArg (fun t => t.2.2.2) heq
      have hz_eq : z₁ = z₂ := congrArg Prod.fst hzu_eq
      have hu_eq : posPrimVec2 x₁' = posPrimVec2 x₂' := congrArg Prod.snd hzu_eq
      have hℓ_eq : ℓ₁ = ℓ₂ := congrArg Prod.fst hlm_eq
      have hm_eq : M₀ * n₁ = M₀ * n₂ := congrArg Prod.snd hlm_eq
      have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hM₀ hm_eq
      obtain ⟨nl₁, hnl₁, himg₁⟩ := Finset.mem_biUnion.mp hp₁
      obtain ⟨t₁, ht₁, heq₁⟩ := Finset.mem_image.mp himg₁
      rw [(Prod.mk.inj heq₁).1] at hnl₁
      rw [(Prod.mk.inj heq₁).1, (Prod.mk.inj heq₁).2] at ht₁
      have hℓ1_pos : 1 ≤ ℓ₁ :=
        le_trans hLs_pos (le_of_lt (Finset.mem_Ioc.mp (Finset.mem_product.mp hnl₁).2).1)
      have hd'_eq : Int.gcd x₁'.1 x₁'.2 = Int.gcd x₂'.1 x₂'.2 := by
        rw [← hℓ_eq] at hr_eq
        exact Nat.eq_of_mul_eq_mul_left hℓ1_pos hr_eq
      have hx'2_pos_of : ∀ (n₀ ℓ₀ : ℕ) (z₀ : ℤ × ℤ) (dv₀ : ℕ × (ℤ × ℤ)) (x₀' : ℤ × ℤ),
          1 ≤ ℓ₀ → (z₀, dv₀, x₀') ∈ Active n₀ ℓ₀ → 0 < x₀'.2 := by
        intro n₀ ℓ₀ z₀ dv₀ x₀' hℓ₀ hact
        obtain ⟨z_a, _, hb1⟩ := Finset.mem_biUnion.mp hact
        obtain ⟨dv_a, _, hb2⟩ := Finset.mem_biUnion.mp hb1
        obtain ⟨x_a, hx_a, he_a⟩ := Finset.mem_image.mp hb2
        have hx_eq_a : x_a = x₀' := (Prod.mk.inj (Prod.mk.inj he_a).2).2
        rw [hx_eq_a] at hx_a
        have h2r := (Finset.mem_filter.mp hx_a).2.1.1
        have hℓr : (0 : ℝ) < (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀
        have : (0 : ℝ) < (ℓ₀ : ℝ) * (x₀'.2 : ℝ) := by simpa [intCast2] using h2r
        exact_mod_cast (pos_of_mul_pos_right this hℓr.le)
      have hx1_pos : 0 < x₁'.2 := hx'2_pos_of n₁ ℓ₁ z₁ dv₁ x₁' hℓ1_pos ht₁
      obtain ⟨nl₂, hnl₂, himg₂⟩ := Finset.mem_biUnion.mp hp₂
      obtain ⟨t₂, ht₂, heq₂⟩ := Finset.mem_image.mp himg₂
      rw [(Prod.mk.inj heq₂).1, (Prod.mk.inj heq₂).2] at ht₂
      have hx2_pos : 0 < x₂'.2 := hx'2_pos_of n₂ ℓ₂ z₂ dv₂ x₂' (hℓ_eq ▸ hℓ1_pos) ht₂
      have hrep1 := (posPrimVec2_spec hx1_pos).2.1
      have hrep2 := (posPrimVec2_spec hx2_pos).2.1
      have hx'_eq : x₁' = x₂' := by rw [hrep1, hrep2, hd'_eq, hu_eq]
      rw [hn_eq, hℓ_eq, hz_eq, hdv_eq, hx'_eq]
    have hcard_target :
        (TotalActive.card : ℝ) ≤
          ∑ r ∈ Finset.Ioc (L_sub B) X_hi,
            (((r.divisors.card : ℕ) : ℝ) ^ 5) *
              ∑ zu ∈ Pairs_r r, ((sQuad zu.1 zu.2).natAbs.divisors.card : ℝ) := by
      have h1 : TotalActive.card ≤ Target.card := by
        rw [← Finset.card_image_of_injOn hΦ_inj]; exact Finset.card_le_card hΦ_maps
      have h2 : Target.card ≤
          ∑ r ∈ Finset.Ioc (L_sub B) X_hi,
            ∑ zu ∈ Pairs_r r,
              (r.divisors.card ^ 5) * (sQuad zu.1 zu.2).natAbs.divisors.card := by
        dsimp only [Target]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r hr => ?_)
        have hr_pos : 1 ≤ r := le_trans hLs_pos (le_of_lt (Finset.mem_Ioc.mp hr).1)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun zu hzu => ?_)
        obtain ⟨hz_sh, hu_sh⟩ := Finset.mem_product.mp hzu
        obtain ⟨_, hz_can, hz_nsq, hz_lo_sh, _⟩ := Finset.mem_filter.mp hz_sh
        have hz_gt1 : 1 < MaxNorm2 zu.1 := lt_of_lt_of_le (by omega : 1 < Z₀) hz_lo_sh
        obtain ⟨hz_cop, hz2_pos⟩ := (isCanon2_iff_of_one_lt_maxNorm2 hz_gt1).mp hz_can
        have hz1_ne : zu.1.1 ≠ 0 := fun h0 => hz_nsq ⟨0, by rw [h0]; ring⟩
        obtain ⟨_, hu_can, _, _⟩ := Finset.mem_filter.mp hu_sh
        have hlm_card : ∀ lm ∈ r.divisors ×ˢ (r ^ 2 * (sQuad zu.1 zu.2).natAbs).divisors,
            ((((quadSublats zu.1 lm.2).toFinset).filter
              (fun dv => (dv.1 : ℤ) ∣ (r : ℤ) * F1Int dv.2 zu.2)).image
                (fun dv => (r, zu, lm, dv))).card ≤ r.divisors.card ^ 2 := by
          intro lm hlm
          have hm_pos_lm : 1 ≤ lm.2 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hlm).2
          exact Finset.card_image_le.trans
            (card_quadSublats_dvd_mul_le hz_cop hz1_ne hz2_pos.ne' hu_can.1
              hm_pos_lm hr_pos)
        calc (Finset.biUnion _ _).card
            ≤ ∑ _lm ∈ r.divisors ×ˢ (r ^ 2 * (sQuad zu.1 zu.2).natAbs).divisors,
                r.divisors.card ^ 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum hlm_card)
          _ = (r.divisors.card * (r ^ 2 * (sQuad zu.1 zu.2).natAbs).divisors.card) *
                (r.divisors.card ^ 2) := by
              rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
          _ ≤ (r.divisors.card * ((r.divisors.card ^ 2) * (sQuad zu.1 zu.2).natAbs.divisors.card)) *
                (r.divisors.card ^ 2) := by
              have hr2 : (r ^ 2).divisors.card ≤ r.divisors.card ^ 2 := by
                rw [sq r, sq (r.divisors.card)]; exact divisors_card_mul_le r r
              have hmul_d : (r ^ 2 * (sQuad zu.1 zu.2).natAbs).divisors.card ≤
                  (r.divisors.card ^ 2) * (sQuad zu.1 zu.2).natAbs.divisors.card :=
                (divisors_card_mul_le (r ^ 2) _).trans (Nat.mul_le_mul_right _ hr2)
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul_d)
          _ = (r.divisors.card ^ 5) * (sQuad zu.1 zu.2).natAbs.divisors.card := by ring
      calc (TotalActive.card : ℝ)
          ≤ ((∑ r ∈ Finset.Ioc (L_sub B) X_hi,
              ∑ zu ∈ Pairs_r r,
                (r.divisors.card ^ 5) * (sQuad zu.1 zu.2).natAbs.divisors.card : ℕ) : ℝ) := by
            exact_mod_cast (h1.trans h2)
        _ = ∑ r ∈ Finset.Ioc (L_sub B) X_hi,
              (((r.divisors.card : ℕ) : ℝ) ^ 5) *
                ∑ zu ∈ Pairs_r r, ((sQuad zu.1 zu.2).natAbs.divisors.card : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    have hr_bound : ∀ r ∈ Finset.Ioc (L_sub B) X_hi,
        (((r.divisors.card : ℕ) : ℝ) ^ 5) *
          (∑ zu ∈ Pairs_r r, ((sQuad zu.1 zu.2).natAbs.divisors.card : ℝ)) ≤
        36 * (10 : ℝ) ^ 38 * (divisorsPow16Const ^ 3) * ((Real.log B) ^ 24) *
          (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) *
          ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
      intro r hr
      obtain ⟨hr_gt, hr_hi⟩ := Finset.mem_Ioc.mp hr
      have hr1 : 1 ≤ r := le_trans hLs_pos (le_of_lt hr_gt)
      have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hU₀_ge1 : 1 ≤ U₀ r := Nat.le_add_left 1 (X_lo / r)
      have hU₀_B : U₀ r ≤ Nat.floor B := by
        have : U₀ r ≤ X_hi :=
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.div_le_self X_lo r) hX_lt)
        exact this.trans hX_B
      have hU₀_le : (U₀ r : ℝ) ≤ (3 * (X_lo : ℝ)) / (r : ℝ) := by
        dsimp [U₀]
        have h1 : ((X_lo / r : ℕ) : ℝ) ≤ (X_lo : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hr_r]
          exact_mod_cast Nat.div_mul_le_self X_lo r
        have h2 : (1 : ℝ) ≤ (2 * (X_lo : ℝ)) / (r : ℝ) := by
          rw [le_div_iff₀ hr_r, one_mul]
          have : r ≤ 2 * X_lo := hr_hi.trans hX_hi
          exact_mod_cast this
        have h3 : (X_lo : ℝ) / (r : ℝ) + (2 * (X_lo : ℝ)) / (r : ℝ) =
            (3 * (X_lo : ℝ)) / (r : ℝ) := by ring
        push_cast; linarith only [h1, h2, h3]
      have htau5 : (((r.divisors.card : ℕ) : ℝ) ^ 5) ≤
          (divisorsPow16Const ^ 2) * Real.sqrt (r : ℝ) := by
        have hd1 : (1 : ℝ) ≤ ((r.divisors.card : ℕ) : ℝ) := by
          have : 1 ∈ r.divisors := Nat.one_mem_divisors.mpr (by omega)
          exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
        have h58 : (((r.divisors.card : ℕ) : ℝ) ^ 5) ≤ (((r.divisors.card : ℕ) : ℝ) ^ 8) :=
          pow_le_pow_right₀ hd1 (by omega)
        have hq4 := divisors_card_pow4_le_q4_reg hr1
        calc (((r.divisors.card : ℕ) : ℝ) ^ 5)
            ≤ (((r.divisors.card : ℕ) : ℝ) ^ 4) ^ 2 := by
              calc (((r.divisors.card : ℕ) : ℝ) ^ 5) ≤ (((r.divisors.card : ℕ) : ℝ) ^ 8) := h58
                _ = (((r.divisors.card : ℕ) : ℝ) ^ 4) ^ 2 := by ring
          _ ≤ (divisorsPow16Const * Real.sqrt (Real.sqrt (r : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hq4 2
          _ = (divisorsPow16Const ^ 2) * Real.sqrt (r : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hzu_le :
          (∑ zu ∈ Pairs_r r, ((sQuad zu.1 zu.2).natAbs.divisors.card : ℝ)) ≤
            36 * (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
              (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2) := by
        let U_any := (intBox2 (2 * U₀ r)).filter fun u => U₀ r ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ r
        have hsub_u : Pairs_r r ⊆ Z_shell ×ˢ U_any := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          obtain ⟨hb, _, h1, h2⟩ := Finset.mem_filter.mp hp2
          exact Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩
        have h1 : (∑ zu ∈ Pairs_r r, ((sQuad zu.1 zu.2).natAbs.divisors.card : ℝ)) ≤
            ∑ zu ∈ Z_shell ×ˢ U_any,
              ((∑ m ∈ (sQuad zu.1 zu.2).natAbs.divisors, m.divisors.card : ℕ) : ℝ) :=
          le_trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => Nat.cast_nonneg _))
            (Finset.sum_le_sum fun zu _ =>
              Nat.cast_le.mpr (divisors_card_le_sum_divisors_card (sQuad zu.1 zu.2).natAbs))
        have h2 := sum_tau2_sQuad_any_u_right_le hB hZ₀_ge1 hU₀_ge1 hZ₀_B hU₀_B
        have hU2 : ((U₀ r : ℝ) ^ 2) ≤ (9 * ((X_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2) := by
          calc ((U₀ r : ℝ) ^ 2) ≤ ((3 * (X_lo : ℝ)) / (r : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hU₀_le 2
            _ = (9 * ((X_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2) := by ring
        have hZ2 : ((Z₀ : ℝ) ^ 2) ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
          have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ₀_r 2
          linarith only [hp]
        have hUZ : ((U₀ r : ℝ) ^ 2) * ((Z₀ : ℝ) ^ 2) ≤
            (36 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2) := by
          calc ((U₀ r : ℝ) ^ 2) * ((Z₀ : ℝ) ^ 2)
              ≤ ((9 * ((X_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2)) * (4 * ((Z_lo : ℝ) ^ 2)) :=
                mul_le_mul hU2 hZ2 (sq_nonneg _) (by positivity)
            _ = (36 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2) := by ring
        refine (h1.trans h2).trans ?_
        calc (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
                (((U₀ r : ℝ) ^ 2) * ((Z₀ : ℝ) ^ 2))
            ≤ (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
                ((36 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hUZ
                (mul_nonneg (mul_nonneg (h10_nn 38) hC16_nn) (pow_nonneg hL_pos.le 24))
          _ = 36 * (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
                (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2) := by
              generalize (10 : ℝ) ^ 38 = c38; ring
      have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_r
      have hsr_sq : (r : ℝ) = (Real.sqrt (r : ℝ)) ^ 2 := (Real.sq_sqrt hr_r.le).symm
      calc (((r.divisors.card : ℕ) : ℝ) ^ 5) *
              (∑ zu ∈ Pairs_r r, ((sQuad zu.1 zu.2).natAbs.divisors.card : ℝ))
          ≤ ((divisorsPow16Const ^ 2) * Real.sqrt (r : ℝ)) *
              (36 * (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
                (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) / ((r : ℝ) ^ 2)) :=
            mul_le_mul htau5 hzu_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
              (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        _ = 36 * (10 : ℝ) ^ 38 * (divisorsPow16Const ^ 3) * ((Real.log B) ^ 24) *
              (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) *
              ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
            generalize (10 : ℝ) ^ 38 = c38
            generalize (Real.log B) ^ 24 = l24
            set sr := Real.sqrt (r : ℝ)
            rw [hsr_sq]
            field_simp [hsr_pos.ne']
    have hsqrt_Ls : ((Real.log B) ^ 40) / 2 ≤ Real.sqrt (L_sub B : ℝ) := by
      have hsq : (((Real.log B) ^ 40) / 2) ^ 2 ≤ (L_sub B : ℝ) := by
        calc (((Real.log B) ^ 40) / 2) ^ 2 = (((Real.log B) ^ 40) ^ 2) / 4 := by ring
          _ = ((Real.log B) ^ 80) / 4 := by rw [pow_mul_eq_r2 (k := 80) (by omega)]
          _ ≤ ((Real.log B) ^ 80) / 2 :=
              div_le_div_of_nonneg_left (pow_nonneg hL_pos.le 80) (by norm_num) (by norm_num)
          _ ≤ (L_sub B : ℝ) := hLs_lo
      calc ((Real.log B) ^ 40) / 2
          = Real.sqrt ((((Real.log B) ^ 40) / 2) ^ 2) :=
              (Real.sqrt_sq (div_nonneg (pow_nonneg hL_pos.le 40) (by norm_num))).symm
        _ ≤ Real.sqrt (L_sub B : ℝ) := Real.sqrt_le_sqrt hsq
    have hsum_r :
        (∑ r ∈ Finset.Ioc (L_sub B) X_hi, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) ≤
          4 / ((Real.log B) ^ 40) := by
      calc (∑ r ∈ Finset.Ioc (L_sub B) X_hi, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)))
          ≤ 2 / Real.sqrt (L_sub B : ℝ) := sum_Ioc_inv_mul_sqrt_le hLs_pos
        _ ≤ 2 / (((Real.log B) ^ 40) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (div_pos (pow_pos hL_pos 40) zero_lt_two) hsqrt_Ls
        _ = 4 / ((Real.log B) ^ 40) := by ring
    have hswap_inner :
        (∑ n ∈ Finset.Icc 1 N_max,
          ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
              ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
                (ArithmeticFunction.moebius ℓ_x : ℝ) *
                  xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                    (E₀ n) (c_inv n) (S_cut n) z dv.2) =
        ∑ n ∈ Finset.Icc 1 N_max,
          ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
                (ArithmeticFunction.moebius ℓ_x : ℝ) *
                  xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                    (E₀ n) (c_inv n) (S_cut n) z dv.2 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
    have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
    have hc_46 : (9216 : ℝ) * (10 : ℝ) ^ 38 ≤ (10 : ℝ) ^ 46 := by
      have h8 : (9216 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
      calc (9216 : ℝ) * (10 : ℝ) ^ 38 ≤ (10 : ℝ) ^ 8 * (10 : ℝ) ^ 38 :=
            mul_le_mul_of_nonneg_right h8 (h10_nn 38)
        _ = (10 : ℝ) ^ 46 := pow_add_eq_r2 (by omega)
    rw [hswap_inner]
    calc |(∑ n ∈ Finset.Icc 1 N_max, ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi, _)|
        ≤ ∑ n ∈ Finset.Icc 1 N_max, ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
            ((Active n ℓ_x).card : ℝ) * M_sup :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun n hn =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ_x hℓ =>
                hpt_slice n hn ℓ_x hℓ))
      _ = (TotalActive.card : ℝ) * M_sup := by
          simp_rw [← Finset.sum_mul]; rw [htot_sum]
      _ ≤ (∑ r ∈ Finset.Ioc (L_sub B) X_hi,
            36 * (10 : ℝ) ^ 38 * (divisorsPow16Const ^ 3) * ((Real.log B) ^ 24) *
              (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) *
              ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)))) * M_sup :=
          mul_le_mul_of_nonneg_right
            (hcard_target.trans (Finset.sum_le_sum hr_bound)) hMsup_nn
      _ = (36 * (10 : ℝ) ^ 38 * (divisorsPow16Const ^ 3) * ((Real.log B) ^ 24) *
            (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) * M_sup) *
            (∑ r ∈ Finset.Ioc (L_sub B) X_hi, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
          rw [← Finset.mul_sum]; generalize (10 : ℝ) ^ 38 = c38; ring
      _ ≤ (36 * (10 : ℝ) ^ 38 * (divisorsPow16Const ^ 3) * ((Real.log B) ^ 24) *
            (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) * M_sup) *
            (4 / ((Real.log B) ^ 40)) :=
          mul_le_mul_of_nonneg_left hsum_r
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h10_nn 38))
                  (pow_nonneg hC16_nn 3)) (pow_nonneg hL_pos.le 24))
                (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hMsup_nn)
      _ = ((9216 : ℝ) * (10 : ℝ) ^ 38 * (divisorsPow16Const ^ 3) * B) /
            ((Real.log B) ^ 15) := by
          dsimp only [M_sup]
          have h40 : (Real.log B) ^ 40 = ((Real.log B) ^ 15) * ((Real.log B) ^ 25) :=
            (pow_add_eq_r2 (a := Real.log B) (m := 15) (n := 25) (k := 40) (by omega)).symm
          have h25 : ((Real.log B) ^ 24) * Real.log B = (Real.log B) ^ 25 :=
            (pow_succ (Real.log B) 24).symm
          rw [h40]
          have h15_ne : (Real.log B) ^ 15 ≠ 0 := pow_ne_zero 15 hL_pos.ne'
          have h25_ne : (Real.log B) ^ 25 ≠ 0 := pow_ne_zero 25 hL_pos.ne'
          generalize (10 : ℝ) ^ 38 = c38
          have hnum_eq :
              (36 * c38 * (divisorsPow16Const ^ 3) * ((Real.log B) ^ 24) *
                (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) *
                ((64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)))) *
                (4 / (((Real.log B) ^ 15) * ((Real.log B) ^ 25))) =
              (((9216 * c38 * (divisorsPow16Const ^ 3) * B) *
                  (((Real.log B) ^ 24) * Real.log B)) /
                (((Real.log B) ^ 15) * ((Real.log B) ^ 25))) := by
            generalize (Real.log B) ^ 24 = l24
            generalize (Real.log B) ^ 15 = l15 at h15_ne ⊢
            generalize (Real.log B) ^ 25 = l25 at h25_ne ⊢
            field_simp [hX_pos.ne', hZ_pos.ne', h15_ne, h25_ne]; ring
          rw [hnum_eq, h25, mul_div_mul_right _ _ h25_ne]
      _ ≤ ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 6) :=
          div_le_div₀
            (mul_nonneg (mul_nonneg (h10_nn 46) (pow_nonneg hC16_nn 3)) hB_pos.le)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_46 (pow_nonneg hC16_nn 3)) hB_pos.le)
            (pow_pos hL_pos 6)
            (pow_le_pow_right₀ (by linarith only [hL]) (by omega))
  · rw [not_and_or] at hbox_ne
    rcases hbox_ne with hX_ge | hZ_ge
    · have h0 : ∀ (n ℓ_x : ℕ) (z : ℤ × ℤ) (dv : ℕ × (ℤ × ℤ)),
          xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
            (E₀ n) (c_inv n) (S_cut n) z dv.2 = 0 := by
        intro n ℓ_x z dv
        unfold xSublatZSlice
        refine Finset.sum_eq_zero fun x' hx' => ?_
        obtain ⟨_, ⟨_, hlo, hhi, _⟩, _⟩ := Finset.mem_filter.mp hx'
        exfalso
        have hlt : (X_lo : ℝ) < (X_hi : ℝ) := lt_of_lt_of_le hlo hhi
        exact hX_ge (by exact_mod_cast hlt)
      simp only [h0, mul_zero, Finset.sum_const_zero, abs_zero]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (h10_nn 46) (pow_nonneg hC16_nn 3)) hB_pos.le)
        (pow_nonneg hL_pos.le 6)
    · have hempty : canonNonSqZFinset Z_lo Z_hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hcan_a, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hcan_a
        exact hZ_ge (lt_of_lt_of_le hlo hhi)
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (h10_nn 46) (pow_nonneg hC16_nn 3)) hB_pos.le)
        (pow_nonneg hL_pos.le 6)

/-! ### Section 3: Regime 2 (`Z_lo < X_lo`) Inner `x`-Head (`1 ≤ ℓ_x ≤ L_sub B`) Reduction -/

/-- General `k`-th divisor-power harmonic bound `∑_{d=1}^N τ(d)^k / d ≤ (1 + log N)^(2^k)`. -/
lemma sum_divisors_pow_div_Icc_le (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (((d.divisors.card : ℕ) : ℝ) ^ k) / (d : ℝ)) ≤
      (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, Nat.pow_zero, pow_one] using sum_inv_Icc_le_one_add_log hN
  | succ k ih =>
    let S : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 N).biUnion fun d =>
        d.divisors.image fun a => (a, d / a)
    have hlhs :
        (∑ d ∈ Finset.Icc 1 N, (((d.divisors.card : ℕ) : ℝ) ^ (k + 1)) / (d : ℝ)) =
          ∑ ab ∈ S, ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k) / (((ab.1 * ab.2 : ℕ) : ℝ)) := by
      dsimp only [S]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.inj h).1)]
        have hcongr :
            (∑ a ∈ d.divisors,
                ((((a * (d / a)).divisors.card : ℕ) : ℝ) ^ k) / (((a * (d / a) : ℕ) : ℝ))) =
              ∑ _a ∈ d.divisors, (((d.divisors.card : ℕ) : ℝ) ^ k) / (d : ℝ) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
      · intro d₁ _ d₂ _ hne
        unfold Function.onFun; rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
        have hd1 : a₁ * (d₁ / a₁) = d₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₁)
        have hd2 : a₂ * (d₂ / a₂) = d₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₂)
        have ha_eq : a₂ = a₁ := (Prod.mk.inj heq).1
        have hq_eq : d₂ / a₂ = d₁ / a₁ := (Prod.mk.inj heq).2
        apply hne
        calc d₁ = a₁ * (d₁ / a₁) := hd1.symm
          _ = a₂ * (d₂ / a₂) := by rw [← hq_eq, ← ha_eq]
          _ = d₂ := hd2
    have hS_sub : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      intro ab hab
      obtain ⟨d, hd, himg⟩ := Finset.mem_biUnion.mp hab
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp himg
      have ha_dvd : a ∣ d := Nat.dvd_of_mem_divisors ha
      have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
      have haN : a ≤ N := (Nat.le_of_dvd hd1 ha_dvd).trans hdN
      have hb1 : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd1 ha_dvd) ha1
      have hbN : d / a ≤ N := (Nat.div_le_self d a).trans hdN
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩
    have hpt : ∀ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k) / (((ab.1 * ab.2 : ℕ) : ℝ)) ≤
          ((((ab.1.divisors.card : ℕ) : ℝ) ^ k) / (ab.1 : ℝ)) *
            ((((ab.2.divisors.card : ℕ) : ℝ) ^ k) / (ab.2 : ℝ)) := by
      intro ab _
      have hmul : (((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ≤
          ((ab.1.divisors.card : ℕ) : ℝ) * ((ab.2.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast divisors_card_mul_le ab.1 ab.2
      have hpow : ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k) ≤
          (((ab.1.divisors.card : ℕ) : ℝ) ^ k) * (((ab.2.divisors.card : ℕ) : ℝ) ^ k) := by
        calc ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k)
            ≤ (((ab.1.divisors.card : ℕ) : ℝ) * ((ab.2.divisors.card : ℕ) : ℝ)) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hmul k
          _ = (((ab.1.divisors.card : ℕ) : ℝ) ^ k) * (((ab.2.divisors.card : ℕ) : ℝ) ^ k) :=
              mul_pow _ _ k
      calc ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k) / (((ab.1 * ab.2 : ℕ) : ℝ))
          ≤ ((((ab.1.divisors.card : ℕ) : ℝ) ^ k) * (((ab.2.divisors.card : ℕ) : ℝ) ^ k)) /
              ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
            rw [Nat.cast_mul]
            exact div_le_div_of_nonneg_right hpow (by positivity)
        _ = ((((ab.1.divisors.card : ℕ) : ℝ) ^ k) / (ab.1 : ℝ)) *
              ((((ab.2.divisors.card : ℕ) : ℝ) ^ k) / (ab.2 : ℝ)) :=
            (div_mul_div_comm _ _ _ _).symm
    have hprod_eq :
        (∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            ((((ab.1.divisors.card : ℕ) : ℝ) ^ k) / (ab.1 : ℝ)) *
              ((((ab.2.divisors.card : ℕ) : ℝ) ^ k) / (ab.2 : ℝ))) =
          (∑ d ∈ Finset.Icc 1 N, (((d.divisors.card : ℕ) : ℝ) ^ k) / (d : ℝ)) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hlhs]
    calc (∑ ab ∈ S, ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k) / (((ab.1 * ab.2 : ℕ) : ℝ)))
        ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            ((((ab.1 * ab.2).divisors.card : ℕ) : ℝ) ^ k) / (((ab.1 * ab.2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            ((((ab.1.divisors.card : ℕ) : ℝ) ^ k) / (ab.1 : ℝ)) *
              ((((ab.2.divisors.card : ℕ) : ℝ) ^ k) / (ab.2 : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (∑ d ∈ Finset.Icc 1 N, (((d.divisors.card : ℕ) : ℝ) ^ k) / (d : ℝ)) ^ 2 := hprod_eq
      _ ≤ ((1 + Real.log (N : ℝ)) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ih 2
      _ = (1 + Real.log (N : ℝ)) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, Nat.pow_succ]

/-- Weighted `τ(M₀ * n)` moment of `∑_{z ∈ canonNonSqZFinset} quadSublatWeight z (M₀ * n)`. -/
private lemma sum_n_zNsq_tau_mul_quadSublatWeight_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_lo : 1 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀) :
    (∑ n ∈ Finset.Icc 1 N_max,
        (((M₀ * n).divisors.card : ℕ) : ℝ) *
          (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n))) ≤
      (10 : ℝ) ^ 18 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 42) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  rcases eq_zero_or_pos N_max with rfl | hN_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg (h10_nn 18) hC16_nn) (sq_nonneg _))
      (pow_nonneg hL_pos.le 42)
  · have hN1 : 1 ≤ N_max := hN_pos
    have hZhi_le : (Z_hi : ℝ) ^ 2 ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
      have h1 : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      linarith only [h2]
    have hS_box : canonNonSqZFinset Z_lo Z_hi ⊆ intBox2 Z_hi := fun z hz =>
      (canonNonSqZFinset_props hZ_lo hz).1
    have hS_prim : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
        Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 := fun z hz => by
      obtain ⟨_, _, hcop, h1, h2, _, _, _⟩ := canonNonSqZFinset_props hZ_lo hz
      exact ⟨hcop, h1, h2⟩
    have hM₀_tau_le : ((M₀.divisors.card : ℕ) : ℝ) ≤ (M₀ : ℝ) := by
      have hsub : M₀.divisors ⊆ Finset.Icc 1 M₀ := fun d hd => by
        have hdv := (Nat.mem_divisors.mp hd).1
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdv hM₀, Nat.le_of_dvd hM₀ hdv⟩
      have hcard : M₀.divisors.card ≤ M₀ := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact_mod_cast hcard
    have hM₀_q4 : Real.sqrt (Real.sqrt (M₀ : ℝ)) ≤ (Real.log B) ^ 10 := by
      set q := Real.sqrt (Real.sqrt (M₀ : ℝ))
      have hq4 : q ^ 4 = (M₀ : ℝ) := by
        have : q ^ 4 = (q ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg M₀)]
      have hl4 : ((Real.log B) ^ 10) ^ 4 = (Real.log B) ^ 40 :=
        pow_mul_eq_r2 (by omega)
      have hle4 : q ^ 4 ≤ ((Real.log B) ^ 10) ^ 4 := by rw [hq4, hl4]; exact hM₀_hi
      by_contra hgt
      have hgt' : (Real.log B) ^ 10 < q := lt_of_not_ge hgt
      exact (pow_lt_pow_left₀ hgt' (pow_nonneg hL_pos.le 10) (by omega : 4 ≠ 0)).not_ge hle4
    have hM₀_pow5 :
        (((M₀.divisors.card : ℕ) : ℝ) ^ 5) / (M₀ : ℝ) ≤
          divisorsPow16Const * ((Real.log B) ^ 10) := by
      have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
      have hdiv1 : ((M₀.divisors.card : ℕ) : ℝ) / (M₀ : ℝ) ≤ 1 :=
        (div_le_one hM₀_pos).mpr hM₀_tau_le
      have hp4 := divisors_card_pow4_le_q4_reg hM₀
      calc (((M₀.divisors.card : ℕ) : ℝ) ^ 5) / (M₀ : ℝ)
          = (((M₀.divisors.card : ℕ) : ℝ) ^ 4) * (((M₀.divisors.card : ℕ) : ℝ) / (M₀ : ℝ)) := by
            ring
        _ ≤ (divisorsPow16Const * Real.sqrt (Real.sqrt (M₀ : ℝ))) * 1 :=
            mul_le_mul hp4 hdiv1 (by positivity) (by positivity)
        _ ≤ divisorsPow16Const * ((Real.log B) ^ 10) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hM₀_q4 hC16_nn
    have hN_le_B2 : (N_max : ℝ) ≤ 2 * (B ^ 2) := by
      have h1 : N_max ≤ Nat.sqrt (2 * X_hi ^ 2 * Z_hi) :=
        hN_max.trans (Nat.sqrt_le_sqrt (Nat.div_le_self _ _))
      have h2 : 2 * X_hi ^ 2 * Z_hi ≤ (2 * X_hi * Z_hi) ^ 2 := by
        by_cases hZ0 : Z_hi = 0
        · simp [hZ0]
        · have hZ1 : 1 ≤ Z_hi := Nat.pos_of_ne_zero hZ0
          nlinarith
      have h3 : N_max ≤ 2 * X_hi * Z_hi :=
        h1.trans ((Nat.sqrt_le_sqrt h2).trans (by rw [sq, Nat.sqrt_eq]))
      have h4 : (N_max : ℝ) ≤ 2 * (Nat.floor B : ℝ) * (Nat.floor B : ℝ) := by
        have : N_max ≤ 2 * Nat.floor B * Nat.floor B :=
          h3.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hX_B) hZ_B)
        exact_mod_cast this
      calc (N_max : ℝ) ≤ 2 * (Nat.floor B : ℝ) * (Nat.floor B : ℝ) := h4
        _ ≤ 2 * B * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) zero_le_two)
              (Nat.floor_le hB_pos.le) (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (B ^ 2) := by ring
    have hlogN : 1 + Real.log (N_max : ℝ) ≤ 3 * Real.log B := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 :=
          (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two this
          _ = 1 := Real.log_exp 1
      have hN_pos_r : (0 : ℝ) < (N_max : ℝ) := by exact_mod_cast hN1
      have hl : Real.log (N_max : ℝ) ≤ Real.log 2 + 2 * Real.log B := by
        calc Real.log (N_max : ℝ) ≤ Real.log (2 * (B ^ 2)) := Real.log_le_log hN_pos_r hN_le_B2
          _ = Real.log 2 + Real.log (B ^ 2) := Real.log_mul two_ne_zero (pow_ne_zero 2 hB_pos.ne')
          _ = Real.log 2 + 2 * Real.log B := by rw [Real.log_pow]; ring
      linarith only [hL, hlog2, hl]
    have hsum_n :
        (∑ n ∈ Finset.Icc 1 N_max, (((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) ≤
          ((3 : ℝ) ^ 32) * ((Real.log B) ^ 32) := by
      have h1 := sum_divisors_pow_div_Icc_le 5 hN1
      have h25 : (2 ^ 5 : ℕ) = 32 := by norm_num
      rw [h25] at h1
      have hnn : 0 ≤ 1 + Real.log (N_max : ℝ) := by
        have : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hN1
        linarith [Real.log_nonneg this]
      calc (∑ n ∈ Finset.Icc 1 N_max, (((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ))
          ≤ (1 + Real.log (N_max : ℝ)) ^ 32 := h1
        _ ≤ (3 * Real.log B) ^ 32 := pow_le_pow_left₀ hnn hlogN 32
        _ = ((3 : ℝ) ^ 32) * ((Real.log B) ^ 32) := mul_pow 3 (Real.log B) 32
    have hpt : ∀ n ∈ Finset.Icc 1 N_max,
        (((M₀ * n).divisors.card : ℕ) : ℝ) *
          (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)) ≤
        (16 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 10)) *
          ((((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ hn1
      have hz_sum := sum_zBox_quadSublatWeight_le hm1 Z_hi hS_box hS_prim
      have hmul_tau : (((M₀ * n).divisors.card : ℕ) : ℝ) ≤
          ((M₀.divisors.card : ℕ) : ℝ) * ((n.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast divisors_card_mul_le M₀ n
      have hpow5 : ((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) ≤
          (((M₀.divisors.card : ℕ) : ℝ) ^ 5) * (((n.divisors.card : ℕ) : ℝ) ^ 5) := by
        calc ((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5)
            ≤ (((M₀.divisors.card : ℕ) : ℝ) * ((n.divisors.card : ℕ) : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hmul_tau 5
          _ = (((M₀.divisors.card : ℕ) : ℝ) ^ 5) * (((n.divisors.card : ℕ) : ℝ) ^ 5) :=
              mul_pow _ _ 5
      calc (((M₀ * n).divisors.card : ℕ) : ℝ) *
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n))
          ≤ (((M₀ * n).divisors.card : ℕ) : ℝ) *
              ((4 * ((Z_hi : ℝ) ^ 2) * ((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 4)) /
                ((M₀ * n : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hz_sum (Nat.cast_nonneg _)
        _ = (4 * ((Z_hi : ℝ) ^ 2)) *
              (((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) / ((M₀ : ℝ) * (n : ℝ))) := by
            push_cast; ring
        _ ≤ (16 * ((Z_lo : ℝ) ^ 2)) *
              (((((M₀.divisors.card : ℕ) : ℝ) ^ 5) * (((n.divisors.card : ℕ) : ℝ) ^ 5)) /
                ((M₀ : ℝ) * (n : ℝ))) := by
            refine mul_le_mul (by linarith only [hZhi_le])
              (div_le_div_of_nonneg_right hpow5 (by positivity))
              (by positivity) (by positivity)
        _ = (16 * ((Z_lo : ℝ) ^ 2)) * ((((M₀.divisors.card : ℕ) : ℝ) ^ 5) / (M₀ : ℝ)) *
              ((((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) := by ring
        _ ≤ (16 * ((Z_lo : ℝ) ^ 2)) * (divisorsPow16Const * ((Real.log B) ^ 10)) *
              ((((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM₀_pow5 (by positivity)) (by positivity)
        _ = (16 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 10)) *
              ((((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) := by ring
    have hc18 : (16 : ℝ) * ((3 : ℝ) ^ 32) ≤ (10 : ℝ) ^ 18 := by
      have h3 : (3 : ℝ) ^ 32 = ((3 : ℝ) ^ 2) ^ 16 :=
        (pow_mul_eq_r2 (m := 2) (n := 16) (k := 32) (by omega)).symm
      have h3_le : ((3 : ℝ) ^ 2) ^ 16 ≤ (10 : ℝ) ^ 16 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) 16
      have h16 : (16 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
      rw [h3]
      calc (16 : ℝ) * (((3 : ℝ) ^ 2) ^ 16)
          ≤ ((10 : ℝ) ^ 2) * ((10 : ℝ) ^ 16) :=
            mul_le_mul h16 h3_le (by positivity) (h10_nn 2)
        _ = (10 : ℝ) ^ 18 := pow_add_eq_r2 (by omega)
    calc (∑ n ∈ Finset.Icc 1 N_max,
            (((M₀ * n).divisors.card : ℕ) : ℝ) *
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)))
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            (16 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 10)) *
              ((((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (16 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 10)) *
            (∑ n ∈ Finset.Icc 1 N_max, (((n.divisors.card : ℕ) : ℝ) ^ 5) / (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (16 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 10)) *
            (((3 : ℝ) ^ 32) * ((Real.log B) ^ 32)) :=
          mul_le_mul_of_nonneg_left hsum_n
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC16_nn) (sq_nonneg _))
              (pow_nonneg hL_pos.le 10))
      _ = ((16 : ℝ) * ((3 : ℝ) ^ 32)) * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) *
            (((Real.log B) ^ 10) * ((Real.log B) ^ 32)) := by ring
      _ ≤ (10 : ℝ) ^ 18 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 42) := by
          rw [pow_add_eq_r2 (m := 10) (n := 32) (k := 42) (by omega)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc18 hC16_nn) (sq_nonneg _))
            (pow_nonneg hL_pos.le 42)

/-- **Step R2-2b**: Completing the truncated `x`-Möbius series `1 ≤ ℓ_x ≤ L_sub B` to
`primLatConst * ∏_{p ∣ M₀ * n} p / (p + 1) * quadSublatWeight z (M₀ * n)` incurs total error
`O(divisorsPow16Const * B / (log B)⁶)`. -/
private lemma abs_regime2_x_series_tail_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    (E₀ c_inv S_cut : ℕ → ℝ) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          ((∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
              ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
                ((ArithmeticFunction.moebius ℓ_x : ℝ) /
                  ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) -
            ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
              quadSublatWeight z (M₀ * n) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)))| ≤
      ((10 : ℝ) ^ 23 * divisorsPow16Const * B) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor
      (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  obtain ⟨hLs_pos, hLs_lo, _⟩ := L_sub_bounds hB
  have hLs_r_pos : (0 : ℝ) < (L_sub B : ℝ) := by exact_mod_cast hLs_pos
  have hpt : ∀ n ∈ Finset.Icc 1 N_max, ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
      |((∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ((ArithmeticFunction.moebius ℓ_x : ℝ) /
                ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) -
          ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            quadSublatWeight z (M₀ * n) *
              xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z))| ≤
        ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (L_sub B : ℝ))) *
          ((((M₀ * n).divisors.card : ℕ) : ℝ) * quadSublatWeight z (M₀ * n)) := by
    intro n hn z hz
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ hn1
    obtain ⟨_, _, hz_cop, hz1, hz2, hz_lo, _, _⟩ := canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz
    obtain ⟨hx_nn, hx_hi⟩ := xContZSlice_bounds hB hX_ge1 hX_hi hZ_ge2 (E₀ n) (c_inv n) (S_cut n) hz_lo.le
    have hpart := (quadSublats_spec hz_cop hz1 hz2 hm1).1
    have hqw := quadSublatWeight_eq_sum_toFinset hz_cop hz1 hz2 hm1
    have hdiff_eq :
        ((∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ((ArithmeticFunction.moebius ℓ_x : ℝ) /
                ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) -
          ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            quadSublatWeight z (M₀ * n) *
              xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)) =
        (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ((∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              (ArithmeticFunction.moebius ℓ_x : ℝ) /
                ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) -
            ((primLatConst / (dv.1 : ℝ)) *
              ∏ p ∈ dv.1.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))))) *
          xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z := by
      have hl1 :
          (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ((ArithmeticFunction.moebius ℓ_x : ℝ) /
                ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) =
          (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              (ArithmeticFunction.moebius ℓ_x : ℝ) /
                ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
            xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun dv _ => (Finset.sum_mul _ _ _).symm
      have hl2 :
          ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset, (1 : ℝ) / (dv.1 : ℝ))) =
          ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            (primLatConst / (dv.1 : ℝ)) *
              ∏ p ∈ dv.1.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun dv hdv => ?_
        have hsub_dv := hpart.2.2.1 dv (List.mem_toFinset.mp hdv)
        rw [primeFactors_dv_eq_of_isQuadCyclicSublat hm1 hsub_dv]
        ring
      rw [hl1, hqw, hl2, ← sub_mul, Finset.sum_sub_distrib]
    rw [hdiff_eq, abs_mul, abs_of_nonneg hx_nn]
    have hdv_sum :
        |(∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ((∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
                (ArithmeticFunction.moebius ℓ_x : ℝ) /
                  ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) -
              ((primLatConst / (dv.1 : ℝ)) *
                ∏ p ∈ dv.1.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)))))| ≤
          ((2 * (((M₀ * n).divisors.card : ℕ) : ℝ)) / (L_sub B : ℝ)) *
            quadSublatWeight z (M₀ * n) := by
      rw [hqw, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun dv hdv => ?_)
      have hsub_dv := hpart.2.2.1 dv (List.mem_toFinset.mp hdv)
      rw [abs_sub_comm]
      have htail := abs_tsum_moebius_div_quot_gcd_sq_sub_sum_le hsub_dv.1 hLs_pos
      have htau_sub : dv.1.divisors.card ≤ (M₀ * n).divisors.card :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hsub_dv.2.1)
      have htau_r : ((dv.1.divisors.card : ℕ) : ℝ) ≤ (((M₀ * n).divisors.card : ℕ) : ℝ) := by
        exact_mod_cast htau_sub
      calc |((primLatConst / (dv.1 : ℝ)) *
                ∏ p ∈ dv.1.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) -
              ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
                (ArithmeticFunction.moebius ℓ_x : ℝ) /
                  ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))|
          ≤ (2 * ((dv.1.divisors.card : ℕ) : ℝ)) / ((dv.1 : ℝ) * (L_sub B : ℝ)) := htail
        _ ≤ (2 * (((M₀ * n).divisors.card : ℕ) : ℝ)) / ((dv.1 : ℝ) * (L_sub B : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left htau_r zero_le_two) (by positivity)
        _ = ((2 * (((M₀ * n).divisors.card : ℕ) : ℝ)) / (L_sub B : ℝ)) * ((1 : ℝ) / (dv.1 : ℝ)) := by
            ring
    calc |∑ dv ∈ (quadSublats z (M₀ * n)).toFinset, _| *
            xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z
        ≤ (((2 * (((M₀ * n).divisors.card : ℕ) : ℝ)) / (L_sub B : ℝ)) *
            quadSublatWeight z (M₀ * n)) *
            ((1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) :=
          mul_le_mul hdv_sum hx_hi hx_nn
            (mul_nonneg (by positivity) (quadSublatListWeight_nonneg _))
      _ = ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (L_sub B : ℝ))) *
            ((((M₀ * n).divisors.card : ℕ) : ℝ) * quadSublatWeight z (M₀ * n)) := by ring
  have hmom := sum_n_zNsq_tau_mul_quadSublatWeight_le hB hX_B (by omega : 1 ≤ Z_lo) hZ_hi hZ_B
    hM₀ hM₀_hi hN_max
  have hc23 : (4096 : ℝ) * (10 : ℝ) ^ 18 ≤ (10 : ℝ) ^ 23 := by
    have h5 : (4096 : ℝ) ≤ (10 : ℝ) ^ 5 := by norm_num
    calc (4096 : ℝ) * (10 : ℝ) ^ 18 ≤ (10 : ℝ) ^ 5 * (10 : ℝ) ^ 18 :=
          mul_le_mul_of_nonneg_right h5 (h10_nn 18)
      _ = (10 : ℝ) ^ 23 := pow_add_eq_r2 (by omega)
  calc |(∑ n ∈ Finset.Icc 1 N_max, ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, _)|
      ≤ ∑ n ∈ Finset.Icc 1 N_max, ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (L_sub B : ℝ))) *
            ((((M₀ * n).divisors.card : ℕ) : ℝ) * quadSublatWeight z (M₀ * n)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun n hn =>
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun z hz => hpt n hn z hz))
    _ = ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (L_sub B : ℝ))) *
          (∑ n ∈ Finset.Icc 1 N_max,
            (((M₀ * n).divisors.card : ℕ) : ℝ) *
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (((Real.log B) ^ 80) / 2))) *
          ((10 : ℝ) ^ 18 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 42)) := by
        refine mul_le_mul
          (div_le_div_of_nonneg_left (by positivity)
            (mul_pos (sq_pos_of_pos hZ_pos) (div_pos (pow_pos hL_pos 80) zero_lt_two))
            (mul_le_mul_of_nonneg_left hLs_lo (sq_nonneg _)))
          hmom
          (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ => quadSublatListWeight_nonneg _))
          (div_nonneg (by positivity)
            (mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hL_pos.le 80) zero_le_two)))
    _ = ((4096 : ℝ) * (10 : ℝ) ^ 18 * divisorsPow16Const * B) / ((Real.log B) ^ 37) := by
        have h80 : (Real.log B) ^ 80 = ((Real.log B) ^ 37) * ((Real.log B) ^ 43) :=
          (pow_add_eq_r2 (a := Real.log B) (m := 37) (n := 43) (k := 80) (by omega)).symm
        have h43 : ((Real.log B) ^ 42) * Real.log B = (Real.log B) ^ 43 :=
          (pow_succ (Real.log B) 42).symm
        have h37_ne : (Real.log B) ^ 37 ≠ 0 := pow_ne_zero 37 hL_pos.ne'
        have h43_ne : (Real.log B) ^ 43 ≠ 0 := pow_ne_zero 43 hL_pos.ne'
        rw [h80]
        let c18 : ℝ := (10 : ℝ) ^ 18
        change ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * ((((Real.log B) ^ 37) * ((Real.log B) ^ 43)) / 2))) *
            (c18 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 42)) =
          ((4096 : ℝ) * c18 * divisorsPow16Const * B) / ((Real.log B) ^ 37)
        have halg :
            ((2048 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * ((((Real.log B) ^ 37) * ((Real.log B) ^ 43)) / 2))) *
              (c18 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 42)) =
            (((4096 * c18 * divisorsPow16Const * B) * (((Real.log B) ^ 42) * Real.log B)) /
              (((Real.log B) ^ 37) * ((Real.log B) ^ 43))) := by
          generalize (Real.log B) ^ 42 = l42
          generalize (Real.log B) ^ 37 = l37 at h37_ne ⊢
          generalize (Real.log B) ^ 43 = l43 at h43_ne ⊢
          field_simp [hZ_pos.ne', h37_ne, h43_ne]; ring
        rw [halg, h43, mul_div_mul_right _ _ h43_ne]
    _ ≤ ((10 : ℝ) ^ 23 * divisorsPow16Const * B) / ((Real.log B) ^ 6) :=
        div_le_div₀
          (mul_nonneg (mul_nonneg (h10_nn 23) hC16_nn) hB_pos.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc23 hC16_nn) hB_pos.le)
          (pow_pos hL_pos 6)
          (pow_le_pow_right₀ (by linarith only [hL]) (by omega))

def r2GaussBasis (v : ℤ × ℤ) (d' : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if h : Int.gcd v.1 v.2 = 1 ∧ 1 ≤ d' then
    let hex := exists_gaussReducedBasis h.1 h.2
    (hex.choose, hex.choose_spec.choose)
  else ((1, 0), (0, 1))

private lemma r2GaussBasis_spec (v : ℤ × ℤ) (hv : Int.gcd v.1 v.2 = 1)
    {d' : ℕ} (hd' : 1 ≤ d') :
    let uw := r2GaussBasis v d'
    IsSublatticeBasis v d' uw.1 uw.2 ∧
    F1Int uw.1 uw.2 = (d' : ℤ) ∧
    ((d' : ℤ) ∣ F1Int v uw.1) ∧
    1 ≤ MaxNorm2 uw.1 ∧
    (MaxNorm2 uw.1 : ℝ) ≤ Real.sqrt (2 * (d' : ℝ)) ∧
    (MaxNorm2 uw.1 : ℝ) ≤ 2 * (MaxNorm2 uw.2 : ℝ) ∧
    (1 / 2 : ℝ) * (MaxNorm2 uw.1 : ℝ) * (MaxNorm2 uw.2 : ℝ) ≤ (d' : ℝ) ∧
    (MaxNorm2 uw.1 : ℝ) * (MaxNorm2 uw.2 : ℝ) ≤ 2 * (d' : ℝ) ∧
    (∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 uw.1 : ℝ)) (|b| * (MaxNorm2 uw.2 : ℝ)) ≤
        realNorm2 (shearLin (uw.1.1 : ℝ) (uw.1.2 : ℝ) (uw.2.1 : ℝ) (uw.2.2 : ℝ) (a, b))) := by
  have hc : Int.gcd v.1 v.2 = 1 ∧ 1 ≤ d' := ⟨hv, hd'⟩
  dsimp only [r2GaussBasis]
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  exact (exists_gaussReducedBasis hc.1 hc.2).choose_spec.choose_spec

def isWellXBasis (B : ℝ) (X_lo ℓ_x : ℕ) (v : ℤ × ℤ) (d' : ℕ) : Prop :=
  let uw := r2GaussBasis v d'
  (1 / 2 : ℝ) * (ℓ_x : ℝ) * ((MaxNorm2 uw.1 : ℝ) + (MaxNorm2 uw.2 : ℝ)) ≤
    (X_lo : ℝ) / (512 * (Real.log B) ^ 11)

private lemma sum_dvd_div_sq_Icc_le {r L : ℕ} (hr : 1 ≤ r) :
    (∑ ℓ ∈ (Finset.Icc 1 L).filter (fun ℓ => r ∣ ℓ), (r : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
      2 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hbij :
      (∑ ℓ ∈ (Finset.Icc 1 L).filter (fun ℓ => r ∣ ℓ), (r : ℝ) / ((ℓ : ℝ) ^ 2)) =
        (1 / (r : ℝ)) * ∑ t ∈ Finset.Icc 1 (L / r), (1 : ℝ) / ((t : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun ℓ _ => ℓ / r) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      obtain ⟨h1, hdvd⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hℓ1, hℓL⟩ := Finset.mem_Icc.mp h1
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hℓ1 hdvd) hr, Nat.div_le_div_right hℓL⟩
    · intro ℓ₁ h₁ ℓ₂ h₂ heq
      have hd1 := (Finset.mem_filter.mp h₁).2
      have hd2 := (Finset.mem_filter.mp h₂).2
      calc ℓ₁ = r * (ℓ₁ / r) := (Nat.mul_div_cancel' hd1).symm
        _ = r * (ℓ₂ / r) := by rw [heq]
        _ = ℓ₂ := Nat.mul_div_cancel' hd2
    · intro t ht
      obtain ⟨ht1, ht_hi⟩ := Finset.mem_Icc.mp ht
      refine ⟨r * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hr ht1, ?_⟩, dvd_mul_right r t⟩, Nat.mul_div_right t hr⟩
      calc r * t ≤ r * (L / r) := Nat.mul_le_mul_left r ht_hi
        _ ≤ L := Nat.mul_div_le L r
    · intro ℓ hℓ
      have hd := (Finset.mem_filter.mp hℓ).2
      have hℓ_eq : (ℓ : ℝ) = (r : ℝ) * ((ℓ / r : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      rw [hℓ_eq]
      field_simp [hr_pos.ne']
  rw [hbij]
  calc (1 / (r : ℝ)) * ∑ t ∈ Finset.Icc 1 (L / r), (1 : ℝ) / ((t : ℝ) ^ 2)
      ≤ (1 / (r : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two (L / r)) (by positivity)
    _ = 2 / (r : ℝ) := by ring

private lemma sum_gcd_div_sq_Icc_le_two_one_add_log {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (L : ℕ) :
    (∑ r ∈ Finset.Icc 1 L, (Nat.gcd M₀ r : ℝ) / ((r : ℝ) ^ 2)) ≤
      2 * (1 + Real.log (M₀ : ℝ)) := by
  have hpt : ∀ r ∈ Finset.Icc 1 L,
      (Nat.gcd M₀ r : ℝ) / ((r : ℝ) ^ 2) ≤
        ∑ g ∈ M₀.divisors, if g ∣ r then (g : ℝ) / ((r : ℝ) ^ 2) else 0 := by
    intro r _
    set g₀ := Nat.gcd M₀ r
    have hg_mem : g₀ ∈ M₀.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left M₀ r, by omega⟩
    have hg_dvd : g₀ ∣ r := Nat.gcd_dvd_right M₀ r
    calc (g₀ : ℝ) / ((r : ℝ) ^ 2)
        = (if g₀ ∣ r then (g₀ : ℝ) / ((r : ℝ) ^ 2) else 0) := by simp [hg_dvd]
      _ ≤ ∑ g ∈ M₀.divisors, if g ∣ r then (g : ℝ) / ((r : ℝ) ^ 2) else 0 :=
          Finset.single_le_sum (f := fun g => if g ∣ r then (g : ℝ) / ((r : ℝ) ^ 2) else 0)
            (fun _ _ => by split_ifs <;> positivity) hg_mem
  have hdiv_sub : M₀.divisors ⊆ Finset.Icc 1 M₀ := fun g hg =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg,
      Nat.le_of_dvd hM₀ (Nat.dvd_of_mem_divisors hg)⟩
  calc (∑ r ∈ Finset.Icc 1 L, (Nat.gcd M₀ r : ℝ) / ((r : ℝ) ^ 2))
      ≤ ∑ r ∈ Finset.Icc 1 L,
          ∑ g ∈ M₀.divisors, if g ∣ r then (g : ℝ) / ((r : ℝ) ^ 2) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ g ∈ M₀.divisors,
          ∑ r ∈ (Finset.Icc 1 L).filter (fun r => g ∣ r), (g : ℝ) / ((r : ℝ) ^ 2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ g ∈ M₀.divisors, 2 / (g : ℝ) :=
        Finset.sum_le_sum fun g hg => sum_dvd_div_sq_Icc_le (Nat.pos_of_mem_divisors hg)
    _ ≤ ∑ g ∈ Finset.Icc 1 M₀, 2 / (g : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub (fun _ _ _ => by positivity)
    _ = 2 * ∑ g ∈ Finset.Icc 1 M₀, (1 : ℝ) / (g : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
    _ ≤ 2 * (1 + Real.log (M₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hM₀) zero_le_two

private lemma hypNMax_div_le {X_hi Z_hi M₀ N_max q : ℕ}
    (_hM₀ : 1 ≤ M₀) (hq : 1 ≤ q) (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀) :
    N_max / q ≤ hypNMax X_hi Z_hi (M₀ * q) := by
  set t := N_max / q
  unfold hypNMax at hN_max ⊢
  have htq : t * q ≤ Nat.sqrt ((2 * X_hi ^ 2 * Z_hi) / M₀) :=
    (Nat.div_mul_le_self N_max q).trans hN_max
  have hsq : (t * q) * (t * q) ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ := Nat.le_sqrt.mp htq
  have ht2q : (t * t) * q ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ := by
    refine le_trans ?_ hsq
    calc (t * t) * q = (t * t) * (q * 1) := by ring
      _ ≤ (t * t) * (q * q) := Nat.mul_le_mul_left (t * t) (Nat.mul_le_mul_left q hq)
      _ = (t * q) * (t * q) := by ring
  have hdiv : t * t ≤ (2 * X_hi ^ 2 * Z_hi) / (M₀ * q) := by
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr ht2q
  exact Nat.le_sqrt.mpr hdiv

/-- **Step R2-2a**: Total comparison error across all well-conditioned `x`-sublattices
(`isWellXBasis`), parameterized by the unweighted `quadSublatWeight` average hypothesis `hQuadAvg`. -/
private lemma abs_regime2_well_x_sublat_le {B C_avg : ℝ}
    (hB : Real.exp 32 ≤ B) (hC_avg : 0 ≤ C_avg)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n)
    (hQuadAvg : ∀ M₁ N₁ : ℕ, 1 ≤ M₁ → (M₁ : ℝ) ≤ (Real.log B) ^ 120 →
      N₁ ≤ hypNMax X_hi Z_hi M₁ →
      (∑ n ∈ Finset.Icc 1 N₁,
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n)) ≤
      (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₁ : ℝ) +
        (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
                (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
              (ArithmeticFunction.moebius ℓ_x : ℝ) *
                (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                    (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                  (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                    xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z))| ≤
      (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        (26000000 * C_avg * B) / ((Real.log B) ^ 5) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_le : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := hH_le.trans (by linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor
      (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  obtain ⟨hLs_pos, _, hLs_hi⟩ := L_sub_bounds hB
  let K_pref : ℝ := (160000 * B) / (((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))
  have hK_nn : 0 ≤ K_pref := by dsimp [K_pref]; positivity
  have hpt_nz : ∀ n ∈ Finset.Icc 1 N_max, ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
      |(∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
              (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z))| ≤
        K_pref *
          (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
          quadSublatWeight z (M₀ * n) := by
    intro n hn z hz
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ hn1
    obtain ⟨_, _, hz_cop, hz1, hz2, hz_lo, hz_hi, _⟩ :=
      canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz
    have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 (intCast2 z) := by
      rw [realNorm2_intCast2]; exact_mod_cast hz_lo.le
    have hζ_hi : realNorm2 (intCast2 z) ≤ (Z_hi : ℝ) := by
      rw [realNorm2_intCast2]; exact_mod_cast hz_hi
    have hpart := (quadSublats_spec hz_cop hz1 hz2 hm1).1
    have hqw := quadSublatWeight_eq_sum_toFinset hz_cop hz1 hz2 hm1
    rw [hqw, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun dv hdv => ?_)
    have hsub_dv := hpart.2.2.1 dv (List.mem_toFinset.mp hdv)
    have hd_pos : 1 ≤ dv.1 := hsub_dv.1
    have hpt_ℓ : ∀ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
        (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
        |(ArithmeticFunction.moebius ℓ_x : ℝ) *
            (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                (E₀ n) (c_inv n) (S_cut n) z dv.2 -
              (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)| ≤
          K_pref * ((Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) * ((1 : ℝ) / (dv.1 : ℝ)) := by
      intro ℓ_x hℓ_f
      obtain ⟨hℓ_icc, hwell⟩ := Finset.mem_filter.mp hℓ_f
      have hℓ1 : 1 ≤ ℓ_x := (Finset.mem_Icc.mp hℓ_icc).1
      set g_ℓ := Nat.gcd dv.1 ℓ_x
      set d' := dv.1 / g_ℓ
      have hg_pos : 1 ≤ g_ℓ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left dv.1 ℓ_x) hd_pos
      have hd'_pos : 1 ≤ d' :=
        Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left dv.1 ℓ_x)) hg_pos
      obtain ⟨hbas, hdet, _, hu_pos, _, hu_le_2w, _, _, hcoerc⟩ :=
        r2GaussBasis_spec dv.2 hsub_dv.2.2.2.1 hd'_pos
      have hsub_cmp := abs_xSublattice_sum_sub_integral_le hB hH_pos hH_hi
        hX_cut hX_le hX_hi hZ_cut hZ_hi
        (hE₀_nn n hn) (hc_nn n hn) (hS_nn n hn) (hE_ge1 n hn)
        hζ_lo hζ_hi hd'_pos hℓ1 hbas hdet hu_pos hu_le_2w hcoerc hwell
      have hd_eq : (dv.1 : ℝ) = (g_ℓ : ℝ) * (d' : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left dv.1 ℓ_x)).symm
      have hg_le : (g_ℓ : ℝ) ≤ (Nat.gcd (M₀ * n) ℓ_x : ℝ) := by
        have hdv_g : g_ℓ ∣ Nat.gcd (M₀ * n) ℓ_x :=
          Nat.dvd_gcd ((Nat.gcd_dvd_left dv.1 ℓ_x).trans hsub_dv.2.1)
            (Nat.gcd_dvd_right dv.1 ℓ_x)
        exact_mod_cast Nat.le_of_dvd
          (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left (M₀ * n) ℓ_x) hm1) hdv_g
      have hg_r_pos : (0 : ℝ) < (g_ℓ : ℝ) := by exact_mod_cast hg_pos
      have hd'_r_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
      have hℓ_r_pos : (0 : ℝ) < (ℓ_x : ℝ) := by exact_mod_cast hℓ1
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius ℓ_x : ℝ)| *
              |xSublatZSlice B X_lo X_hi d' ℓ_x (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z|
          ≤ 1 * ((160000 * (Nat.floor B : ℝ)) /
              ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (Real.log B) ^ 2)) :=
            mul_le_mul (abs_moebius_cast_le_one ℓ_x) hsub_cmp (abs_nonneg _) zero_le_one
        _ ≤ (160000 * B) /
              ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (Real.log B) ^ 2) := by
            rw [one_mul]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hH_le (by norm_num)) (by positivity)
        _ = K_pref * ((g_ℓ : ℝ) / ((ℓ_x : ℝ) ^ 2)) * ((1 : ℝ) / (dv.1 : ℝ)) := by
            dsimp only [K_pref]; rw [hd_eq]
            field_simp [hg_r_pos.ne', hd'_r_pos.ne', hℓ_r_pos.ne', hZ_pos.ne', hL_pos.ne']
        _ ≤ K_pref * ((Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) * ((1 : ℝ) / (dv.1 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hg_le (sq_nonneg _)) hK_nn)
              (by positivity)
    calc |(∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter _, _)|
        ≤ ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
            (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
            K_pref * ((Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) * ((1 : ℝ) / (dv.1 : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_ℓ)
      _ ≤ ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            K_pref * ((Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) * ((1 : ℝ) / (dv.1 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = K_pref *
            (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
            ((1 : ℝ) / (dv.1 : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hgcd_swap :
      (∑ n ∈ Finset.Icc 1 N_max,
        (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
          (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n))) ≤
      ∑ r ∈ Finset.Icc 1 (L_sub B),
        (2 / (r : ℝ)) *
          ((320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (((M₀ * (r / Nat.gcd M₀ r) : ℕ) : ℝ)) +
            (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N_max,
        (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) ≤
          ∑ r ∈ Finset.Icc 1 (L_sub B),
            if r ∣ M₀ * n then (2 / (r : ℝ)) else 0 := by
      intro n hn
      have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1
      have hℓ_pt : ∀ ℓ_x ∈ Finset.Icc 1 (L_sub B),
          (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2) ≤
            ∑ r ∈ Finset.Icc 1 (L_sub B),
              if (r ∣ M₀ * n ∧ r ∣ ℓ_x) then (r : ℝ) / ((ℓ_x : ℝ) ^ 2) else 0 := by
        intro ℓ_x hℓ
        obtain ⟨hℓ1, hℓ_hi⟩ := Finset.mem_Icc.mp hℓ
        set g := Nat.gcd (M₀ * n) ℓ_x
        have hg_mem : g ∈ Finset.Icc 1 (L_sub B) :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hℓ1,
            (Nat.le_of_dvd hℓ1 (Nat.gcd_dvd_right _ _)).trans hℓ_hi⟩
        have hgd : g ∣ M₀ * n ∧ g ∣ ℓ_x :=
          ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
        calc (g : ℝ) / ((ℓ_x : ℝ) ^ 2)
            = (if (g ∣ M₀ * n ∧ g ∣ ℓ_x) then (g : ℝ) / ((ℓ_x : ℝ) ^ 2) else 0) := by simp [hgd]
          _ ≤ ∑ r ∈ Finset.Icc 1 (L_sub B),
                if (r ∣ M₀ * n ∧ r ∣ ℓ_x) then (r : ℝ) / ((ℓ_x : ℝ) ^ 2) else 0 :=
              Finset.single_le_sum
                (f := fun r => if (r ∣ M₀ * n ∧ r ∣ ℓ_x) then (r : ℝ) / ((ℓ_x : ℝ) ^ 2) else 0)
                (fun _ _ => by split_ifs <;> positivity) hg_mem
      calc (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2))
          ≤ ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ∑ r ∈ Finset.Icc 1 (L_sub B),
                if (r ∣ M₀ * n ∧ r ∣ ℓ_x) then (r : ℝ) / ((ℓ_x : ℝ) ^ 2) else 0 :=
            Finset.sum_le_sum hℓ_pt
        _ = ∑ r ∈ Finset.Icc 1 (L_sub B),
              if r ∣ M₀ * n then
                (∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter (fun ℓ_x => r ∣ ℓ_x),
                  (r : ℝ) / ((ℓ_x : ℝ) ^ 2))
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr_m : r ∣ M₀ * n
            · simp only [hr_m, true_and, ↓reduceIte, Finset.sum_filter]
            · simp only [hr_m, false_and, ↓reduceIte, Finset.sum_const_zero]
        _ ≤ ∑ r ∈ Finset.Icc 1 (L_sub B), if r ∣ M₀ * n then (2 / (r : ℝ)) else 0 := by
            refine Finset.sum_le_sum fun r hr => ?_
            split_ifs with hr_m
            · exact sum_dvd_div_sq_Icc_le (Finset.mem_Icc.mp hr).1
            · exact le_rfl
    have h2 : ∀ r ∈ Finset.Icc 1 (L_sub B),
        (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => r ∣ M₀ * n),
          ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)) ≤
        (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (((M₀ * (r / Nat.gcd M₀ r) : ℕ) : ℝ)) +
          (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4) := by
      intro r hr
      obtain ⟨hr1, hr_hi⟩ := Finset.mem_Icc.mp hr
      set g₀ := Nat.gcd M₀ r
      have hg₀_pos : 1 ≤ g₀ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₀ r) hM₀
      set q_r := r / g₀
      have hqr_pos : 1 ≤ q_r :=
        Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_right M₀ r)) hg₀_pos
      have hdvd_iff : ∀ n : ℕ, r ∣ M₀ * n ↔ q_r ∣ n := by
        intro n
        have hr_eq : r = g₀ * q_r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right M₀ r)).symm
        have hM_eq : M₀ = g₀ * (M₀ / g₀) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left M₀ r)).symm
        have hcop : Nat.Coprime (M₀ / g₀) q_r := Nat.coprime_div_gcd_div_gcd hg₀_pos
        constructor
        · intro h
          rw [hr_eq, hM_eq, mul_assoc] at h
          exact hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg₀_pos).mp h)
        · rintro ⟨k, rfl⟩
          refine ⟨(M₀ / g₀) * k, ?_⟩
          calc M₀ * (q_r * k) = (g₀ * (M₀ / g₀)) * (q_r * k) := by rw [← hM_eq]
            _ = (g₀ * q_r) * ((M₀ / g₀) * k) := by ring
            _ = r * ((M₀ / g₀) * k) := by rw [← hr_eq]
      have hbij_n :
          (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => r ∣ M₀ * n),
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)) =
          ∑ n' ∈ Finset.Icc 1 (N_max / q_r),
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z ((M₀ * q_r) * n') := by
        refine Finset.sum_bij (fun n _ => n / q_r) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hn_icc, hr_dvd⟩ := Finset.mem_filter.mp hn
          obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
          have hqn := (hdvd_iff n).mp hr_dvd
          exact Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd hn1 hqn) hqr_pos, Nat.div_le_div_right hn_hi⟩
        · intro n₁ h₁ n₂ h₂ heq
          have hq1 := (hdvd_iff n₁).mp (Finset.mem_filter.mp h₁).2
          have hq2 := (hdvd_iff n₂).mp (Finset.mem_filter.mp h₂).2
          calc n₁ = q_r * (n₁ / q_r) := (Nat.mul_div_cancel' hq1).symm
            _ = q_r * (n₂ / q_r) := by rw [heq]
            _ = n₂ := Nat.mul_div_cancel' hq2
        · intro n' hn'
          obtain ⟨hn'1, hn'_hi⟩ := Finset.mem_Icc.mp hn'
          refine ⟨q_r * n', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hqr_pos hn'1, ?_⟩, (hdvd_iff _).mpr (dvd_mul_right q_r n')⟩,
            Nat.mul_div_right n' hqr_pos⟩
          calc q_r * n' ≤ q_r * (N_max / q_r) := Nat.mul_le_mul_left q_r hn'_hi
            _ ≤ N_max := Nat.mul_div_le N_max q_r
        · intro n hn
          have hqn := (hdvd_iff n).mp (Finset.mem_filter.mp hn).2
          have heq : M₀ * n = (M₀ * q_r) * (n / q_r) := by
            calc M₀ * n = M₀ * (q_r * (n / q_r)) := by rw [Nat.mul_div_cancel' hqn]
              _ = (M₀ * q_r) * (n / q_r) := (mul_assoc M₀ q_r _).symm
          rw [heq]
      rw [hbij_n]
      have hMr_pos : 1 ≤ M₀ * q_r := Nat.mul_pos hM₀ hqr_pos
      have hMr_hi : ((M₀ * q_r : ℕ) : ℝ) ≤ (Real.log B) ^ 120 := by
        have hq_le_L : (q_r : ℝ) ≤ (Real.log B) ^ 80 := by
          calc (q_r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.div_le_self r g₀
            _ ≤ (L_sub B : ℝ) := by exact_mod_cast hr_hi
            _ ≤ (Real.log B) ^ 80 := hLs_hi
        calc ((M₀ * q_r : ℕ) : ℝ) = (M₀ : ℝ) * (q_r : ℝ) := Nat.cast_mul M₀ q_r
          _ ≤ ((Real.log B) ^ 40) * ((Real.log B) ^ 80) :=
              mul_le_mul hM₀_hi hq_le_L (Nat.cast_nonneg _) (pow_nonneg hL_pos.le 40)
          _ = (Real.log B) ^ 120 := pow_add_eq_r2 (by omega)
      exact hQuadAvg (M₀ * q_r) (N_max / q_r) hMr_pos hMr_hi (hypNMax_div_le hM₀ hqr_pos hN_max)
    calc (∑ n ∈ Finset.Icc 1 N_max,
            (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)))
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            (∑ r ∈ Finset.Icc 1 (L_sub B), if r ∣ M₀ * n then (2 / (r : ℝ)) else 0) *
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)) :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_right (h1 n hn)
              (Finset.sum_nonneg fun _ _ => quadSublatListWeight_nonneg _)
      _ = ∑ r ∈ Finset.Icc 1 (L_sub B),
            (2 / (r : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => r ∣ M₀ * n),
                ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hr_m : r ∣ M₀ * n <;> simp [hr_m]
      _ ≤ ∑ r ∈ Finset.Icc 1 (L_sub B),
            (2 / (r : ℝ)) *
              ((320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (((M₀ * (r / Nat.gcd M₀ r) : ℕ) : ℝ)) +
                (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) :=
          Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (h2 r hr) (by positivity)
  have hlogLs : 1 + Real.log (L_sub B : ℝ) ≤ 81 * Real.log B := by
    have hLs_pos_r : (0 : ℝ) < (L_sub B : ℝ) := by exact_mod_cast hLs_pos
    have hll : Real.log (Real.log B) ≤ Real.log B := by
      have := Real.add_one_le_exp (Real.log (Real.log B))
      rw [Real.exp_log hL_pos] at this
      linarith
    have hl : Real.log (L_sub B : ℝ) ≤ 80 * Real.log B := by
      calc Real.log (L_sub B : ℝ) ≤ Real.log ((Real.log B) ^ 80) :=
            Real.log_le_log hLs_pos_r hLs_hi
        _ = 80 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
        _ ≤ 80 * Real.log B := mul_le_mul_of_nonneg_left hll (by norm_num)
    linarith only [hL, hl]
  have hr_sum_le :
      (∑ r ∈ Finset.Icc 1 (L_sub B),
        (2 / (r : ℝ)) *
          ((320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (((M₀ * (r / Nat.gcd M₀ r) : ℕ) : ℝ)) +
            (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4))) ≤
      (1280 * ((Z_lo : ℝ) ^ 2) * Real.log B * (1 + Real.log (M₀ : ℝ))) / (M₀ : ℝ) +
        (162 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 3) := by
    have hsplit :
        (∑ r ∈ Finset.Icc 1 (L_sub B),
          (2 / (r : ℝ)) *
            ((320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (((M₀ * (r / Nat.gcd M₀ r) : ℕ) : ℝ)) +
              (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4))) =
        ((640 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₀ : ℝ)) *
          (∑ r ∈ Finset.Icc 1 (L_sub B), (Nat.gcd M₀ r : ℝ) / ((r : ℝ) ^ 2)) +
        ((2 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) *
          (∑ r ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / (r : ℝ)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hq_pos : 1 ≤ r / Nat.gcd M₀ r :=
          Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_right M₀ r))
            (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₀ r) hM₀)
        have hqr_r_pos : (0 : ℝ) < ((r / Nat.gcd M₀ r : ℕ) : ℝ) := by exact_mod_cast hq_pos
        have hmul_r : ((Nat.gcd M₀ r : ℝ) * ((r / Nat.gcd M₀ r : ℕ) : ℝ)) = (r : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right M₀ r)
        push_cast
        field_simp [hr_pos.ne', hM₀_pos.ne', hqr_r_pos.ne']
        rw [← hmul_r]; ring
      · exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    have ht1 :
        ((640 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₀ : ℝ)) *
          (∑ r ∈ Finset.Icc 1 (L_sub B), (Nat.gcd M₀ r : ℝ) / ((r : ℝ) ^ 2)) ≤
        (1280 * ((Z_lo : ℝ) ^ 2) * Real.log B * (1 + Real.log (M₀ : ℝ))) / (M₀ : ℝ) := by
      calc ((640 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₀ : ℝ)) *
              (∑ r ∈ Finset.Icc 1 (L_sub B), (Nat.gcd M₀ r : ℝ) / ((r : ℝ) ^ 2))
          ≤ ((640 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₀ : ℝ)) *
              (2 * (1 + Real.log (M₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (sum_gcd_div_sq_Icc_le_two_one_add_log hM₀ (L_sub B)) (by positivity)
        _ = (1280 * ((Z_lo : ℝ) ^ 2) * Real.log B * (1 + Real.log (M₀ : ℝ))) / (M₀ : ℝ) := by
            ring
    have ht2 :
        ((2 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) *
          (∑ r ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / (r : ℝ)) ≤
        (162 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 3) := by
      have hharm : (∑ r ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / (r : ℝ)) ≤ 81 * Real.log B :=
        (sum_inv_Icc_le_one_add_log hLs_pos).trans hlogLs
      calc ((2 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) *
              (∑ r ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / (r : ℝ))
          ≤ ((2 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) * (81 * Real.log B) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = (162 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 3) := by
            field_simp [hL_pos.ne']; ring
    exact add_le_add ht1 ht2
  calc |(∑ n ∈ Finset.Icc 1 N_max, ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, _)|
      ≤ ∑ n ∈ Finset.Icc 1 N_max, ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          K_pref *
            (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
            quadSublatWeight z (M₀ * n) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun n hn =>
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun z hz => hpt_nz n hn z hz))
    _ = K_pref *
          (∑ n ∈ Finset.Icc 1 N_max,
            (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ K_pref *
          ((1280 * ((Z_lo : ℝ) ^ 2) * Real.log B * (1 + Real.log (M₀ : ℝ))) / (M₀ : ℝ) +
            (162 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 3)) :=
        mul_le_mul_of_nonneg_left (hgcd_swap.trans hr_sum_le) hK_nn
    _ ≤ (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          (26000000 * C_avg * B) / ((Real.log B) ^ 5) := by
        dsimp only [K_pref]
        have h1 :
            ((160000 * B) / (((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
              ((1280 * ((Z_lo : ℝ) ^ 2) * Real.log B * (1 + Real.log (M₀ : ℝ))) / (M₀ : ℝ)) =
            (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) := by
          field_simp [hZ_pos.ne', hL_pos.ne', hM₀_pos.ne']; ring
        have h2 :
            ((160000 * B) / (((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
              ((162 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 3)) ≤
            (26000000 * C_avg * B) / ((Real.log B) ^ 5) := by
          have heq :
              ((160000 * B) / (((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
                ((162 * C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 3)) =
              (25920000 * C_avg * B) / ((Real.log B) ^ 5) := by
            field_simp [hZ_pos.ne', hL_pos.ne']; ring
          rw [heq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (25920000 : ℝ) ≤ 26000000) hC_avg)
              hB_pos.le)
            (pow_nonneg hL_pos.le 5)
        rw [mul_add, h1]
        exact add_le_add le_rfl h2


private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ s.biUnion f, g b) ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert has]
    have hu : f a ∪ s.biUnion f = f a ∪ (s.biUnion f \ f a) :=
      (Finset.union_sdiff_self_eq_union).symm
    rw [hu, Finset.sum_union Finset.disjoint_sdiff]
    exact add_le_add le_rfl
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun b _ _ => hg b)).trans ih)

private lemma abs_skewed_xSublat_term_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo d' ℓ_x : ℕ}
    (hX_ge1 : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hZ_ge2 : 2 ≤ Z_lo)
    {z v : ℤ × ℤ} (hv_cop : Int.gcd v.1 v.2 = 1) (hz_lo : Z_lo ≤ MaxNorm2 z)
    (hd'_pos : 1 ≤ d') (hℓ1 : 1 ≤ ℓ_x)
    (hnot_well : ¬ isWellXBasis B X_lo ℓ_x v d')
    (E₀ c_inv S_cut : ℝ) :
    |(ArithmeticFunction.moebius ℓ_x : ℝ) *
        (xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v -
          (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
            xContZSlice B X_lo X_hi E₀ c_inv S_cut z)| ≤
      (40000000 * B * ((Real.log B) ^ 12)) /
        (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) *
          (MaxNorm2 (r2GaussBasis v d').1 : ℝ)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_le : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := hH_le.trans (by linarith)
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  obtain ⟨hbas, _, _, hu_pos, _, hu_le_2w, hprod_ge, _, hcoerc⟩ :=
    r2GaussBasis_spec v hv_cop hd'_pos
  set u := (r2GaussBasis v d').1
  set w := (r2GaussBasis v d').2
  obtain ⟨hx_cont_nn, hx_cont_hi⟩ :=
    xContZSlice_bounds hB hX_ge1 hX_hi hZ_ge2 E₀ c_inv S_cut hz_lo
  have hsub_nn : 0 ≤ xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v := by
    unfold xSublatZSlice
    refine Finset.sum_nonneg fun x' _ => ?_
    unfold normShavedYArea; split_ifs with hE
    · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
    · exact le_rfl
  have hℓ_r_pos : (0 : ℝ) < (ℓ_x : ℝ) := by exact_mod_cast hℓ1
  have hd'_r_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
  have hu_r_pos : (0 : ℝ) < (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
  have hskew_inv :
      1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2)) ≤
        (1536 * ((Real.log B) ^ 11)) /
          ((X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) := by
    unfold isWellXBasis at hnot_well
    have hgt : (X_lo : ℝ) / (512 * (Real.log B) ^ 11) <
        (1 / 2 : ℝ) * (ℓ_x : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) :=
      lt_of_not_ge hnot_well
    have hlw : (X_lo : ℝ) / (512 * (Real.log B) ^ 11) ≤
        (3 / 2 : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 w : ℝ) := by
      have : (1 / 2 : ℝ) * (ℓ_x : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) ≤
          (3 / 2 : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 w : ℝ) := by
        nlinarith only [hu_le_2w, hℓ_r_pos]
      exact hgt.le.trans this
    have hd_low :
        ((X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) / (1536 * ((Real.log B) ^ 11)) ≤
          (d' : ℝ) * ((ℓ_x : ℝ) ^ 2) := by
      have h1 : ((X_lo : ℝ) / (512 * (Real.log B) ^ 11)) * ((ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) ≤
          ((3 / 2 : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 w : ℝ)) * ((ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) :=
        mul_le_mul_of_nonneg_right hlw (by positivity)
      have h2 : ((3 / 2 : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 w : ℝ)) * ((ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) ≤
          3 * ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2)) := by
        have hll_nn : 0 ≤ (ℓ_x : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hprod_ge, hll_nn]
      have h3 := h1.trans h2
      rw [div_le_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
      linarith only [h3]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp hd_low
    linarith only [this]
  have hsub_le :
      xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v ≤
        ((24576 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) +
          ((2560 * B * Real.log B) /
            (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) := by
    by_cases hℓ_X : ℓ_x ≤ X_hi
    · set R_x := X_hi / ℓ_x
      have hRx_pos : 1 ≤ R_x := Nat.div_pos hℓ_X hℓ1
      have hRx_le : (R_x : ℝ) ≤ (2 * (X_lo : ℝ)) / (ℓ_x : ℝ) := by
        rw [le_div_iff₀ hℓ_r_pos]
        have h1 : R_x * ℓ_x ≤ 2 * X_lo := (Nat.div_mul_le_self X_hi ℓ_x).trans hX_hi
        exact_mod_cast h1
      have hfilt_sub :
          (intBox2 X_hi).filter (fun x' =>
            ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut (intCast2 z) ∧
              (d' : ℤ) ∣ F1Int v x') ⊆
          (intBox2 R_x).filter (fun x' => 1 ≤ MaxNorm2 x' ∧ (d' : ℤ) ∣ F1Int v x') := by
        intro x' hx'
        obtain ⟨_, ⟨hx'2_r, _, hx'_hi, _⟩, hd'_f1⟩ := Finset.mem_filter.mp hx'
        have hx'2_pos : 0 < x'.2 := by
          have : (0 : ℝ) < (ℓ_x : ℝ) * (x'.2 : ℝ) := by simpa [intCast2] using hx'2_r
          exact_mod_cast (pos_of_mul_pos_right this hℓ_r_pos.le)
        have hx'_ge1 : 1 ≤ MaxNorm2 x' :=
          le_trans (Int.natAbs_pos.mpr hx'2_pos.ne') (le_max_right _ _)
        have hcast_lx : (ℓ_x : ℝ) • intCast2 x' =
            intCast2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) := by
          unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
        have hnorm_lx : MaxNorm2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) = ℓ_x * MaxNorm2 x' := by
          unfold MaxNorm2; dsimp
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        have hlx_hi : MaxNorm2 x' * ℓ_x ≤ X_hi := by
          rw [mul_comm]
          rw [hcast_lx, realNorm2_intCast2, hnorm_lx] at hx'_hi
          exact_mod_cast hx'_hi
        have hx'_Rx : MaxNorm2 x' ≤ R_x := (Nat.le_div_iff_mul_le hℓ1).mpr hlx_hi
        exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hx'_Rx, hx'_ge1, hd'_f1⟩
      have hζ2 : 2 ≤ realNorm2 (intCast2 z) := by
        rw [realNorm2_intCast2]; exact_mod_cast (le_trans hZ_ge2 hz_lo)
      have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 (intCast2 z) := by
        rw [realNorm2_intCast2]; exact_mod_cast hz_lo
      have hcard_Rx := card_sublattice_intBox2_le hd'_pos hRx_pos hbas hu_pos hu_le_2w hprod_ge hcoerc
      unfold xSublatZSlice
      calc (∑ x' ∈ (intBox2 X_hi).filter _, normShavedYArea B (Nat.floor B : ℝ) _ _ _)
          ≤ ∑ _x' ∈ (intBox2 X_hi).filter (fun x' =>
              ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut (intCast2 z) ∧
                (d' : ℤ) ∣ F1Int v x'), M_sup := by
            refine Finset.sum_le_sum fun x' hx' => ?_
            obtain ⟨_, ⟨_, hξ_lo, _, _⟩, _⟩ := Finset.mem_filter.mp hx'
            have hξ1 : 1 ≤ realNorm2 ((ℓ_x : ℝ) • intCast2 x') :=
              (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
            calc normShavedYArea B (Nat.floor B : ℝ) _ _ _
                ≤ (64 * (Nat.floor B : ℝ) * Real.log B) /
                    ((realNorm2 ((ℓ_x : ℝ) • intCast2 x')) ^ 2 *
                      (realNorm2 (intCast2 z)) ^ 2) :=
                  normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
              _ ≤ M_sup :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hH_le (by norm_num)) hL_pos.le)
                    (by positivity)
                    (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_lo.le 2)
                      (pow_le_pow_left₀ (by positivity) hζ_lo 2)
                      (by positivity) (by positivity))
        _ ≤ (((intBox2 R_x).filter (fun x' => 1 ≤ MaxNorm2 x' ∧ (d' : ℤ) ∣ F1Int v x')).card : ℝ) *
              M_sup := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card hfilt_sub) (by dsimp [M_sup]; positivity)
        _ ≤ ((96 * ((R_x : ℝ) ^ 2)) / (d' : ℝ) + (20 * (R_x : ℝ)) / (MaxNorm2 u : ℝ)) * M_sup :=
            mul_le_mul_of_nonneg_right hcard_Rx (by dsimp [M_sup]; positivity)
        _ ≤ ((96 * (((2 * (X_lo : ℝ)) / (ℓ_x : ℝ)) ^ 2)) / (d' : ℝ) +
              (20 * ((2 * (X_lo : ℝ)) / (ℓ_x : ℝ))) / (MaxNorm2 u : ℝ)) * M_sup := by
            refine mul_le_mul_of_nonneg_right
              (add_le_add
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) hRx_le 2) (by norm_num))
                  hd'_r_pos.le)
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hRx_le (by norm_num)) hu_r_pos.le))
              (by dsimp [M_sup]; positivity)
        _ = ((24576 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) +
              ((2560 * B * Real.log B) /
                (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) := by
            dsimp only [M_sup]
            field_simp [hX_pos.ne', hZ_pos.ne', hd'_r_pos.ne', hℓ_r_pos.ne', hu_r_pos.ne']
            ring
    · have hzero : xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v = 0 := by
        unfold xSublatZSlice
        refine Finset.sum_eq_zero fun x' hx' => ?_
        obtain ⟨_, ⟨hx'2_r, _, hx'_hi, _⟩, _⟩ := Finset.mem_filter.mp hx'
        exfalso
        have hx'2_pos : 0 < x'.2 := by
          have : (0 : ℝ) < (ℓ_x : ℝ) * (x'.2 : ℝ) := by simpa [intCast2] using hx'2_r
          exact_mod_cast (pos_of_mul_pos_right this hℓ_r_pos.le)
        have hx'_ge1 : 1 ≤ MaxNorm2 x' :=
          le_trans (Int.natAbs_pos.mpr hx'2_pos.ne') (le_max_right _ _)
        have hcast_lx : (ℓ_x : ℝ) • intCast2 x' =
            intCast2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) := by
          unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
        have hnorm_lx : MaxNorm2 (((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)) = ℓ_x * MaxNorm2 x' := by
          unfold MaxNorm2; dsimp
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        have hlx_hi : ℓ_x * MaxNorm2 x' ≤ X_hi := by
          rw [hcast_lx, realNorm2_intCast2, hnorm_lx] at hx'_hi
          exact_mod_cast hx'_hi
        exact hℓ_X ((Nat.le_mul_of_pos_right ℓ_x hx'_ge1).trans hlx_hi)
      rw [hzero]; positivity
  have hcont_term_le :
      (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
        xContZSlice B X_lo X_hi E₀ c_inv S_cut z ≤
      (1024 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2)) := by
    calc (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
            xContZSlice B X_lo X_hi E₀ c_inv S_cut z
        ≤ (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
            ((1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hx_cont_hi (by positivity)
      _ = (1024 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2)) := by
          field_simp [hZ_pos.ne', hd'_r_pos.ne', hℓ_r_pos.ne']
  have habs_diff :
      |xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v -
          (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
            xContZSlice B X_lo X_hi E₀ c_inv S_cut z| ≤
        (40000000 * B * ((Real.log B) ^ 12)) /
          (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) := by
    have hcont_nn : 0 ≤ (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
        xContZSlice B X_lo X_hi E₀ c_inv S_cut z :=
      mul_nonneg (by positivity) hx_cont_nn
    have hsum_ac :
        |xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v -
            (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
              xContZSlice B X_lo X_hi E₀ c_inv S_cut z| ≤
          xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v +
            (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
              xContZSlice B X_lo X_hi E₀ c_inv S_cut z :=
      abs_le.mpr ⟨by linarith only [hsub_nn, hcont_nn], by linarith only [hsub_nn, hcont_nn]⟩
    have hcomb1 :
        ((24576 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) +
          ((1024 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) =
        ((25600 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) *
          (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) := by
      field_simp [hZ_pos.ne', hd'_r_pos.ne', hℓ_r_pos.ne']; ring
    have hcomb2 :
        ((25600 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) *
          ((1536 * ((Real.log B) ^ 11)) / ((X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) +
          ((2560 * B * Real.log B) /
            (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) ≤
        (40000000 * B * ((Real.log B) ^ 12)) /
          (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) := by
      have hl11 : (1 : ℝ) ≤ (Real.log B) ^ 11 := one_le_pow₀ (by linarith only [hL])
      have h2560 :
          (2560 * B * Real.log B) /
            (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) ≤
          (2560 * B * Real.log B * ((Real.log B) ^ 11)) /
            (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) :=
        div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hl11) (by positivity)
      have h12 : Real.log B * ((Real.log B) ^ 11) = (Real.log B) ^ 12 := by
        rw [mul_comm, ← pow_succ]
      have hsum_num :
          ((25600 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) *
            ((1536 * ((Real.log B) ^ 11)) / ((X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) +
            (2560 * B * Real.log B * ((Real.log B) ^ 11)) /
              (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) =
          (39324160 * B * ((Real.log B) ^ 12)) /
            (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) := by
        rw [← h12]
        field_simp [hZ_pos.ne', hX_pos.ne', hℓ_r_pos.ne', hu_r_pos.ne']; ring
      refine (add_le_add le_rfl h2560).trans (hsum_num.trans_le ?_)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (39324160 : ℝ) ≤ 40000000) hB_pos.le)
          (pow_nonneg hL_pos.le 12))
        (by positivity)
    calc |xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v -
            (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
              xContZSlice B X_lo X_hi E₀ c_inv S_cut z|
        ≤ (((24576 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) +
            ((2560 * B * Real.log B) /
              (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)))) +
            ((1024 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) :=
          hsum_ac.trans (add_le_add hsub_le hcont_term_le)
      _ = (((24576 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) +
            ((1024 * B * Real.log B) / (((Z_lo : ℝ) ^ 2) * (d' : ℝ) * ((ℓ_x : ℝ) ^ 2)))) +
            ((2560 * B * Real.log B) /
              (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) := by ring
      _ ≤ ((25600 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) *
            ((1536 * ((Real.log B) ^ 11)) / ((X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) +
            ((2560 * B * Real.log B) /
              (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) := by
          rw [hcomb1]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hskew_inv (by positivity)) le_rfl
      _ ≤ (40000000 * B * ((Real.log B) ^ 12)) /
            (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) := hcomb2
  rw [abs_mul]
  calc |(ArithmeticFunction.moebius ℓ_x : ℝ)| *
          |xSublatZSlice B X_lo X_hi d' ℓ_x E₀ c_inv S_cut z v -
            (1 / ((d' : ℝ) * ((ℓ_x : ℝ) ^ 2))) *
              xContZSlice B X_lo X_hi E₀ c_inv S_cut z|
      ≤ 1 * ((40000000 * B * ((Real.log B) ^ 12)) /
          (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ))) :=
        mul_le_mul (abs_moebius_cast_le_one ℓ_x) habs_diff (abs_nonneg _) zero_le_one
    _ = (40000000 * B * ((Real.log B) ^ 12)) /
          (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ) * (MaxNorm2 u : ℝ)) := one_mul _

/-- **Step R2-2c**: Total contribution of all skewed `x`-sublattices (`¬ isWellXBasis`)
across `1 ≤ n ≤ N_max`, `z ∈ canonNonSqZFinset Z_lo Z_hi`, `dv ∈ quadSublats z (M₀ * n)`,
and `1 ≤ ℓ_x ≤ L_sub B` in Regime 2 (`Z_lo < X_lo`) is
`O(divisorsPow16Const * B / (log B)⁵)`. -/
private lemma abs_regime2_skewed_x_sublat_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (_hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZX : Z_lo < X_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    (E₀ c_inv S_cut : ℕ → ℝ) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
          ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
                (fun ℓ_x => ¬ isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
              (ArithmeticFunction.moebius ℓ_x : ℝ) *
                (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                    (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                  (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                    xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z))| ≤
      ((10 : ℝ) ^ 146 * divisorsPow16Const * B) / ((Real.log B) ^ 5) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  by_cases hbox_ne : X_lo < X_hi ∧ Z_lo < Z_hi ∧ 1 ≤ N_max
  · obtain ⟨hX_lt, hZ_lt, hN1⟩ := hbox_ne
    have hZ_ge2 : 2 ≤ Z_lo := by
      refine le_trans ?_ hZ_cut; unfold Z_cut
      exact Nat.le_floor
        (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
    have hX_ge1 : 1 ≤ X_lo := by omega
    have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
    have hH_pos : 0 < (Nat.floor B : ℝ) := by
      have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      exact_mod_cast Nat.floor_pos.mpr this
    have hH_le : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
    have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := hH_le.trans (by linarith)
    obtain ⟨hLs_pos, _, hLs_hi⟩ := L_sub_bounds hB
    have hX_ge_L160 : (Real.log B) ^ 160 ≤ (X_lo : ℝ) := by
      have h1 : 32 * (Real.log B) ^ 160 < (Z_cut B : ℝ) + 1 := by
        unfold Z_cut; exact Nat.lt_floor_add_one _
      have h2 : (Z_cut B : ℝ) + 1 ≤ (X_lo : ℝ) := by
        have : Z_cut B + 1 ≤ X_lo := by omega
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ (Real.log B) ^ 160 := pow_nonneg hL_pos.le 160
      linarith only [h1, h2, h3]
    set qX4 : ℝ := Real.sqrt (Real.sqrt (X_lo : ℝ))
    have hqX4_pos : 0 < qX4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hX_pos)
    have hqX4_pow : qX4 ^ 4 = (X_lo : ℝ) := by
      have : qX4 ^ 4 = (qX4 ^ 2) ^ 2 := by ring
      dsimp [qX4]
      rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hX_pos.le]
    set qX64 : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt qX4)))
    have hqX64_pos : 0 < qX64 :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hqX4_pos)))
    have hqX64_pow16 : qX64 ^ 16 = qX4 := by
      have : qX64 ^ 16 = (((qX64 ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      dsimp [qX64]
      rw [this,
        Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hqX4_pos.le]
    have hL40_le_qX4 : (Real.log B) ^ 40 ≤ qX4 := by
      have h4 : ((Real.log B) ^ 40) ^ 4 ≤ qX4 ^ 4 := by
        rw [pow_mul_eq_r2 (m := 40) (n := 4) (k := 160) (by omega), hqX4_pow]
        exact hX_ge_L160
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
        (by omega : 4 ≠ 0)).not_ge h4
    have hL10_le_qX64_4 : (Real.log B) ^ 10 ≤ qX64 ^ 4 := by
      have h4 : ((Real.log B) ^ 10) ^ 4 ≤ (qX64 ^ 4) ^ 4 := by
        rw [pow_mul_eq_r2 (m := 10) (n := 4) (k := 40) (by omega),
            pow_mul_eq_r2 (m := 4) (n := 4) (k := 16) (by omega), hqX64_pow16]
        exact hL40_le_qX4
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
        (by omega : 4 ≠ 0)).not_ge h4
    have hL37_le_qX64_15 : (Real.log B) ^ 37 ≤ qX64 ^ 15 := by
      have h30 : (Real.log B) ^ 30 ≤ qX64 ^ 12 := by
        calc (Real.log B) ^ 30 = ((Real.log B) ^ 10) ^ 3 :=
              (pow_mul_eq_r2 (m := 10) (n := 3) (k := 30) (by omega)).symm
          _ ≤ (qX64 ^ 4) ^ 3 := pow_le_pow_left₀ (pow_nonneg hL_pos.le 10) hL10_le_qX64_4 3
          _ = qX64 ^ 12 := pow_mul_eq_r2 (m := 4) (n := 3) (k := 12) (by omega)
      have h7 : (Real.log B) ^ 7 ≤ qX64 ^ 3 := by
        have h28 : ((Real.log B) ^ 7) ^ 4 ≤ (qX64 ^ 3) ^ 4 := by
          rw [pow_mul_eq_r2 (m := 7) (n := 4) (k := 28) (by omega),
              pow_mul_eq_r2 (m := 3) (n := 4) (k := 12) (by omega)]
          exact (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 28 ≤ 30)).trans h30
        by_contra hgt
        exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
          (by omega : 4 ≠ 0)).not_ge h28
      calc (Real.log B) ^ 37 = ((Real.log B) ^ 30) * ((Real.log B) ^ 7) :=
            (pow_add_eq_r2 (m := 30) (n := 7) (k := 37) (by omega)).symm
        _ ≤ (qX64 ^ 12) * (qX64 ^ 3) :=
            mul_le_mul h30 h7 (pow_nonneg hL_pos.le 7) (pow_nonneg hqX64_pos.le 12)
        _ = qX64 ^ 15 := pow_add_eq_r2 (m := 12) (n := 3) (k := 15) (by omega)
    let SkewActive : Finset ((ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)))) :=
      (Finset.Icc 1 N_max).biUnion fun n =>
        (canonNonSqZFinset Z_lo Z_hi).biUnion fun z =>
          ((quadSublats z (M₀ * n)).toFinset).biUnion fun dv =>
            ((Finset.Icc 1 (L_sub B)).filter
              (fun ℓ_x => ¬ isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x))).image
              fun ℓ_x => ((n, ℓ_x), (z, dv))
    let termVal (p : (ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)))) : ℝ :=
      let n := p.1.1
      let ℓ_x := p.1.2
      let z := p.2.1
      let dv := p.2.2
      (ArithmeticFunction.moebius ℓ_x : ℝ) *
        (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
            (E₀ n) (c_inv n) (S_cut n) z dv.2 -
          (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
            xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)
    have hsum_active :
        (∑ n ∈ Finset.Icc 1 N_max,
          ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
            ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
              ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
                  (fun ℓ_x => ¬ isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
                (ArithmeticFunction.moebius ℓ_x : ℝ) *
                  (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                      (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                    (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                      xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)) =
        ∑ p ∈ SkewActive, termVal p := by
      dsimp only [SkewActive]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun dv _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2)]
          · intro dv₁ _ dv₂ _ hne
            unfold Function.onFun; rw [Finset.disjoint_left]
            intro q h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (congrArg (fun t => t.2.2) heq).symm
        · intro z₁ _ z₂ _ hne
          unfold Function.onFun; rw [Finset.disjoint_left]
          intro q h1 h2
          obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
          obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2'
          exact hne (congrArg (fun t => t.2.1) heq).symm
      · intro n₁ _ n₂ _ hne
        unfold Function.onFun; rw [Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨_, _, h1a⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, h1b⟩ := Finset.mem_biUnion.mp h1a
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1b
        obtain ⟨_, _, h2a⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, h2b⟩ := Finset.mem_biUnion.mp h2a
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2b
        exact hne (congrArg (fun t => t.1.1) heq).symm
    let Z₀ : ℕ := Z_lo + 1
    let Z_shell : Finset (ℤ × ℤ) :=
      (intBox2 (2 * Z₀)).filter fun z =>
        IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀
    have hZ_sub : canonNonSqZFinset Z_lo Z_hi ⊆ Z_shell := by
      intro z hz
      obtain ⟨_, hcan, _, _, _, hlo, hhi, hnsq⟩ := canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (by omega), hcan, hnsq, by omega, by omega⟩
    let J_max : ℕ := Nat.log 2 (3 * X_lo) + 1
    let J_valid : Finset ℕ :=
      (Finset.range J_max).filter fun j =>
        2 ^ j ≤ 3 * X_lo ∧ ((2 ^ j : ℕ) : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qX4 ^ 3)
    let U_shell (j : ℕ) : Finset (ℤ × ℤ) :=
      (intBox2 (2 * (2 ^ j))).filter fun u₀ =>
        IsCanon2 u₀ ∧ 2 ^ j ≤ MaxNorm2 u₀ ∧ MaxNorm2 u₀ < 2 * (2 ^ j)
    let LG_set : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 (L_sub B)).biUnion fun ℓ_x =>
        ℓ_x.divisors.image fun g_ℓ => (ℓ_x, g_ℓ)
    let DJ_set : Finset (ℕ × ℕ) := Finset.Icc 1 (3 * X_lo) ×ˢ J_valid
    let SkewTarget :
        Finset ((ℕ × ℕ) × (ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × (ℕ × (ℕ × (ℤ × ℤ))))) :=
      LG_set.biUnion fun lg =>
        DJ_set.biUnion fun dj =>
          (Z_shell ×ˢ U_shell dj.2).biUnion fun zu =>
            ((sQuad zu.1 zu.2).natAbs.divisors).biUnion fun q_d =>
              (quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image fun mdv =>
                (lg, dj, zu, (q_d, mdv))
    let wt (t : (ℕ × ℕ) × (ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × (ℕ × (ℕ × (ℤ × ℤ))))) : ℝ :=
      (40000000 * B * ((Real.log B) ^ 12)) /
        (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (t.1.1 : ℝ) * (t.2.1.1 : ℝ) * ((2 ^ t.2.1.2 : ℕ) : ℝ))
    let Ψ (p : (ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ)))) :
        (ℕ × ℕ) × (ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × (ℕ × (ℕ × (ℤ × ℤ)))) :=
      let n := p.1.1
      let ℓ_x := p.1.2
      let z := p.2.1
      let dv := p.2.2
      let g_ℓ := Nat.gcd dv.1 ℓ_x
      let d' := dv.1 / g_ℓ
      let u := (r2GaussBasis dv.2 d').1
      let d_u := Int.gcd u.1 u.2
      let u₀ := canonVec2 u
      let q_d := d' / d_u
      let j := Nat.log 2 (MaxNorm2 u₀)
      ((ℓ_x, g_ℓ), (d_u, j), (z, u₀), (q_d, (M₀ * n, dv)))
    have hwt_nn : ∀ t, 0 ≤ wt t := fun t => by dsimp only [wt]; positivity
    have hΨ_inj : Set.InjOn Ψ (SkewActive : Set ((ℕ × ℕ) × ((ℤ × ℤ) × (ℕ × (ℤ × ℤ))))) := by
      intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨⟨n₁, ℓ₁⟩, ⟨z₁, dv₁⟩⟩
      rcases p₂ with ⟨⟨n₂, ℓ₂⟩, ⟨z₂, dv₂⟩⟩
      have hℓ_eq : ℓ₁ = ℓ₂ := congrArg (fun t => t.1.1) heq
      have hz_eq : z₁ = z₂ := congrArg (fun t => t.2.2.1.1) heq
      have hm_eq : M₀ * n₁ = M₀ * n₂ := congrArg (fun t => t.2.2.2.2.1) heq
      have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hM₀ hm_eq
      have hdv_eq : dv₁ = dv₂ := congrArg (fun t => t.2.2.2.2.2) heq
      rw [hn_eq, hℓ_eq, hz_eq, hdv_eq]
    have hΨ_spec : ∀ p ∈ SkewActive, Ψ p ∈ SkewTarget ∧ |termVal p| ≤ wt (Ψ p) := by
      intro p hp
      rcases p with ⟨⟨n, ℓ_x⟩, ⟨z, dv⟩⟩
      obtain ⟨n₀, hn₀, hb1⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨z₀, hz₀, hb2⟩ := Finset.mem_biUnion.mp hb1
      obtain ⟨dv₀, hdv₀, hb3⟩ := Finset.mem_biUnion.mp hb2
      obtain ⟨ℓ₀, hℓ₀, heq⟩ := Finset.mem_image.mp hb3
      obtain ⟨hnℓ_eq, hzdv_eq⟩ := Prod.mk.inj heq
      rw [(Prod.mk.inj hnℓ_eq).1] at hn₀ hdv₀
      rw [(Prod.mk.inj hnℓ_eq).2] at hℓ₀
      rw [(Prod.mk.inj hzdv_eq).1] at hz₀ hdv₀
      rw [(Prod.mk.inj hzdv_eq).2] at hdv₀ hℓ₀
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn₀
      obtain ⟨hℓ_icc, hnot_well⟩ := Finset.mem_filter.mp hℓ₀
      obtain ⟨hℓ1, _⟩ := Finset.mem_Icc.mp hℓ_icc
      have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ hn1
      obtain ⟨_, _, hz_cop, hz1, hz2, hz_lo, _, hnsq⟩ :=
        canonNonSqZFinset_props (by omega : 1 ≤ Z_lo) hz₀
      have hpart := (quadSublats_spec hz_cop hz1 hz2 hm1).1
      have hsub_dv := hpart.2.2.1 dv (List.mem_toFinset.mp hdv₀)
      have hd_pos : 1 ≤ dv.1 := hsub_dv.1
      set g_ℓ := Nat.gcd dv.1 ℓ_x
      set d' := dv.1 / g_ℓ
      have hg_pos : 1 ≤ g_ℓ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left dv.1 ℓ_x) hd_pos
      have hd'_pos : 1 ≤ d' :=
        Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left dv.1 ℓ_x)) hg_pos
      obtain ⟨_, hdet, hdvd_u, hu_pos, hu_sqrt, _, _, _, _⟩ :=
        r2GaussBasis_spec dv.2 hsub_dv.2.2.2.1 hd'_pos
      set u := (r2GaussBasis dv.2 d').1
      obtain ⟨hdu_pos, hdu_dvd, hqd_pos, hu₀_can, hu_norm_eq, hdvd_u₀⟩ :=
        gaussBasis_canonVec_dvd hd'_pos hdet hdvd_u hu_pos
      set d_u := Int.gcd u.1 u.2
      set u₀ := canonVec2 u
      set q_d := d' / d_u
      have hu₀_pos : 1 ≤ MaxNorm2 u₀ := hu₀_can.maxNorm2_pos
      set j := Nat.log 2 (MaxNorm2 u₀)
      have h2j_le : 2 ^ j ≤ MaxNorm2 u₀ := Nat.pow_log_le_self 2 (by omega)
      have hu₀_lt_2j : MaxNorm2 u₀ < 2 * (2 ^ j) := by
        rw [mul_comm, ← Nat.pow_succ]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hu_bound : (MaxNorm2 u : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qX4 ^ 3) := by
        have hn_sq_M : (n * n) * M₀ ≤ 2 * X_hi ^ 2 * Z_hi :=
          (Nat.le_div_iff_mul_le hM₀).mp (Nat.le_sqrt.mp (hn_hi.trans hN_max))
        have hMn_sq : (((M₀ * n : ℕ) : ℝ) ^ 2) ≤ 16 * ((Real.log B) ^ 40) * ((X_lo : ℝ) ^ 3) := by
          have h1 : (((n * n) * M₀ : ℕ) : ℝ) ≤ 16 * ((X_lo : ℝ) ^ 3) := by
            have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
            have hZhi_r : (Z_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by
              have : Z_hi ≤ 2 * X_lo := by omega
              exact_mod_cast this
            calc (((n * n) * M₀ : ℕ) : ℝ) ≤ ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) := by
                  exact_mod_cast hn_sq_M
              _ = 2 * ((X_hi : ℝ) ^ 2) * (Z_hi : ℝ) := by push_cast; ring
              _ ≤ 2 * ((2 * (X_lo : ℝ)) ^ 2) * (2 * (X_lo : ℝ)) :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hXhi_r 2)
                      zero_le_two)
                    hZhi_r (Nat.cast_nonneg _) (by positivity)
              _ = 16 * ((X_lo : ℝ) ^ 3) := by ring
          calc (((M₀ * n : ℕ) : ℝ) ^ 2) = (M₀ : ℝ) * (((n * n) * M₀ : ℕ) : ℝ) := by
                push_cast; ring
            _ ≤ ((Real.log B) ^ 40) * (16 * ((X_lo : ℝ) ^ 3)) :=
                mul_le_mul hM₀_hi h1 (Nat.cast_nonneg _) (pow_nonneg hL_pos.le 40)
            _ = 16 * ((Real.log B) ^ 40) * ((X_lo : ℝ) ^ 3) := by ring
        have hd'_le_Mn : (d' : ℝ) ≤ ((M₀ * n : ℕ) : ℝ) := by
          have : d' ≤ M₀ * n := (Nat.div_le_self dv.1 g_ℓ).trans (Nat.le_of_dvd hm1 hsub_dv.2.1)
          exact_mod_cast this
        have hu_sq : ((MaxNorm2 u : ℝ) ^ 2) ≤ 2 * ((M₀ * n : ℕ) : ℝ) := by
          calc ((MaxNorm2 u : ℝ) ^ 2) ≤ (Real.sqrt (2 * (d' : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hu_sqrt 2
            _ = 2 * (d' : ℝ) := Real.sq_sqrt (by positivity)
            _ ≤ 2 * ((M₀ * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hd'_le_Mn zero_le_two
        have hu_pow4 : ((MaxNorm2 u : ℝ) ^ 4) ≤ (3 * ((Real.log B) ^ 10) * (qX4 ^ 3)) ^ 4 := by
          have hX3 : (X_lo : ℝ) ^ 3 = (qX4 ^ 3) ^ 4 := by
            rw [← hqX4_pow]; ring
          have hL40 : (Real.log B) ^ 40 = ((Real.log B) ^ 10) ^ 4 :=
            (pow_mul_eq_r2 (m := 10) (n := 4) (k := 40) (by omega)).symm
          calc ((MaxNorm2 u : ℝ) ^ 4) = (((MaxNorm2 u : ℝ) ^ 2) ^ 2) := by ring
            _ ≤ (2 * ((M₀ * n : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hu_sq 2
            _ = 4 * (((M₀ * n : ℕ) : ℝ) ^ 2) := by ring
            _ ≤ 4 * (16 * ((Real.log B) ^ 40) * ((X_lo : ℝ) ^ 3)) :=
                mul_le_mul_of_nonneg_left hMn_sq (by norm_num)
            _ = 64 * (((Real.log B) ^ 10) ^ 4) * ((qX4 ^ 3) ^ 4) := by rw [hL40, hX3]; ring
            _ ≤ 81 * (((Real.log B) ^ 10) ^ 4) * ((qX4 ^ 3) ^ 4) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 81) (by positivity))
                  (by positivity)
            _ = (3 * ((Real.log B) ^ 10) * (qX4 ^ 3)) ^ 4 := by ring
        by_contra hgt
        exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
          (by omega : 4 ≠ 0)).not_ge hu_pow4
      have hu_le_3X : MaxNorm2 u ≤ 3 * X_lo := by
        have hL10_qX4 : (Real.log B) ^ 10 ≤ qX4 :=
          (pow_le_pow_right₀ (by linarith only [hL]) (by omega : 10 ≤ 40)).trans hL40_le_qX4
        have hr : (MaxNorm2 u : ℝ) ≤ ((3 * X_lo : ℕ) : ℝ) := by
          calc (MaxNorm2 u : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qX4 ^ 3) := hu_bound
            _ ≤ 3 * qX4 * (qX4 ^ 3) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hL10_qX4 (by norm_num)) (by positivity)
            _ = 3 * (qX4 ^ 4) := by ring
            _ = ((3 * X_lo : ℕ) : ℝ) := by rw [hqX4_pow]; push_cast; ring
        exact_mod_cast hr
      have hdu_le_3X : d_u ≤ 3 * X_lo := by
        calc d_u ≤ d_u * MaxNorm2 u₀ := Nat.le_mul_of_pos_right d_u hu₀_pos
          _ = MaxNorm2 u := hu_norm_eq.symm
          _ ≤ 3 * X_lo := hu_le_3X
      have hu₀_le_3X : MaxNorm2 u₀ ≤ 3 * X_lo := by
        calc MaxNorm2 u₀ ≤ d_u * MaxNorm2 u₀ := Nat.le_mul_of_pos_left _ hdu_pos
          _ = MaxNorm2 u := hu_norm_eq.symm
          _ ≤ 3 * X_lo := hu_le_3X
      have hj_valid : j ∈ J_valid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h2j_le.trans hu₀_le_3X, ?_⟩
        · exact Nat.lt_succ_of_le (Nat.log_mono_right hu₀_le_3X)
        · calc ((2 ^ j : ℕ) : ℝ) ≤ (MaxNorm2 u₀ : ℝ) := by exact_mod_cast h2j_le
            _ ≤ (MaxNorm2 u : ℝ) := by
                have : MaxNorm2 u₀ ≤ MaxNorm2 u := by
                  rw [hu_norm_eq]; exact Nat.le_mul_of_pos_left _ hdu_pos
                exact_mod_cast this
            _ ≤ 3 * ((Real.log B) ^ 10) * (qX4 ^ 3) := hu_bound
      have hdv_det : dv.1 = (g_ℓ * d_u) * q_d := by
        calc dv.1 = g_ℓ * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left dv.1 ℓ_x)).symm
          _ = g_ℓ * (d_u * q_d) := by rw [Nat.mul_div_cancel' hdu_dvd]
          _ = (g_ℓ * d_u) * q_d := (mul_assoc g_ℓ d_u q_d).symm
      have hqd_dvd_dv : q_d ∣ dv.1 := ⟨g_ℓ * d_u, by rw [hdv_det, mul_comm]⟩
      have hqd_sQuad : (q_d : ℤ) ∣ sQuad z u₀ :=
        dvd_sQuad_of_isQuadCyclicSublat_of_dvd hsub_dv hqd_dvd_dv hdvd_u₀
      have hs_ne0 : sQuad z u₀ ≠ 0 := sQuad_ne_zero_of_not_isSquare hu₀_can.ne_zero hnsq
      have hqd_mem : q_d ∈ (sQuad z u₀).natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hqd_sQuad, Int.natAbs_ne_zero.mpr hs_ne0⟩
      have hmdv_mem : (M₀ * n, dv) ∈ quadSublatPairsOfDet z u₀ (g_ℓ * d_u) q_d :=
        mem_quadSublatPairsOfDet hz_cop hz1 hz2 (Nat.mul_pos hg_pos hdu_pos) hqd_pos hm1
          (List.mem_toFinset.mp hdv₀) hdv_det hdvd_u₀
      have hmem_target : Ψ ((n, ℓ_x), (z, dv)) ∈ SkewTarget := by
        dsimp only [Ψ, SkewTarget]
        refine Finset.mem_biUnion.mpr ⟨(ℓ_x, g_ℓ),
          Finset.mem_biUnion.mpr ⟨ℓ_x, hℓ_icc,
            Finset.mem_image.mpr ⟨g_ℓ,
              Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right dv.1 ℓ_x, by omega⟩, rfl⟩⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨(d_u, j),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdu_pos, hdu_le_3X⟩, hj_valid⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨(z, u₀),
          Finset.mem_product.mpr ⟨hZ_sub hz₀,
            Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (le_of_lt hu₀_lt_2j),
              hu₀_can, h2j_le, hu₀_lt_2j⟩⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨q_d, hqd_mem, ?_⟩
        exact Finset.mem_image.mpr ⟨(M₀ * n, dv), hmdv_mem, rfl⟩
      refine ⟨hmem_target, ?_⟩
      have hpt_skew := abs_skewed_xSublat_term_le hB hX_ge1 hX_hi hZ_ge2
        hsub_dv.2.2.2.1 hz_lo.le hd'_pos hℓ1 hnot_well (E₀ n) (c_inv n) (S_cut n)
      have hdu_2j_le : (d_u : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (MaxNorm2 u : ℝ) := by
        have : d_u * (2 ^ j) ≤ MaxNorm2 u := by
          rw [hu_norm_eq]; exact Nat.mul_le_mul_left d_u h2j_le
        exact_mod_cast this
      dsimp only [termVal, Ψ, wt]
      refine hpt_skew.trans ?_
      have hdu_r_pos : (0 : ℝ) < (d_u : ℝ) := by exact_mod_cast hdu_pos
      have h2j_r_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      rw [mul_assoc (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (ℓ_x : ℝ)) (d_u : ℝ)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hdu_2j_le (by positivity))
    let B_shell : ℝ := Real.exp 32 * (3 * ((2 * X_lo : ℕ) : ℝ))
    have hBs_ge : Real.exp 32 ≤ B_shell := by
      dsimp only [B_shell]
      have h1 : (1 : ℝ) ≤ 3 * ((2 * X_lo : ℕ) : ℝ) := by
        have : 1 ≤ 3 * (2 * X_lo) := by omega
        exact_mod_cast this
      exact le_mul_of_one_le_right (Real.exp_pos 32).le h1
    have h6X_Bs : 6 * X_lo ≤ Nat.floor B_shell := by
      refine Nat.le_floor ?_
      dsimp only [B_shell]
      have hexp1 : (1 : ℝ) ≤ Real.exp 32 :=
        (by norm_num : (1 : ℝ) ≤ 32 + 1).trans (Real.add_one_le_exp 32)
      calc ((6 * X_lo : ℕ) : ℝ) = 1 * (3 * ((2 * X_lo : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ Real.exp 32 * (3 * ((2 * X_lo : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp1 (by positivity)
    have hlogBs_24 :
        (Real.log B_shell) ^ 24 ≤ 2 * ((1600 : ℝ) ^ 24) * qX64 := by
      have h1 := log_exp32_mul_pow24_le_q64 (R := 2 * X_lo) (by omega)
      set q2 := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((2 * X_lo : ℕ) : ℝ))))))
      have hq2_le : q2 ≤ 2 * qX64 := by
        have hq2_64 : q2 ^ 64 = ((2 * X_lo : ℕ) : ℝ) := by
          have : q2 ^ 64 = (((((q2 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
          dsimp [q2]
          rw [this,
            Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt (Nat.cast_nonneg _)]
        have hqX_64 : (2 * qX64) ^ 64 = ((2 : ℝ) ^ 64) * (X_lo : ℝ) := by
          rw [mul_pow]
          have : qX64 ^ 64 = (qX64 ^ 16) ^ 4 :=
            (pow_mul_eq_r2 (m := 16) (n := 4) (k := 64) (by omega)).symm
          rw [this, hqX64_pow16, hqX4_pow]
        have h2_64 : (2 : ℝ) ≤ (2 : ℝ) ^ 64 := le_self_pow₀ (by norm_num) (by omega)
        have hle64 : q2 ^ 64 ≤ (2 * qX64) ^ 64 := by
          rw [hq2_64, hqX_64]; push_cast
          exact mul_le_mul_of_nonneg_right h2_64 hX_pos.le
        by_contra hgt
        exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
          (by omega : 64 ≠ 0)).not_ge hle64
      calc (Real.log B_shell) ^ 24 ≤ ((1600 : ℝ) ^ 24) * q2 := h1
        _ ≤ ((1600 : ℝ) ^ 24) * (2 * qX64) :=
            mul_le_mul_of_nonneg_left hq2_le (by positivity)
        _ = 2 * ((1600 : ℝ) ^ 24) * qX64 := by ring
    have hZ₀_ge1 : 1 ≤ Z₀ := by dsimp [Z₀]; omega
    have hZ₀_Bs : Z₀ ≤ Nat.floor B_shell := (show Z₀ ≤ 6 * X_lo by dsimp [Z₀]; omega).trans h6X_Bs
    have hZ₀_sq : ((Z₀ : ℝ) ^ 2) ≤ 4 * ((Z_lo : ℝ) ^ 2) := by
      have h1 : (Z₀ : ℝ) ≤ 2 * (Z_lo : ℝ) := by
        dsimp [Z₀]; exact_mod_cast (show Z_lo + 1 ≤ 2 * Z_lo by omega)
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      linarith only [h2]
    have hinner_zu : ∀ lg ∈ LG_set, ∀ dj ∈ DJ_set,
        (∑ b ∈ (Z_shell ×ˢ U_shell dj.2).biUnion (fun zu =>
            ((sQuad zu.1 zu.2).natAbs.divisors).biUnion fun q_d =>
              (quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image fun mdv =>
                (lg, dj, zu, (q_d, mdv))),
          wt b) ≤
        ((96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
            ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) / (X_lo : ℝ)) *
          ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
          ((((dj.1.divisors.card : ℕ) : ℝ) ^ 2) / (dj.1 : ℝ)) := by
      intro lg hlg dj hdj
      obtain ⟨ℓ₀, hℓ₀, hlg_img⟩ := Finset.mem_biUnion.mp hlg
      obtain ⟨g₀, hg₀, hlg_eq⟩ := Finset.mem_image.mp hlg_img
      have hℓ_eq : lg.1 = ℓ₀ := congrArg Prod.fst hlg_eq.symm
      have hg_eq : lg.2 = g₀ := congrArg Prod.snd hlg_eq.symm
      have hℓ_pos : 1 ≤ lg.1 := hℓ_eq ▸ (Finset.mem_Icc.mp hℓ₀).1
      have hg_pos : 1 ≤ lg.2 := hg_eq ▸ Nat.pos_of_mem_divisors hg₀
      obtain ⟨hdu_icc, hj_val⟩ := Finset.mem_product.mp hdj
      have hdu_pos : 1 ≤ dj.1 := (Finset.mem_Icc.mp hdu_icc).1
      obtain ⟨_, h2j_3X, h2j_bound⟩ := Finset.mem_filter.mp hj_val
      have h2j_pos : 1 ≤ 2 ^ dj.2 := Nat.one_le_pow dj.2 2 zero_lt_two
      have h2j_Bs : 2 ^ dj.2 ≤ Nat.floor B_shell :=
        (h2j_3X.trans (by omega : 3 * X_lo ≤ 6 * X_lo)).trans h6X_Bs
      let w0 : ℝ :=
        (40000000 * B * ((Real.log B) ^ 12)) /
          (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ) * ((2 ^ dj.2 : ℕ) : ℝ))
      have hw0_nn : 0 ≤ w0 := by dsimp [w0]; positivity
      have hR_pos : 1 ≤ lg.2 * dj.1 := Nat.mul_pos hg_pos hdu_pos
      have hR_tau : (((lg.2 * dj.1).divisors.card : ℕ) : ℝ) ^ 2 ≤
          (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) := by
        have hm : (((lg.2 * dj.1).divisors.card : ℕ) : ℝ) ≤
            ((lg.2.divisors.card : ℕ) : ℝ) * ((dj.1.divisors.card : ℕ) : ℝ) := by
          exact_mod_cast divisors_card_mul_le lg.2 dj.1
        calc (((lg.2 * dj.1).divisors.card : ℕ) : ℝ) ^ 2
            ≤ (((lg.2.divisors.card : ℕ) : ℝ) * ((dj.1.divisors.card : ℕ) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
          _ = (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) :=
              mul_pow _ _ 2
      have hzu_pt : ∀ zu ∈ Z_shell ×ˢ U_shell dj.2,
          (∑ b ∈ ((sQuad zu.1 zu.2).natAbs.divisors).biUnion (fun q_d =>
              (quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image fun mdv =>
                (lg, dj, zu, (q_d, mdv))),
            wt b) ≤
          w0 * (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) *
            ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ) := by
        intro zu hzu
        obtain ⟨hz_sh, hu_sh⟩ := Finset.mem_product.mp hzu
        obtain ⟨_, hz_can, hz_nsq, hz_lo_sh, _⟩ := Finset.mem_filter.mp hz_sh
        obtain ⟨hz_cop, hz2_pos⟩ :=
          (isCanon2_iff_of_one_lt_maxNorm2 (lt_of_lt_of_le (by dsimp [Z₀]; omega : 1 < Z₀) hz_lo_sh)).mp hz_can
        have hz1_ne : zu.1.1 ≠ 0 := fun h0 => hz_nsq ⟨0, by rw [h0]; ring⟩
        obtain ⟨_, hu_can, _, _⟩ := Finset.mem_filter.mp hu_sh
        refine le_trans (sum_biUnion_le_of_nonneg _ _ hwt_nn) ?_
        calc (∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors,
                ∑ b ∈ (quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image
                  (fun mdv => (lg, dj, zu, (q_d, mdv))), wt b)
            ≤ ∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors,
                w0 * ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) *
                  (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) * ((q_d.divisors.card : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun q_d hqd => ?_
              have hqd_pos : 1 ≤ q_d := Nat.pos_of_mem_divisors hqd
              have hwt_eq : ∀ b ∈ (quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image
                  (fun mdv => (lg, dj, zu, (q_d, mdv))), wt b = w0 := by
                intro b hb
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
                rfl
              rw [Finset.sum_congr rfl hwt_eq, Finset.sum_const, nsmul_eq_mul, mul_comm _ w0]
              refine mul_le_mul_of_nonneg_left ?_ hw0_nn
              have hc_le :
                  (((quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image
                    (fun mdv => (lg, dj, zu, (q_d, mdv)))).card : ℝ) ≤
                  ((((lg.2 * dj.1).divisors.card : ℕ) : ℝ) ^ 2) * ((q_d.divisors.card : ℕ) : ℝ) := by
                have h1 :
                    ((quadSublatPairsOfDet zu.1 zu.2 (lg.2 * dj.1) q_d).image
                      (fun mdv => (lg, dj, zu, (q_d, mdv)))).card ≤
                    (lg.2 * dj.1).divisors.card ^ 2 * q_d.divisors.card :=
                  Finset.card_image_le.trans
                    (card_quadSublatPairsOfDet_le hz_cop hz1_ne hz2_pos.ne' hu_can.1 hR_pos hqd_pos)
                exact_mod_cast h1
              exact hc_le.trans (mul_le_mul_of_nonneg_right hR_tau (Nat.cast_nonneg _))
          _ = w0 * (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) *
                ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ) := by
              rw [Nat.cast_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      let U_any := (intBox2 (2 * (2 ^ dj.2))).filter fun u₀ =>
        2 ^ dj.2 ≤ MaxNorm2 u₀ ∧ MaxNorm2 u₀ < 2 * (2 ^ dj.2)
      have hsub_u : Z_shell ×ˢ U_shell dj.2 ⊆ Z_shell ×ˢ U_any := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hb, _, h1, h2⟩ := Finset.mem_filter.mp hp2
        exact Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩
      have htau2_Bs := sum_tau2_sQuad_any_u_right_le hBs_ge hZ₀_ge1 h2j_pos hZ₀_Bs h2j_Bs
      have hzu_sum :
          (∑ zu ∈ Z_shell ×ˢ U_shell dj.2,
              ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ)) ≤
            8 * (10 : ℝ) ^ 38 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * qX64 *
              (((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) := by
        calc (∑ zu ∈ Z_shell ×ˢ U_shell dj.2,
                ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ))
            ≤ ∑ zu ∈ Z_shell ×ˢ U_any,
                ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B_shell) ^ 24) *
                ((((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z₀ : ℝ) ^ 2)) := htau2_Bs
          _ ≤ (10 : ℝ) ^ 38 * divisorsPow16Const * (2 * ((1600 : ℝ) ^ 24) * qX64) *
                ((((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * (4 * ((Z_lo : ℝ) ^ 2))) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hlogBs_24 (mul_nonneg (h10_nn 38) hC16_nn))
                (mul_le_mul_of_nonneg_left hZ₀_sq (sq_nonneg _))
                (by positivity)
                (mul_nonneg (mul_nonneg (h10_nn 38) hC16_nn) (by positivity))
          _ = 8 * (10 : ℝ) ^ 38 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * qX64 *
                (((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) := by
              let c38 := (10 : ℝ) ^ 38
              let c1600 := (1600 : ℝ) ^ 24
              change c38 * divisorsPow16Const * (2 * c1600 * qX64) *
                  ((((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * (4 * ((Z_lo : ℝ) ^ 2))) =
                8 * c38 * c1600 * divisorsPow16Const * qX64 *
                  (((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)
              ring
      have hw0_comb :
          w0 * (8 * (10 : ℝ) ^ 38 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * qX64 *
              (((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) ≤
            ((96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) /
              ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) := by
        have h40m : (40000000 : ℝ) = 4 * ((10 : ℝ) ^ 7) := by norm_num
        have h7_38 : ((10 : ℝ) ^ 7) * ((10 : ℝ) ^ 38) = (10 : ℝ) ^ 45 :=
          pow_add_eq_r2 (by omega)
        have h12_10 : ((Real.log B) ^ 12) * ((Real.log B) ^ 10) = (Real.log B) ^ 22 :=
          pow_add_eq_r2 (by omega)
        have h2j_pos_r : (0 : ℝ) < ((2 ^ dj.2 : ℕ) : ℝ) := by exact_mod_cast h2j_pos
        have hlg_pos_r : (0 : ℝ) < (lg.1 : ℝ) := by exact_mod_cast hℓ_pos
        have hdj_pos_r : (0 : ℝ) < (dj.1 : ℝ) := by exact_mod_cast hdu_pos
        have hcancel :
            w0 * (8 * (10 : ℝ) ^ 38 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * qX64 *
                (((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) =
              ((32 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                  ((Real.log B) ^ 12) * qX64) /
                ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) * ((2 ^ dj.2 : ℕ) : ℝ) := by
          dsimp only [w0]
          rw [h40m, ← h7_38]
          let c7 := (10 : ℝ) ^ 7
          let c38 := (10 : ℝ) ^ 38
          let c1600 := (1600 : ℝ) ^ 24
          let l12 := (Real.log B) ^ 12
          change ((4 * c7 * B * l12) /
              (((Z_lo : ℝ) ^ 2) * (X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ) * ((2 ^ dj.2 : ℕ) : ℝ))) *
              (8 * c38 * c1600 * divisorsPow16Const * qX64 * (((2 ^ dj.2 : ℕ) : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) =
            ((32 * (c7 * c38) * c1600 * divisorsPow16Const * B * l12 * qX64) /
              ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) * ((2 ^ dj.2 : ℕ) : ℝ)
          field_simp [hZ_pos.ne', hX_pos.ne', hlg_pos_r.ne', hdj_pos_r.ne', h2j_pos_r.ne']
          ring
        rw [hcancel]
        calc ((32 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                ((Real.log B) ^ 12) * qX64) /
              ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) * ((2 ^ dj.2 : ℕ) : ℝ)
            ≤ ((32 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                ((Real.log B) ^ 12) * qX64) /
              ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) *
              (3 * ((Real.log B) ^ 10) * (qX4 ^ 3)) :=
              mul_le_mul_of_nonneg_left h2j_bound
                (div_nonneg
                  (mul_nonneg
                    (mul_nonneg
                      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h10_nn 45))
                        (by positivity)) hC16_nn) hB_pos.le)
                      (pow_nonneg hL_pos.le 12)) hqX64_pos.le)
                  (by positivity))
          _ = ((96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) /
              ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) := by
              rw [← h12_10]
              let c45 := (10 : ℝ) ^ 45
              let c1600 := (1600 : ℝ) ^ 24
              let l12 := (Real.log B) ^ 12
              let l10 := (Real.log B) ^ 10
              change ((32 * c45 * c1600 * divisorsPow16Const * B * l12 * qX64) /
                  ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) * (3 * l10 * (qX4 ^ 3)) =
                (96 * c45 * c1600 * divisorsPow16Const * B * (l12 * l10) * (qX4 ^ 3) * qX64) /
                  ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))
              ring
      refine le_trans (sum_biUnion_le_of_nonneg _ _ hwt_nn) ?_
      calc (∑ zu ∈ Z_shell ×ˢ U_shell dj.2, _)
          ≤ ∑ zu ∈ Z_shell ×ˢ U_shell dj.2,
              w0 * (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) *
                ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ) :=
            Finset.sum_le_sum hzu_pt
        _ = (w0 * (∑ zu ∈ Z_shell ×ˢ U_shell dj.2,
              ((∑ q_d ∈ (sQuad zu.1 zu.2).natAbs.divisors, q_d.divisors.card : ℕ) : ℝ))) *
              (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (((96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) /
              ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ)))) *
              (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left hzu_sum hw0_nn).trans hw0_comb)
                (sq_nonneg _))
              (sq_nonneg _)
        _ = ((96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
              ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) / (X_lo : ℝ)) *
            ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
            ((((dj.1.divisors.card : ℕ) : ℝ) ^ 2) / (dj.1 : ℝ)) := by
            let K0 := 96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
              ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64
            change (K0 / ((X_lo : ℝ) * (lg.1 : ℝ) * (dj.1 : ℝ))) *
                (((lg.2.divisors.card : ℕ) : ℝ) ^ 2) * (((dj.1.divisors.card : ℕ) : ℝ) ^ 2) =
              (K0 / (X_lo : ℝ)) *
                ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
                ((((dj.1.divisors.card : ℕ) : ℝ) ^ 2) / (dj.1 : ℝ))
            ring
    have hJ_card_le : (J_valid.card : ℝ) ≤ 4 * Real.log B := by
      have hc1 : (J_valid.card : ℝ) ≤ (J_max : ℝ) := by
        have h1 : J_valid.card ≤ J_max :=
          (Finset.card_le_card (Finset.filter_subset _ (Finset.range J_max))).trans
            (Finset.card_range J_max).le
        exact_mod_cast h1
      set k := Nat.log 2 (3 * X_lo)
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ 3 * B := by
        have h1 : 2 ^ k ≤ 3 * Nat.floor B :=
          (Nat.pow_log_le_self 2 (by omega : 3 * X_lo ≠ 0)).trans
            (Nat.mul_le_mul_left 3 ((le_of_lt hX_lt).trans hX_B))
        calc ((2 ^ k : ℕ) : ℝ) ≤ ((3 * Nat.floor B : ℕ) : ℝ) := by exact_mod_cast h1
          _ = 3 * (Nat.floor B : ℝ) := Nat.cast_mul 3 _
          _ ≤ 3 * B := mul_le_mul_of_nonneg_left hH_le (by norm_num)
      have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hl := Real.log_le_log (by norm_num) he
        rw [Real.log_exp, one_div, Real.log_inv] at hl
        linarith only [hl]
      have hlog3_hi : Real.log 3 ≤ 2 := by
        have : (3 : ℝ) ≤ Real.exp 2 :=
          (by norm_num : (3 : ℝ) ≤ 2 + 1).trans (Real.add_one_le_exp 2)
        calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
          _ = 2 := Real.log_exp 2
      have hk_log : (k : ℝ) * (1 / 2 : ℝ) ≤ 2 + Real.log B := by
        calc (k : ℝ) * (1 / 2 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2_lo (Nat.cast_nonneg k)
          _ = Real.log (((2 ^ k : ℕ) : ℝ)) := by push_cast; rw [Real.log_pow]
          _ ≤ Real.log (3 * B) := Real.log_le_log (by positivity) h2k_le
          _ = Real.log 3 + Real.log B := Real.log_mul (by norm_num) hB_pos.ne'
          _ ≤ 2 + Real.log B := by linarith only [hlog3_hi]
      have hJ_eq : (J_max : ℝ) = (k : ℝ) + 1 := by dsimp [J_max, k]; push_cast; rfl
      linarith only [hc1, hJ_eq, hk_log, hL]
    have hdu_sum_le :
        (∑ d_u ∈ Finset.Icc 1 (3 * X_lo), (((d_u.divisors.card : ℕ) : ℝ) ^ 2) / (d_u : ℝ)) ≤
          ((4 : ℝ) ^ 4) * ((Real.log B) ^ 4) := by
      have h1 := sum_divisors_sq_div_Icc_le (N := 3 * X_lo) (by omega)
      have hlog3X : 1 + Real.log ((3 * X_lo : ℕ) : ℝ) ≤ 4 * Real.log B := by
        have h3X_le : ((3 * X_lo : ℕ) : ℝ) ≤ 3 * B := by
          have : 3 * X_lo ≤ 3 * Nat.floor B :=
            Nat.mul_le_mul_left 3 ((le_of_lt hX_lt).trans hX_B)
          calc ((3 * X_lo : ℕ) : ℝ) ≤ ((3 * Nat.floor B : ℕ) : ℝ) := by exact_mod_cast this
            _ = 3 * (Nat.floor B : ℝ) := Nat.cast_mul 3 _
            _ ≤ 3 * B := mul_le_mul_of_nonneg_left hH_le (by norm_num)
        have hlog3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 :=
            (by norm_num : (3 : ℝ) ≤ 2 + 1).trans (Real.add_one_le_exp 2)
          calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hl : Real.log ((3 * X_lo : ℕ) : ℝ) ≤ 2 + Real.log B := by
          calc Real.log ((3 * X_lo : ℕ) : ℝ) ≤ Real.log (3 * B) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < 3 * X_lo)) h3X_le
            _ = Real.log 3 + Real.log B := Real.log_mul (by norm_num) hB_pos.ne'
            _ ≤ 2 + Real.log B := by linarith only [hlog3]
        linarith only [hl, hL]
      have hnn : 0 ≤ 1 + Real.log ((3 * X_lo : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((3 * X_lo : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * X_lo)
        linarith [Real.log_nonneg this]
      calc (∑ d_u ∈ Finset.Icc 1 (3 * X_lo), (((d_u.divisors.card : ℕ) : ℝ) ^ 2) / (d_u : ℝ))
          ≤ (1 + Real.log ((3 * X_lo : ℕ) : ℝ)) ^ 4 := h1
        _ ≤ (4 * Real.log B) ^ 4 := pow_le_pow_left₀ hnn hlog3X 4
        _ = ((4 : ℝ) ^ 4) * ((Real.log B) ^ 4) := mul_pow 4 (Real.log B) 4
    have hdj_sum_le :
        (∑ dj ∈ DJ_set, ((((dj.1.divisors.card : ℕ) : ℝ) ^ 2) / (dj.1 : ℝ))) ≤
          (4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5) := by
      dsimp only [DJ_set]
      rw [Finset.sum_product]
      dsimp only
      simp_rw [Finset.sum_const, nsmul_eq_mul, mul_comm (J_valid.card : ℝ), ← Finset.sum_mul]
      calc (∑ d_u ∈ Finset.Icc 1 (3 * X_lo), (((d_u.divisors.card : ℕ) : ℝ) ^ 2) / (d_u : ℝ)) *
              (J_valid.card : ℝ)
          ≤ (((4 : ℝ) ^ 4) * ((Real.log B) ^ 4)) * (4 * Real.log B) :=
            mul_le_mul hdu_sum_le hJ_card_le (Nat.cast_nonneg _) (by positivity)
        _ = (4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5) := by
            have : ((Real.log B) ^ 4) * Real.log B = (Real.log B) ^ 5 :=
              (pow_succ (Real.log B) 4).symm
            calc (((4 : ℝ) ^ 4) * ((Real.log B) ^ 4)) * (4 * Real.log B)
                = (4 * ((4 : ℝ) ^ 4)) * (((Real.log B) ^ 4) * Real.log B) := by ring
              _ = (4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5) := by rw [this]
    have hlg_sum_le :
        (∑ lg ∈ LG_set, ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ))) ≤
          ((81 : ℝ) ^ 5) * ((Real.log B) ^ 5) := by
      have heq :
          (∑ lg ∈ LG_set, ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ))) =
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ((1 : ℝ) / (ℓ_x : ℝ)) *
                (∑ g_ℓ ∈ ℓ_x.divisors, (((g_ℓ.divisors.card : ℕ) : ℝ) ^ 2)) := by
        dsimp only [LG_set]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ℓ_x _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
          exact Finset.sum_congr rfl fun g_ℓ _ => by dsimp only; ring
        · intro ℓ₁ _ ℓ₂ _ hne
          unfold Function.onFun; rw [Finset.disjoint_left]
          intro q h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (congrArg Prod.fst heq).symm
      have hlogLs : 1 + Real.log (L_sub B : ℝ) ≤ 81 * Real.log B := by
        have hLs_pos_r : (0 : ℝ) < (L_sub B : ℝ) := by exact_mod_cast hLs_pos
        have hll : Real.log (Real.log B) ≤ Real.log B := by
          have := Real.add_one_le_exp (Real.log (Real.log B))
          rw [Real.exp_log hL_pos] at this
          linarith
        have hl : Real.log (L_sub B : ℝ) ≤ 80 * Real.log B := by
          calc Real.log (L_sub B : ℝ) ≤ Real.log ((Real.log B) ^ 80) :=
                Real.log_le_log hLs_pos_r hLs_hi
            _ = 80 * Real.log (Real.log B) := by rw [Real.log_pow]; ring
            _ ≤ 80 * Real.log B := mul_le_mul_of_nonneg_left hll (by norm_num)
        linarith only [hL, hl]
      have hnn : 0 ≤ 1 + Real.log (L_sub B : ℝ) := by
        have : (1 : ℝ) ≤ (L_sub B : ℝ) := by exact_mod_cast hLs_pos
        linarith [Real.log_nonneg this]
      rw [heq]
      calc (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ((1 : ℝ) / (ℓ_x : ℝ)) *
                (∑ g_ℓ ∈ ℓ_x.divisors, (((g_ℓ.divisors.card : ℕ) : ℝ) ^ 2)))
          ≤ (1 + Real.log (L_sub B : ℝ)) ^ 5 := sum_inv_mul_sum_divisors_sq_le hLs_pos
        _ ≤ (81 * Real.log B) ^ 5 := pow_le_pow_left₀ hnn hlogLs 5
        _ = ((81 : ℝ) ^ 5) * ((Real.log B) ^ 5) := mul_pow 81 (Real.log B) 5
    have hqX_ratio : ((qX4 ^ 3) * qX64) / (X_lo : ℝ) ≤ 1 / ((Real.log B) ^ 37) := by
      have hX_64 : (X_lo : ℝ) = (qX4 ^ 3) * (qX64 ^ 16) := by
        rw [hqX64_pow16, ← hqX4_pow]; ring
      have h16 : qX64 ^ 16 = qX64 * (qX64 ^ 15) := by
        rw [mul_comm, ← pow_succ]
      have hq15_pos : 0 < qX64 ^ 15 := pow_pos hqX64_pos 15
      have hrat_eq : ((qX4 ^ 3) * qX64) / (X_lo : ℝ) = 1 / (qX64 ^ 15) := by
        rw [hX_64, h16]
        field_simp [hqX4_pos.ne', hqX64_pos.ne', hq15_pos.ne']
      rw [hrat_eq]
      exact one_div_le_one_div_of_le (pow_pos hL_pos 37) hL37_le_qX64_15
    have hconst_146 :
        (96 : ℝ) * ((10 : ℝ) ^ 45) * ((1600 : ℝ) ^ 24) *
          (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5) ≤ (10 : ℝ) ^ 146 := by
      have h1600 : (1600 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 84 := by
        have h2 : (1600 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 7 := by norm_num
        calc (1600 : ℝ) ^ 24 = ((1600 : ℝ) ^ 2) ^ 12 :=
              (pow_mul_eq_r2 (m := 2) (n := 12) (k := 24) (by omega)).symm
          _ ≤ ((10 : ℝ) ^ 7) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12
          _ = (10 : ℝ) ^ 84 := pow_mul_eq_r2 (m := 7) (n := 12) (k := 84) (by omega)
      have hrem : (96 : ℝ) * (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5) ≤ (10 : ℝ) ^ 17 := by
        norm_num
      have h1 :
          (96 : ℝ) * ((10 : ℝ) ^ 45) * ((1600 : ℝ) ^ 24) *
            (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5) =
          ((96 : ℝ) * (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5)) *
            ((10 : ℝ) ^ 45) * ((1600 : ℝ) ^ 24) := by
        let c45 := (10 : ℝ) ^ 45
        let c1600 := (1600 : ℝ) ^ 24
        change (96 : ℝ) * c45 * c1600 * (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5) =
          ((96 : ℝ) * (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5)) * c45 * c1600
        ring
      rw [h1]
      calc ((96 : ℝ) * (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5)) *
              ((10 : ℝ) ^ 45) * ((1600 : ℝ) ^ 24)
          ≤ ((10 : ℝ) ^ 17) * ((10 : ℝ) ^ 45) * ((10 : ℝ) ^ 84) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hrem (h10_nn 45))
              h1600 (by positivity)
              (mul_nonneg (h10_nn 17) (h10_nn 45))
        _ = (10 : ℝ) ^ 146 := by
            rw [pow_add_eq_r2 (m := 17) (n := 45) (k := 62) (by omega),
                pow_add_eq_r2 (m := 62) (n := 84) (k := 146) (by omega)]
    let K_base : ℝ :=
      (96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
        ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) / (X_lo : ℝ)
    have hKbase_nn : 0 ≤ K_base := by
      dsimp only [K_base]
      exact div_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg
                  (mul_nonneg (mul_nonneg (by norm_num) (h10_nn 45)) (by positivity))
                  hC16_nn) hB_pos.le)
              (pow_nonneg hL_pos.le 22)) (pow_nonneg hqX4_pos.le 3)) hqX64_pos.le)
        hX_pos.le
    have htarget_le :
        (∑ t ∈ SkewTarget, wt t) ≤
          K_base * (((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5)) *
            (((81 : ℝ) ^ 5) * ((Real.log B) ^ 5))) := by
      dsimp only [SkewTarget]
      refine le_trans (sum_biUnion_le_of_nonneg _ _ hwt_nn) ?_
      calc (∑ lg ∈ LG_set, ∑ t ∈ DJ_set.biUnion _, wt t)
          ≤ ∑ lg ∈ LG_set,
              K_base * ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
                ((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5)) := by
            refine Finset.sum_le_sum fun lg hlg => ?_
            refine le_trans (sum_biUnion_le_of_nonneg _ _ hwt_nn) ?_
            calc (∑ dj ∈ DJ_set, _)
                ≤ ∑ dj ∈ DJ_set,
                    K_base * ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
                      ((((dj.1.divisors.card : ℕ) : ℝ) ^ 2) / (dj.1 : ℝ)) :=
                  Finset.sum_le_sum fun dj hdj => hinner_zu lg hlg dj hdj
              _ = K_base * ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
                    (∑ dj ∈ DJ_set, ((((dj.1.divisors.card : ℕ) : ℝ) ^ 2) / (dj.1 : ℝ))) := by
                  rw [← Finset.mul_sum]
              _ ≤ K_base * ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ)) *
                    ((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5)) :=
                  mul_le_mul_of_nonneg_left hdj_sum_le
                    (mul_nonneg hKbase_nn (by positivity))
        _ = (K_base * ((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5))) *
              (∑ lg ∈ LG_set, ((((lg.2.divisors.card : ℕ) : ℝ) ^ 2) / (lg.1 : ℝ))) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun lg _ => by ring
        _ ≤ (K_base * ((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5))) *
              (((81 : ℝ) ^ 5) * ((Real.log B) ^ 5)) :=
            mul_le_mul_of_nonneg_left hlg_sum_le
              (mul_nonneg hKbase_nn (mul_nonneg (by norm_num) (pow_nonneg hL_pos.le 5)))
        _ = K_base * (((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5)) *
              (((81 : ℝ) ^ 5) * ((Real.log B) ^ 5))) := by ring
    rw [hsum_active]
    have himg_sub : SkewActive.image Ψ ⊆ SkewTarget := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      exact (hΨ_spec p hp).1
    calc |(∑ p ∈ SkewActive, termVal p)|
        ≤ ∑ p ∈ SkewActive, |termVal p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ SkewActive, wt (Ψ p) := Finset.sum_le_sum fun p hp => (hΨ_spec p hp).2
      _ = ∑ t ∈ SkewActive.image Ψ, wt t := (Finset.sum_image hΨ_inj).symm
      _ ≤ ∑ t ∈ SkewTarget, wt t :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun t _ _ => hwt_nn t)
      _ ≤ K_base * (((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5)) *
            (((81 : ℝ) ^ 5) * ((Real.log B) ^ 5))) := htarget_le
      _ ≤ ((10 : ℝ) ^ 146 * divisorsPow16Const * B) / ((Real.log B) ^ 5) := by
          dsimp only [K_base]
          have hL32 : ((Real.log B) ^ 22) * ((Real.log B) ^ 5) * ((Real.log B) ^ 5) =
              (Real.log B) ^ 32 := by
            rw [pow_add_eq_r2 (m := 22) (n := 5) (k := 27) (by omega),
                pow_add_eq_r2 (m := 27) (n := 5) (k := 32) (by omega)]
          have hL37 : (Real.log B) ^ 37 = ((Real.log B) ^ 32) * ((Real.log B) ^ 5) :=
            (pow_add_eq_r2 (m := 32) (n := 5) (k := 37) (by omega)).symm
          let C_num : ℝ :=
            (96 : ℝ) * ((10 : ℝ) ^ 45) * ((1600 : ℝ) ^ 24) *
              (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5)
          have hC_nn : 0 ≤ C_num :=
            mul_nonneg
              (mul_nonneg
                (mul_nonneg (mul_nonneg (by norm_num) (h10_nn 45)) (by positivity))
                (by norm_num)) (by norm_num)
          have hfact :
              ((96 * (10 : ℝ) ^ 45 * ((1600 : ℝ) ^ 24) * divisorsPow16Const * B *
                  ((Real.log B) ^ 22) * (qX4 ^ 3) * qX64) / (X_lo : ℝ)) *
                (((4 * ((4 : ℝ) ^ 4)) * ((Real.log B) ^ 5)) *
                  (((81 : ℝ) ^ 5) * ((Real.log B) ^ 5))) =
              (C_num * divisorsPow16Const * B * ((Real.log B) ^ 32)) *
                (((qX4 ^ 3) * qX64) / (X_lo : ℝ)) := by
            rw [← hL32]
            dsimp only [C_num]
            let c45 := (10 : ℝ) ^ 45
            let c1600 := (1600 : ℝ) ^ 24
            let l22 := (Real.log B) ^ 22
            let l5 := (Real.log B) ^ 5
            change ((96 * c45 * c1600 * divisorsPow16Const * B * l22 * (qX4 ^ 3) * qX64) /
                (X_lo : ℝ)) * (((4 * ((4 : ℝ) ^ 4)) * l5) * (((81 : ℝ) ^ 5) * l5)) =
              (((96 : ℝ) * c45 * c1600 * (4 * ((4 : ℝ) ^ 4)) * ((81 : ℝ) ^ 5)) *
                divisorsPow16Const * B * (l22 * l5 * l5)) *
                (((qX4 ^ 3) * qX64) / (X_lo : ℝ))
            ring
          rw [hfact]
          have h32_ne : (Real.log B) ^ 32 ≠ 0 := pow_ne_zero 32 hL_pos.ne'
          calc (C_num * divisorsPow16Const * B * ((Real.log B) ^ 32)) *
                  (((qX4 ^ 3) * qX64) / (X_lo : ℝ))
              ≤ (C_num * divisorsPow16Const * B * ((Real.log B) ^ 32)) *
                  (1 / ((Real.log B) ^ 37)) :=
                mul_le_mul_of_nonneg_left hqX_ratio
                  (mul_nonneg (mul_nonneg (mul_nonneg hC_nn hC16_nn) hB_pos.le)
                    (pow_nonneg hL_pos.le 32))
            _ = (C_num * divisorsPow16Const * B) / ((Real.log B) ^ 5) := by
                rw [hL37]
                have h5_ne : (Real.log B) ^ 5 ≠ 0 := pow_ne_zero 5 hL_pos.ne'
                generalize (Real.log B) ^ 32 = l32 at h32_ne ⊢
                generalize (Real.log B) ^ 5 = l5 at h5_ne ⊢
                field_simp [h32_ne, h5_ne]
            _ ≤ ((10 : ℝ) ^ 146 * divisorsPow16Const * B) / ((Real.log B) ^ 5) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hconst_146 hC16_nn) hB_pos.le)
                  (pow_nonneg hL_pos.le 5)
  · have hrhs_nn : 0 ≤ ((10 : ℝ) ^ 146 * divisorsPow16Const * B) / ((Real.log B) ^ 5) :=
      div_nonneg (mul_nonneg (mul_nonneg (h10_nn 146) hC16_nn) hB_pos.le)
        (pow_nonneg hL_pos.le 5)
    by_cases hX_lt : X_lo < X_hi
    · by_cases hZ_lt : Z_lo < Z_hi
      · have hN0 : N_max = 0 := by omega
        subst hN0
        simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, abs_zero]
        exact hrhs_nn
      · have hempty : canonNonSqZFinset Z_lo Z_hi = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨hcan_a, _⟩ := Finset.mem_filter.mp hz
          obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hcan_a
          exact hZ_lt (lt_of_lt_of_le hlo hhi)
        simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
        exact hrhs_nn
    · have hslice_empty : ∀ (S : ℝ) (z : ℤ × ℤ),
          contXSliceSet X_lo X_hi S (intCast2 z) = ∅ := by
        intro S z
        ext ξ
        simp only [contXSliceSet, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hlo, hhi, _⟩
        have hlt : (X_lo : ℝ) < (X_hi : ℝ) := lt_of_lt_of_le hlo hhi
        exact hX_lt (by exact_mod_cast hlt)
      have hx0 : ∀ (n ℓ_x : ℕ) (z : ℤ × ℤ) (dv : ℕ × (ℤ × ℤ)),
          xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
            (E₀ n) (c_inv n) (S_cut n) z dv.2 = 0 := by
        intro n ℓ_x z dv
        unfold xSublatZSlice
        simp [hslice_empty]
      have hc0 : ∀ (n : ℕ) (z : ℤ × ℤ),
          xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z = 0 := by
        intro n z
        unfold xContZSlice
        simp [hslice_empty]
      simp only [hx0, hc0, mul_zero, sub_zero, Finset.sum_const_zero, abs_zero]
      exact hrhs_nn

/-- **Master Theorem of `XZRegime2Inner.lean` (Regime 2 Inner `x`-Sublattice Reduction)**:
In Regime 2 (`Z_lo < X_lo`), reduces `∑_{n=1}^{N_max} discHypTerm` to the quadratic-weight
weighted `z`-slice sum
`∑_{n=1}^{N_max} (primLatConst * ∏_{p ∣ M₀ * n} p / (p + 1)) * ∑_{z ∈ canonNonSqZFinset Z_lo Z_hi} quadSublatWeight z (M₀ * n) * xContZSlice z`,
up to `O(B (1 + log M₀) / (M₀ log B)) + O(((divisorsPow16Const ^ 3) + C_avg) * B / (log B)⁵)`. -/
theorem abs_regime2_discHyp_sub_quadWeight_slice_le {B C_avg : ℝ}
    (hB : Real.exp 32 ≤ B) (hC_avg : 0 ≤ C_avg)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (_hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hZX : Z_lo < X_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n)
    (hQuadAvg : ∀ M₁ N₁ : ℕ, 1 ≤ M₁ → (M₁ : ℝ) ≤ (Real.log B) ^ 120 →
      N₁ ≤ hypNMax X_hi Z_hi M₁ →
      (∑ n ∈ Finset.Icc 1 N₁,
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₁ * n)) ≤
      (320 * ((Z_lo : ℝ) ^ 2) * Real.log B) / (M₁ : ℝ) +
        (C_avg * ((Z_lo : ℝ) ^ 2)) / ((Real.log B) ^ 4)) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) -
          ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              quadSublatWeight z (M₀ * n) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)))| ≤
      (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        (((10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) + 26000000 * C_avg) * B) /
          ((Real.log B) ^ 5) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  have hZ_ge1 : 1 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith)
  have hX_ge1 : 1 ≤ X_lo := (lt_of_le_of_lt hZ_ge1 hZX).le
  have hLs_le_X : L_sub B ≤ X_hi := by
    have h1 : L_sub B ≤ Z_cut B := by
      unfold L_sub Z_cut
      refine Nat.floor_mono ?_
      calc (Real.log B) ^ 80 ≤ (Real.log B) ^ 160 := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ 32 * (Real.log B) ^ 160 := by
            have : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
            linarith
    exact (((h1.trans hZ_cut).trans hZX.le).trans hX_le)
  let E_tail : ℝ :=
    ∑ n ∈ Finset.Icc 1 N_max,
      ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                (E₀ n) (c_inv n) (S_cut n) z dv.2
  let E_well : ℝ :=
    ∑ n ∈ Finset.Icc 1 N_max,
      ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
              (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)
  let E_skew : ℝ :=
    ∑ n ∈ Finset.Icc 1 N_max,
      ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        ∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
              (fun ℓ_x => ¬ isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)
  let E_ser : ℝ :=
    ∑ n ∈ Finset.Icc 1 N_max,
      ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        ((∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
              ((ArithmeticFunction.moebius ℓ_x : ℝ) /
                ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) -
          ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            quadSublatWeight z (M₀ * n) *
              xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z))
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 N_max,
        (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) -
          ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              quadSublatWeight z (M₀ * n) *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z))) =
      E_tail + E_well + E_skew + E_ser := by
    dsimp only [E_tail, E_well, E_skew, E_ser]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1
    rw [discHypTerm_eq_sum_zNsq_moebius_xSublat B hX_ge1 hZ_ge1 hm1, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsplit_dv :
        (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                (E₀ n) (c_inv n) (S_cut n) z dv.2) =
        (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ Finset.Ioc (L_sub B) X_hi,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                (E₀ n) (c_inv n) (S_cut n) z dv.2) +
        ((∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
              (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)) +
         (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ (Finset.Icc 1 (L_sub B)).filter
              (fun ℓ_x => ¬ isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x)),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)) +
         (∑ dv ∈ (quadSublats z (M₀ * n)).toFinset,
          ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            ((ArithmeticFunction.moebius ℓ_x : ℝ) /
              ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
              xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun dv _ => ?_
      have hunion : Finset.Icc 1 X_hi = Finset.Icc 1 (L_sub B) ∪ Finset.Ioc (L_sub B) X_hi := by
        ext ℓ_x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (L_sub B)) (Finset.Ioc (L_sub B) X_hi) := by
        rw [Finset.disjoint_left]; intro ℓ_x h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hunion, Finset.sum_union hdisj,
          Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (L_sub B))
            (fun ℓ_x => isWellXBasis B X_lo ℓ_x dv.2 (dv.1 / Nat.gcd dv.1 ℓ_x))]
      have hhead :
          (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                  (E₀ n) (c_inv n) (S_cut n) z dv.2 -
                (1 / ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z)) +
          (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            ((ArithmeticFunction.moebius ℓ_x : ℝ) /
              ((((dv.1 / Nat.gcd dv.1 ℓ_x : ℕ) : ℝ) * ((ℓ_x : ℝ) ^ 2)))) *
              xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) =
          ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              xSublatZSlice B X_lo X_hi (dv.1 / Nat.gcd dv.1 ℓ_x) ℓ_x
                (E₀ n) (c_inv n) (S_cut n) z dv.2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ℓ_x _ => by ring
      linarith only [hhead]
    rw [hsplit_dv]; simp only [Finset.sum_add_distrib]; ring
  have h1 := abs_regime2_x_moebius_tail_le (N_max := N_max) hB hX_cut hX_hi hX_B hZ_cut hZ_hi hZ_B hM₀ E₀ c_inv S_cut
  have h2 := abs_regime2_well_x_sublat_le hB hC_avg hX_cut hX_le hX_hi hZ_cut hZ_hi
    hM₀ hM₀_hi hN_max hE₀_nn hc_nn hS_nn hE_ge1 hQuadAvg
  have h3 := abs_regime2_skewed_x_sublat_le hB hX_cut hX_hi hX_B hZ_cut hZ_hi hZX
    hM₀ hM₀_hi hN_max E₀ c_inv S_cut
  have h4 := abs_regime2_x_series_tail_le hB hX_cut hX_hi hX_B hZ_cut hZ_hi hZ_B
    hM₀ hM₀_hi hN_max E₀ c_inv S_cut
  have h1_5 :
      ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 6) ≤
        ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (h10_nn 46) (pow_nonneg hC16_nn 3)) hB_pos.le) le_rfl
      (pow_pos hL_pos 5) (pow_le_pow_right₀ (by linarith only [hL]) (by omega))
  have h3_c3 :
      ((10 : ℝ) ^ 146 * divisorsPow16Const * B) / ((Real.log B) ^ 5) ≤
        ((10 : ℝ) ^ 146 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (by simpa using pow_le_pow_right₀ hC16 (by omega : 1 ≤ 3)) (h10_nn 146))
        hB_pos.le)
      (pow_nonneg hL_pos.le 5)
  have h4_5 :
      ((10 : ℝ) ^ 23 * divisorsPow16Const * B) / ((Real.log B) ^ 6) ≤
        ((10 : ℝ) ^ 23 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (h10_nn 23) (pow_nonneg hC16_nn 3)) hB_pos.le)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (by simpa using pow_le_pow_right₀ hC16 (by omega : 1 ≤ 3)) (h10_nn 23))
        hB_pos.le)
      (pow_pos hL_pos 5) (pow_le_pow_right₀ (by linarith only [hL]) (by omega))
  have hc147 : (10 : ℝ) ^ 46 + (10 : ℝ) ^ 146 + (10 : ℝ) ^ 23 ≤ (10 : ℝ) ^ 147 := by
    have hp46 : (10 : ℝ) ^ 46 ≤ (10 : ℝ) ^ 146 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp23 : (10 : ℝ) ^ 23 ≤ (10 : ℝ) ^ 146 := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (10 : ℝ) ^ 46 + (10 : ℝ) ^ 146 + (10 : ℝ) ^ 23
        ≤ (10 : ℝ) ^ 146 + (10 : ℝ) ^ 146 + (10 : ℝ) ^ 146 :=
          add_le_add (add_le_add hp46 le_rfl) hp23
      _ ≤ (10 : ℝ) ^ 1 * (10 : ℝ) ^ 146 := by
          let c146 := (10 : ℝ) ^ 146
          have hc_nn : 0 ≤ c146 := h10_nn 146
          change c146 + c146 + c146 ≤ (10 : ℝ) ^ 1 * c146
          linarith only [hc_nn]
      _ = (10 : ℝ) ^ 147 := pow_add_eq_r2 (by omega)
  rw [hdecomp]
  have htri : |E_tail + E_well + E_skew + E_ser| ≤ |E_tail| + |E_well| + |E_skew| + |E_ser| :=
    (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine htri.trans ?_
  have hsum4 := add_le_add (add_le_add (add_le_add (h1.trans h1_5) h2) (h3.trans h3_c3))
    (h4.trans h4_5)
  refine hsum4.trans ?_
  have hrearr :
      ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) +
        ((204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          (26000000 * C_avg * B) / ((Real.log B) ^ 5)) +
        ((10 : ℝ) ^ 146 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) +
        ((10 : ℝ) ^ 23 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) =
      (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        ((((10 : ℝ) ^ 46 + (10 : ℝ) ^ 146 + (10 : ℝ) ^ 23) * (divisorsPow16Const ^ 3) +
            26000000 * C_avg) * B) / ((Real.log B) ^ 5) := by
    let c46 := (10 : ℝ) ^ 46
    let c146 := (10 : ℝ) ^ 146
    let c23 := (10 : ℝ) ^ 23
    change (c46 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) +
        ((204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          (26000000 * C_avg * B) / ((Real.log B) ^ 5)) +
        (c146 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) +
        (c23 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 5) =
      (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        (((c46 + c146 + c23) * (divisorsPow16Const ^ 3) + 26000000 * C_avg) * B) /
          ((Real.log B) ^ 5)
    ring
  rw [hrearr]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (add_le_add
          (mul_le_mul_of_nonneg_right hc147 (pow_nonneg hC16_nn 3)) le_rfl)
        hB_pos.le)
      (pow_nonneg hL_pos.le 5))

end TruthMines.Results.FanoThreefold43Manin

end
