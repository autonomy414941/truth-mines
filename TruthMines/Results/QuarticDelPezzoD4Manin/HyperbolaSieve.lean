module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TruthMines.Results.QuarticDelPezzoD4Manin.FiberSieve

/-!
# Prime-Power Sub-Torsor Telescope and Local Dirichlet Cofactor Identity

This module establishes the prime-power local factorization linking the sieved sub-torsor weights
`torsorCoeff d n` from `FiberSieve.lean` to Peyre's `p`-adic densities `omegaAdic d p` and
normalized local Euler factors `localEulerFactor d p` (the global `σ = 19 / 20` Euler product
convergence and sequential convolution/Fubini asymptotic are proved in `AdicEulerProduct.lean` and
`ConvolutionAsymptotic.lean`):

1. **Exact prime-power telescope (`∑' k, torsorCoeff d (p ^ k) = omegaAdic d p`)**:
   Evaluates all prime-power sub-torsor fibers `(p^{e_g}, p^{e_{w_1}}, p^{e_{v_2}}, p^{e_{y_1}}, p^{e_{y_2}})`,
   proves non-negativity of `localExponentWeight` and `torsorCoeff`, and telescopes the local
   generating series at `s = 1` across every prime `p` (including `p = 2` and primes dividing
   `squarePart d`) to `omegaAdic d p`.
2. **Dirichlet cofactor `h_d = A_d * M_d⁻¹` and local Euler factor identity**:
   Convolves `A_d(n) := n · torsorCoeff d n` with the Dirichlet inverse `M_d⁻¹` (`afMInv d`, whose
   prime-power support has degree `16`: `afMInv d (p ^ j) = 0` for `j > 16`) of the main-term model
   `M_d = f₆ * f₂ * (f₁ * f₃) * (f₄ * f₅)` for `ζ(s)⁴ L(s, χ_{D_K})²` under weights
   `(w₁⁴, y₂², g² y₁², v₂³)`, and proves the prime-by-prime local factor identity
   `∑' k, afH d (p ^ k) / (p ^ k : ℝ) = localEulerFactor d p`.
-/

@[expose] public section

open Filter MeasureTheory Set Finset Real ArithmeticFunction
open scoped Topology ENNReal Classical ArithmeticFunction.Moebius ArithmeticFunction.omega

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Section 1: Non-Negativity and Prime-Power Telescope `∑' k, torsorCoeff d (p ^ k) = omegaAdic d p` -/

/-- Lifting a valid `y₃`-residue from `ZMod (p^{e_{v_2}} p^{2 e_{y_1}})` to
`ZMod (p · p^{e_{v_2}} p^{2 e_{y_1}})` produces at most `p` fibers. -/
lemma resCountY3_prime_le_mul_one (d : ℤ) {p : ℕ} (hp : p.Prime)
    (eg ev2 ey1 ey2 : ℕ) :
    resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) p ≤
      p * resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 := by
  set q₀ : ℕ := 1 * p ^ ev2 * (p ^ ey1) ^ 2
  set q₁ : ℕ := p * p ^ ev2 * (p ^ ey1) ^ 2
  have hp_pos : 0 < p := hp.pos
  have hq₀_pos : 0 < q₀ := by dsimp [q₀]; positivity
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hq₀_ne : q₀ ≠ 0 := hq₀_pos.ne'
  have hq₁_ne : q₁ ≠ 0 := hq₁_pos.ne'
  have hq₀_ne' : 1 * p ^ ev2 * (p ^ ey1) ^ 2 ≠ 0 := hq₀_ne
  have hq₁_ne' : p * p ^ ev2 * (p ^ ey1) ^ 2 ≠ 0 := hq₁_ne
  have hq₁_eq : q₁ = p * q₀ := by dsimp [q₀, q₁]; ring
  let _ : NeZero q₀ := ⟨hq₀_ne⟩
  let _ : NeZero q₁ := ⟨hq₁_ne⟩
  have hdvd : q₀ ∣ q₁ := ⟨p, by rw [hq₁_eq, mul_comm]⟩
  have hy_dvd : p ^ ey1 ∣ q₀ := ⟨p ^ ev2 * p ^ ey1, by dsimp [q₀]; ring⟩
  unfold resCountY3
  dsimp only
  simp only [hq₁_ne', hq₀_ne', ↓reduceDIte]
  set c : ℤ := dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2
  set S₀ : Finset (ZMod q₀) := (Finset.univ : Finset (ZMod q₀)).filter fun r : ZMod q₀ =>
    Nat.Coprime (p ^ ey1) r.val ∧ r ^ 2 = (c : ZMod q₀)
  set S₁ : Finset (ZMod q₁) := (Finset.univ : Finset (ZMod q₁)).filter fun r : ZMod q₁ =>
    Nat.Coprime (p ^ ey1) r.val ∧ r ^ 2 = (c : ZMod q₁)
  change S₁.card ≤ p * S₀.card
  let φ : ZMod q₁ →+* ZMod q₀ := ZMod.castHom hdvd (ZMod q₀)
  have hφ_val : ∀ r : ZMod q₁, (φ r).val = r.val % q₀ := by
    intro r
    have hc_eq : φ r = (r.val : ZMod q₀) := by
      dsimp [φ]
      exact ZMod.cast_eq_val r
    rw [hc_eq, ZMod.val_natCast]
  let f' : ZMod q₁ → ℕ × ZMod q₀ := fun r => (r.val / q₀, φ r)
  have hmaps : ∀ r ∈ S₁, f' r ∈ Finset.range p ×ˢ S₀ := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hcop, hsq⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hq₀_pos).mpr (by rw [← hq₁_eq]; exact ZMod.val_lt r)),
      ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hφ_val r]
      refine Nat.coprime_of_dvd' fun l _ hly hlr => ?_
      have hlq : l ∣ q₀ := dvd_trans hly hy_dvd
      have hldiv : l ∣ q₀ * (r.val / q₀) + r.val % q₀ :=
        dvd_add (dvd_mul_of_dvd_left hlq _) hlr
      rw [Nat.div_add_mod] at hldiv
      exact hcop ▸ Nat.dvd_gcd hly hldiv
    · have hm := congr_arg φ hsq
      simpa [map_pow, map_intCast] using hm
  have hinj : Set.InjOn f' (S₁ : Set (ZMod q₁)) := by
    intro r₁ _ r₂ _ heq
    dsimp [f'] at heq
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hdiv, hφeq⟩
    have hmod : r₁.val % q₀ = r₂.val % q₀ := by
      rw [← hφ_val r₁, ← hφ_val r₂, hφeq]
    have hval : r₁.val = r₂.val := by
      rw [← Nat.div_add_mod r₁.val q₀, ← Nat.div_add_mod r₂.val q₀, hdiv, hmod]
    exact ZMod.val_injective q₁ hval
  calc S₁.card ≤ (Finset.range p ×ˢ S₀).card := Finset.card_le_card_of_injOn f' hmaps hinj
    _ = p * S₀.card := by rw [Finset.card_product, Finset.card_range]

/-- Every local prime-power sub-torsor weight `localExponentWeight` is non-negative. -/
theorem localExponentWeight_nonneg (d : ℤ) {p : ℕ} (hp : p.Prime)
    (eg ew1 ev2 ey1 ey2 : ℕ) :
    0 ≤ localExponentWeight d p eg ew1 ev2 ey1 ey2 := by
  unfold localExponentWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have h1 : 0 ≤ 1 / ((p : ℝ) ^ (ew1 + ev2 + ey1 + ey2)) := by positivity
  have h2 : 0 ≤ (if eg + ew1 + ev2 + ey1 = 0 then (1 : ℝ) else 1 - (p : ℝ)⁻¹) := by
    split_ifs
    · exact zero_le_one
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp_ge1)
  have h3 : 0 ≤ (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) -
      if ew1 + ev2 + ey2 = 0 then 0
      else (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) p : ℝ) / (p : ℝ) := by
    split_ifs
    · simp
    · refine sub_nonneg.mpr ((div_le_iff₀ hp_pos).mpr ?_)
      rw [mul_comm]
      exact_mod_cast resCountY3_prime_le_mul_one d hp eg ev2 ey1 ey2
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- `torsorCoeff d n` vanishes at `n = 0`. -/
lemma torsorCoeff_zero (d : ℤ) : torsorCoeff d 0 = 0 := by
  unfold torsorCoeff outerDivisorTuples
  simp

/-- `torsorCoeff d n ≥ 0` for all `d : ℤ` and `n : ℕ`. -/
theorem torsorCoeff_nonneg (d : ℤ) (n : ℕ) : 0 ≤ torsorCoeff d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · rw [torsorCoeff_zero]
    · by_cases hn1 : n = 1
      · subst hn1; rw [torsorCoeff_one]; exact zero_le_one
      · set p : ℕ := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        obtain ⟨k, n₀, hpn₀, hn_eq⟩ :=
          Nat.exists_eq_pow_mul_and_not_dvd hn_pos.ne' p hp.ne_one
        have hk_pos : 1 ≤ k := by
          refine Nat.pos_of_ne_zero fun hk0 => ?_
          rw [hk0, pow_zero, one_mul] at hn_eq
          exact hpn₀ (hn_eq ▸ Nat.minFac_dvd n)
        have hn₀_pos : 1 ≤ n₀ :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; omega
        have hn₀_lt : n₀ < n := by
          rw [hn_eq]
          calc n₀ = 1 * n₀ := (one_mul n₀).symm
            _ < p ^ k * n₀ :=
              Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega : k ≠ 0)) hn₀_pos
        have hcop : Nat.Coprime (p ^ k) n₀ :=
          (hp.coprime_iff_not_dvd.mpr hpn₀).pow_left k
        rw [hn_eq, torsorCoeff_mul_of_coprime d hcop]
        refine mul_nonneg ?_ (ih n₀ hn₀_lt)
        obtain ⟨r, m, hpm, hsp⟩ :=
          Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp (squarePart_pos d)) p hp.ne_one
        rw [torsorCoeff_prime_pow_eq d hp hpm hsp k]
        exact Finset.sum_nonneg fun e _ =>
          localExponentWeight_nonneg d hp e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

lemma d_eq_mul_dEff_prime_pow (d : ℤ) {p r m : ℕ}
    (hsp : squarePart d = p ^ r * m) :
    d = ((p : ℤ) ^ (2 * r)) * dEff d (p ^ r) := by
  have hsq_dvd : ((squarePart d : ℤ) ^ 2) ∣ d := sq_squarePart_dvd d
  have hpr_dvd : (((p ^ r : ℕ) : ℤ) ^ 2) ∣ d := by
    refine dvd_trans ?_ hsq_dvd
    rw [hsp]
    push_cast
    exact ⟨(m : ℤ) ^ 2, by ring⟩
  unfold dEff
  have hpow : (((p ^ r : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ (2 * r) := by
    push_cast; rw [← pow_mul, mul_comm]
  rw [← hpow]
  exact (Int.mul_ediv_cancel' hpr_dvd).symm

lemma dEff_prime_pow_ne_zero {d : ℤ} (hd : d ≠ 0) {p r m : ℕ}
    (hsp : squarePart d = p ^ r * m) :
    dEff d (p ^ r) ≠ 0 := by
  intro h0
  have heq := d_eq_mul_dEff_prime_pow d hsp
  rw [h0, mul_zero] at heq
  exact hd heq

lemma dEff_prime_pow_of_le (d : ℤ) {p r m : ℕ} (hp : p.Prime)
    (hsp : squarePart d = p ^ r * m) {eg : ℕ} (heg : eg ≤ r) :
    dEff d (p ^ eg) = ((p : ℤ) ^ (2 * (r - eg))) * dEff d (p ^ r) := by
  have hd_eq := d_eq_mul_dEff_prime_pow d hsp
  have hsplit : (p : ℤ) ^ (2 * r) =
      (((p ^ eg : ℕ) : ℤ) ^ 2) * ((p : ℤ) ^ (2 * (r - eg))) := by
    push_cast
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hne : (((p ^ eg : ℕ) : ℤ) ^ 2) ≠ 0 := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    push_cast; positivity
  unfold dEff
  conv_lhs => rw [hd_eq, hsplit, mul_assoc]
  exact Int.mul_ediv_cancel_left _ hne

/-- Maximality of `squarePart d = p ^ r * m` (`¬ p ∣ m`) implies `¬ (p² ∣ dEff d (p^r))`. -/
lemma not_sq_dvd_dEff_prime_pow {d : ℤ} (hd : d ≠ 0) {p r m : ℕ} (hp : p.Prime)
    (hpm : ¬ (p ∣ m)) (hsp : squarePart d = p ^ r * m) :
    ¬ ((p : ℤ) ^ 2 ∣ dEff d (p ^ r)) := by
  intro hpdvd
  have hm_pos : 1 ≤ m := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hpos := squarePart_pos d
    rw [hsp, h0, mul_zero] at hpos; omega
  have hd_eq := d_eq_mul_dEff_prime_pow d hsp
  have hpr_ne : (p : ℤ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hm_dvd : ((m : ℤ) ^ 2) ∣ dEff d (p ^ r) := by
    rcases sq_squarePart_dvd d with ⟨k, hk⟩
    rw [hsp] at hk
    have hk' : ((p : ℤ) ^ (2 * r)) * dEff d (p ^ r) =
        ((p : ℤ) ^ (2 * r)) * (((m : ℤ) ^ 2) * k) := by
      rw [← hd_eq, hk]
      push_cast
      rw [mul_pow, ← pow_mul, show r * 2 = 2 * r by ring, mul_assoc]
    exact ⟨k, mul_left_cancel₀ hpr_ne hk'⟩
  have hp_nat : p ^ 2 ∣ (dEff d (p ^ r)).natAbs := by
    have : (((p ^ 2 : ℕ) : ℤ)) ∣ dEff d (p ^ r) := by simpa using hpdvd
    exact Int.ofNat_dvd_left.mp this
  have hm_nat : m ^ 2 ∣ (dEff d (p ^ r)).natAbs := by
    have : (((m ^ 2 : ℕ) : ℤ)) ∣ dEff d (p ^ r) := by simpa using hm_dvd
    exact Int.ofNat_dvd_left.mp this
  have hcop : Nat.Coprime (p ^ 2) (m ^ 2) := (hp.coprime_iff_not_dvd.mpr hpm).pow 2 2
  have hpm_nat : p ^ 2 * m ^ 2 ∣ (dEff d (p ^ r)).natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd hp_nat hm_nat
  have hpm_int : (((p * m : ℕ) : ℤ) ^ 2) ∣ dEff d (p ^ r) := by
    have h1 : (((p ^ 2 * m ^ 2 : ℕ) : ℤ)) ∣ dEff d (p ^ r) := Int.ofNat_dvd_left.mpr hpm_nat
    simpa [mul_pow] using h1
  have hbig_dvd : (((p ^ (r + 1) * m : ℕ) : ℤ) ^ 2) ∣ d := by
    rcases hpm_int with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hd_eq, hk]
    push_cast
    rw [pow_succ, pow_mul]
    ring
  have hbig_pos : 1 ≤ p ^ (r + 1) * m := Nat.mul_pos (pow_pos hp.pos _) hm_pos
  have hle := le_squarePart_of_sq_dvd hd hbig_pos hbig_dvd
  rw [hsp, pow_succ', mul_assoc] at hle
  have hlt : p ^ r * m < p * (p ^ r * m) :=
    lt_mul_of_one_lt_left (Nat.mul_pos (pow_pos hp.pos _) hm_pos) hp.one_lt
  exact absurd hle (not_le_of_gt hlt)

private lemma prime_pow_dvd_sq_iff {p : ℕ} (hp : p.Prime) (b z : ℕ) :
    p ^ b ∣ z ^ 2 ↔ p ^ ((b + 1) / 2) ∣ z := by
  constructor
  · intro hdvd
    by_cases hz : z = 0
    · subst hz; simp
    · obtain ⟨e, z₀, hpz₀, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p hp.ne_one
      have hsq : (p ^ e * z₀) ^ 2 = p ^ (2 * e) * z₀ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm e 2]
      rw [hsq] at hdvd
      have hcop : Nat.Coprime (p ^ b) (z₀ ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr hpz₀).pow_left b).pow_right 2
      have hpb : p ^ b ∣ p ^ (2 * e) := hcop.dvd_of_dvd_mul_right hdvd
      have hle : b ≤ 2 * e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpb
      exact dvd_trans (pow_dvd_pow p (by omega : (b + 1) / 2 ≤ e)) (dvd_mul_right _ _)
  · rintro ⟨t, rfl⟩
    have hsq : (p ^ ((b + 1) / 2) * t) ^ 2 = p ^ (2 * ((b + 1) / 2)) * t ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm _ 2]
    rw [hsq]
    exact dvd_trans (pow_dvd_pow p (by omega : b ≤ 2 * ((b + 1) / 2))) (dvd_mul_right _ _)

/-- Whenever `p^b ∣ c`, the solutions to `z² ≡ c (mod p^b)` are the multiples of `p^{⌈b / 2⌉}`,
giving `quadRootCount c (p ^ b) = p ^ (b / 2)`. -/
lemma quadRootCount_of_dvd_prime_pow {p : ℕ} (hp : p.Prime) {c : ℤ} {b : ℕ}
    (hc : ((p ^ b : ℕ) : ℤ) ∣ c) :
    quadRootCount c (p ^ b) = p ^ (b / 2) := by
  unfold quadRootCount
  set a₁ : ℕ := (b + 1) / 2
  set a₂ : ℕ := b / 2
  have hab : a₁ + a₂ = b := by dsimp [a₁, a₂]; omega
  have hpow_eq : p ^ a₁ * p ^ a₂ = p ^ b := by rw [← pow_add, hab]
  have ha₁_pos : 0 < p ^ a₁ := pow_pos hp.pos a₁
  have hcond : ∀ z : ℕ, (((z : ℤ) ^ 2 - c) % ((p ^ b : ℕ) : ℤ)) = 0 ↔ p ^ a₁ ∣ z := by
    intro z
    rw [← Int.dvd_iff_emod_eq_zero]
    have hd_iff : ((p ^ b : ℕ) : ℤ) ∣ ((z : ℤ) ^ 2 - c) ↔ ((p ^ b : ℕ) : ℤ) ∣ (z : ℤ) ^ 2 :=
      ⟨fun h => by simpa using dvd_add h hc, fun h => dvd_sub h hc⟩
    rw [hd_iff]
    have hnat : ((p ^ b : ℕ) : ℤ) ∣ (z : ℤ) ^ 2 ↔ p ^ b ∣ z ^ 2 := by
      exact_mod_cast Iff.rfl
    rw [hnat]
    exact prime_pow_dvd_sq_iff hp b z
  rw [← Finset.card_range (p ^ a₂)]
  refine (Finset.card_bij (fun t _ => p ^ a₁ * t) ?_ ?_ ?_).symm
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_range, hcond]
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [← hpow_eq]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ht) ha₁_pos
  · intro t₁ _ t₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left ha₁_pos heq
  · intro z hz
    rw [Finset.mem_filter, Finset.mem_range, hcond] at hz
    rcases hz with ⟨hz_lt, t, rfl⟩
    refine ⟨t, Finset.mem_range.mpr ?_, rfl⟩
    rw [← hpow_eq] at hz_lt
    exact (Nat.mul_lt_mul_left ha₁_pos).mp hz_lt

/-- Exact prime-square scaling law `N_{p^{2r} c}(p^{2r + a}) = p^r · N_c(p^a)` for all `c : ℤ` and
`r, a : ℕ`. -/
lemma quadRootCount_mul_prime_sq_pow {p : ℕ} (hp : p.Prime) (c : ℤ) (r a : ℕ) :
    quadRootCount (((p : ℤ) ^ (2 * r)) * c) (p ^ (2 * r + a)) =
      p ^ r * quadRootCount c (p ^ a) := by
  unfold quadRootCount
  rw [← Finset.card_range (p ^ r), ← Finset.card_product]
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have hpr_int_ne : (p : ℤ) ^ (2 * r) ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  refine (Finset.card_bij (fun qu : ℕ × ℕ => fun _ => p ^ r * (p ^ a * qu.1 + qu.2)) ?_ ?_ ?_).symm
  · rintro ⟨q, u⟩ hqu
    rcases Finset.mem_product.mp hqu with ⟨hq, hu⟩
    have hq_lt : q < p ^ r := Finset.mem_range.mp hq
    rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_mod⟩
    have hu_lt : u < p ^ a := Finset.mem_range.mp hu_r
    have hw_lt : p ^ a * q + u < p ^ (r + a) := by
      calc p ^ a * q + u < p ^ a * q + p ^ a := Nat.add_lt_add_left hu_lt _
        _ = p ^ a * (q + 1) := by ring
        _ ≤ p ^ a * p ^ r := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hq_lt)
        _ = p ^ (r + a) := by rw [← pow_add, add_comm]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc p ^ r * (p ^ a * q + u) < p ^ r * p ^ (r + a) :=
            Nat.mul_lt_mul_of_pos_left hw_lt hpr_pos
        _ = p ^ (2 * r + a) := by rw [← pow_add]; congr 1; omega
    · apply Int.emod_eq_zero_of_dvd
      have hu_dvd : ((p ^ a : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - c) := Int.dvd_of_emod_eq_zero hu_mod
      set w : ℕ := p ^ a * q + u
      have hw_cast : (w : ℤ) = ((p ^ a : ℕ) : ℤ) * (q : ℤ) + (u : ℤ) := by
        exact_mod_cast (rfl : w = p ^ a * q + u)
      have hw_sub : ((p ^ a : ℕ) : ℤ) ∣ ((w : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
        refine ⟨(q : ℤ) * (((p ^ a : ℕ) : ℤ) * (q : ℤ) + 2 * (u : ℤ)), ?_⟩
        rw [hw_cast]; ring
      have hw_dvd : ((p ^ a : ℕ) : ℤ) ∣ ((w : ℤ) ^ 2 - c) := by
        simpa using dvd_add hw_sub hu_dvd
      have hz_eq : (((p ^ r * w : ℕ) : ℤ) ^ 2 - ((p : ℤ) ^ (2 * r)) * c) =
          ((p : ℤ) ^ (2 * r)) * ((w : ℤ) ^ 2 - c) := by
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm r 2]
        ring
      have hmod_eq : ((p ^ (2 * r + a) : ℕ) : ℤ) = ((p : ℤ) ^ (2 * r)) * ((p ^ a : ℕ) : ℤ) := by
        push_cast; rw [pow_add]
      change ((p ^ (2 * r + a) : ℕ) : ℤ) ∣ (((p ^ r * w : ℕ) : ℤ) ^ 2 - ((p : ℤ) ^ (2 * r)) * c)
      rw [hz_eq, hmod_eq]
      exact mul_dvd_mul_left _ hw_dvd
  · rintro ⟨q₁, u₁⟩ h₁ ⟨q₂, u₂⟩ h₂ heq
    dsimp at heq
    have hu₁_lt : u₁ < p ^ a :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
    have hu₂_lt : u₂ < p ^ a :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1
    have hw_eq : p ^ a * q₁ + u₁ = p ^ a * q₂ + u₂ :=
      Nat.eq_of_mul_eq_mul_left hpr_pos heq
    have hu_eq : u₁ = u₂ := by
      have hm := congr_arg (· % p ^ a) hw_eq
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hu₁_lt, Nat.mod_eq_of_lt hu₂_lt] using hm
    subst hu_eq
    have hq_eq : q₁ = q₂ :=
      Nat.eq_of_mul_eq_mul_left hpa_pos (Nat.add_right_cancel hw_eq)
    subst hq_eq; rfl
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_r, hz_mod⟩
    have hz_lt : z < p ^ (2 * r + a) := Finset.mem_range.mp hz_r
    have hz_dvd : ((p ^ (2 * r + a) : ℕ) : ℤ) ∣ ((z : ℤ) ^ 2 - ((p : ℤ) ^ (2 * r)) * c) :=
      Int.dvd_of_emod_eq_zero hz_mod
    have hp2r_mod : ((p ^ (2 * r) : ℕ) : ℤ) ∣ ((p ^ (2 * r + a) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_add_right _ _))
    have hp2r_c : ((p ^ (2 * r) : ℕ) : ℤ) ∣ ((p : ℤ) ^ (2 * r)) * c := by
      push_cast; exact dvd_mul_right _ _
    have hp2r_z2 : p ^ (2 * r) ∣ z ^ 2 := by
      have hint : ((p ^ (2 * r) : ℕ) : ℤ) ∣ (z : ℤ) ^ 2 := by
        simpa using dvd_add (dvd_trans hp2r_mod hz_dvd) hp2r_c
      exact_mod_cast hint
    have hpr_z : p ^ r ∣ z := by
      have h1 := (prime_pow_dvd_sq_iff hp (2 * r) z).mp hp2r_z2
      rwa [show (2 * r + 1) / 2 = r by omega] at h1
    rcases hpr_z with ⟨w, rfl⟩
    have hw_lt : w < p ^ a * p ^ r := by
      have h1 : p ^ r * w < p ^ r * (p ^ a * p ^ r) := by
        calc p ^ r * w < p ^ (2 * r + a) := hz_lt
          _ = p ^ r * (p ^ a * p ^ r) := by rw [← pow_add, ← pow_add]; congr 1; omega
      exact (Nat.mul_lt_mul_left hpr_pos).mp h1
    set q : ℕ := w / p ^ a
    set u : ℕ := w % p ^ a
    have hqu_eq : p ^ a * q + u = w := Nat.div_add_mod w (p ^ a)
    have hq_lt : q < p ^ r := (Nat.div_lt_iff_lt_mul hpa_pos).mpr (by rwa [mul_comm])
    have hu_lt : u < p ^ a := Nat.mod_lt w hpa_pos
    have hw_dvd : ((p ^ a : ℕ) : ℤ) ∣ ((w : ℤ) ^ 2 - c) := by
      have hz_eq : (((p ^ r * w : ℕ) : ℤ) ^ 2 - ((p : ℤ) ^ (2 * r)) * c) =
          ((p : ℤ) ^ (2 * r)) * ((w : ℤ) ^ 2 - c) := by
        push_cast; rw [mul_pow, ← pow_mul, mul_comm r 2]; ring
      have hmod_eq : ((p ^ (2 * r + a) : ℕ) : ℤ) = ((p : ℤ) ^ (2 * r)) * ((p ^ a : ℕ) : ℤ) := by
        push_cast; rw [pow_add]
      rw [hz_eq, hmod_eq] at hz_dvd
      exact (mul_dvd_mul_iff_left hpr_int_ne).mp hz_dvd
    have hw_sub : ((p ^ a : ℕ) : ℤ) ∣ ((w : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      refine ⟨(q : ℤ) * ((p ^ a : ℕ) * (q : ℤ) + 2 * (u : ℤ)), ?_⟩
      rw [← hqu_eq]; push_cast; ring
    have hu_dvd : ((p ^ a : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - c) := by
      simpa using dvd_sub hw_dvd hw_sub
    refine ⟨(q, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, Int.emod_eq_zero_of_dvd hu_dvd⟩⟩, ?_⟩
    dsimp; rw [hqu_eq]

lemma resCountY3_eq_zero_of_ey1_pos_of_sq_dvd {d : ℤ} {p : ℕ} (hp : p.Prime)
    {eg ev2 ey1 ey2 δ : ℕ} (hey1 : 1 ≤ ey1)
    (hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2) :
    resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) (p ^ δ) = 0 := by
  set q : ℕ := p ^ δ * p ^ ev2 * (p ^ ey1) ^ 2
  have hq_eq : q = p ^ (δ + ev2 + 2 * ey1) := by
    dsimp [q]; rw [← pow_mul, mul_comm ey1 2, ← pow_add, ← pow_add]
  have hq_ne : q ≠ 0 := by rw [hq_eq]; exact pow_ne_zero _ hp.ne_zero
  have hq_ne' : p ^ δ * p ^ ev2 * (p ^ ey1) ^ 2 ≠ 0 := hq_ne
  let _ : NeZero q := ⟨hq_ne⟩
  unfold resCountY3
  dsimp only
  simp only [hq_ne', ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  rintro ⟨hcop, hr_sq⟩
  have hdvd_q : (q : ℤ) ∣ ((r.val : ℤ) ^ 2 - dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2) := by
    change ((p ^ δ * p ^ ev2 * (p ^ ey1) ^ 2 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, hr_sq]
    push_cast; ring
  have hp2_q : (p : ℤ) ^ 2 ∣ (q : ℤ) := by
    have hnat : p ^ 2 ∣ q := by
      rw [hq_eq]
      exact pow_dvd_pow p (by omega : 2 ≤ δ + ev2 + 2 * ey1)
    exact_mod_cast hnat
  have hp2_r2 : p ^ 2 ∣ r.val ^ 2 := by
    have hint : (p : ℤ) ^ 2 ∣ (r.val : ℤ) ^ 2 := by
      simpa using dvd_add (dvd_trans hp2_q hdvd_q) hsq
    exact_mod_cast hint
  have hp_r : p ∣ r.val := by
    simpa using (prime_pow_dvd_sq_iff hp 2 r.val).mp hp2_r2
  have hp_y1 : p ∣ p ^ ey1 := dvd_pow_self p (by omega : ey1 ≠ 0)
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hp_y1 hp_r))

lemma resCountY3_eq_quadRootCount_of_ey1_pos {d : ℤ} {p r : ℕ} (hp : p.Prime)
    (hnsq : ¬ ((p : ℤ) ^ 2 ∣ dEff d (p ^ r)))
    {ev2 ey1 δ : ℕ} (hey1 : 1 ≤ ey1) :
    resCountY3 d (p ^ r) (p ^ ev2) (p ^ ey1) 1 (p ^ δ) =
      quadRootCount (dEff d (p ^ r)) (p ^ (δ + ev2 + 2 * ey1)) := by
  set q : ℕ := p ^ δ * p ^ ev2 * (p ^ ey1) ^ 2
  have hq_eq : q = p ^ (δ + ev2 + 2 * ey1) := by
    dsimp [q]; rw [← pow_mul, mul_comm ey1 2, ← pow_add, ← pow_add]
  have hq_ne : q ≠ 0 := by rw [hq_eq]; exact pow_ne_zero _ hp.ne_zero
  have hq_ne' : p ^ δ * p ^ ev2 * (p ^ ey1) ^ 2 ≠ 0 := hq_ne
  let _ : NeZero q := ⟨hq_ne⟩
  rw [← hq_eq, quadRootCount_eq_card_zmod (dEff d (p ^ r)) q]
  unfold resCountY3
  dsimp only
  simp only [hq_ne', ↓reduceDIte, Nat.cast_one, one_pow, mul_one]
  refine Finset.card_bij (fun z _ => z) ?_ (fun _ _ _ _ h => h) ?_
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.2⟩
  · intro z hz
    have hz_sq : z ^ 2 = ((dEff d (p ^ r) : ℤ) : ZMod q) :=
      (Finset.mem_filter.mp hz).2
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, hz_sq⟩, rfl⟩
    refine (hp.coprime_iff_not_dvd.mpr fun hpz => hnsq ?_).pow_left ey1
    have hdvd_pa : (q : ℤ) ∣ ((z.val : ℤ) ^ 2 - dEff d (p ^ r)) := by
      change ((p ^ δ * p ^ ev2 * (p ^ ey1) ^ 2 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        ZMod.natCast_zmod_val, hz_sq, sub_self]
    have hp2_pa : (p : ℤ) ^ 2 ∣ (q : ℤ) := by
      have hnat : p ^ 2 ∣ q := by
        rw [hq_eq]; exact pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    have hp2_z2 : (p : ℤ) ^ 2 ∣ (z.val : ℤ) ^ 2 := by
      rcases hpz with ⟨t, ht⟩
      refine ⟨(t : ℤ) ^ 2, ?_⟩
      rw [ht]; push_cast; ring
    have := dvd_sub hp2_z2 (dvd_trans hp2_pa hdvd_pa)
    simpa using this

lemma resCountY3_of_ey1_zero (d : ℤ) {p : ℕ} (hp : p.Prime)
    (g y₂ ev2 δ : ℕ) :
    resCountY3 d g (p ^ ev2) 1 y₂ (p ^ δ) =
      quadRootCount (dEff d g * (y₂ : ℤ) ^ 2) (p ^ (δ + ev2)) := by
  set q : ℕ := p ^ δ * p ^ ev2 * 1 ^ 2
  have hq_eq : q = p ^ (δ + ev2) := by
    dsimp [q]; rw [mul_one, ← pow_add]
  have hq_ne : q ≠ 0 := by rw [hq_eq]; exact pow_ne_zero _ hp.ne_zero
  have hq_ne' : p ^ δ * p ^ ev2 * 1 ^ 2 ≠ 0 := hq_ne
  let _ : NeZero q := ⟨hq_ne⟩
  rw [← hq_eq, quadRootCount_eq_card_zmod _ q]
  unfold resCountY3
  dsimp only
  simp only [hq_ne', ↓reduceDIte]
  refine Finset.card_bij (fun z _ => z) ?_ (fun _ _ _ _ h => h) ?_
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.2⟩
  · intro z hz
    exact ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, Nat.coprime_one_left z.val, (Finset.mem_filter.mp hz).2⟩, rfl⟩

private lemma geom_range_mul_one_sub (q : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), q ^ j) * (1 - q) = 1 - q ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma geom_Icc_mul_one_sub (q : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, q ^ j) * (1 - q) = q - q ^ (K + 1) := by
  have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h1 := geom_range_mul_one_sub q K
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, add_mul, one_mul] at h1
  linarith

private lemma sum_range_pair_nat (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) =
      ∑ k ∈ Finset.range (2 * M), f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = 2 * M + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma hasSum_pair_of_nonneg {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf : Summable f) :
    HasSum (fun j : ℕ => f (2 * j) + f (2 * j + 1)) (∑' k : ℕ, f k) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun j => add_nonneg (hf_nn _) (hf_nn _)) _ |>.mpr ?_
  have heq : (fun M : ℕ => ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1))) =
      (fun N : ℕ => ∑ k ∈ Finset.range N, f k) ∘ (fun M : ℕ => 2 * M) := by
    funext M; exact sum_range_pair_nat f M
  rw [heq]
  have hmul : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩
  exact hf.hasSum.tendsto_sum_nat.comp hmul

private lemma omegaAdic_eq_paired {d : ℤ} (hd : d ≠ 0) {p r m : ℕ} (hp : p.Prime)
    (hsp : squarePart d = p ^ r * m) :
    let q : ℝ := (p : ℝ)⁻¹
    let d_r : ℤ := dEff d (p ^ r)
    let tailTerm : ℕ → ℝ := fun t =>
      q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
        q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)
    Summable tailTerm ∧
      omegaAdic d p =
        1 + 2 * q + q ^ 2 + (r : ℝ) * (1 - q ^ 2) +
          (1 - q) * q * (quadRootCount d_r p : ℝ) +
          (1 - q) * q * (quadRootCount d_r (p ^ 2) : ℝ) +
          (1 - q) * ∑' t : ℕ, tailTerm t := by
  intro q d_r tailTerm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hd_eq := d_eq_mul_dEff_prime_pow d hsp
  let g : ℕ → ℝ := fun k =>
    (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2))
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; positivity
  have hg_sum : Summable g := summable_omegaAdic_series hd hp
  let gp : ℕ → ℝ := fun j => g (2 * j) + g (2 * j + 1)
  have hgp_has : HasSum gp (∑' k : ℕ, g k) := hasSum_pair_of_nonneg hg_nn hg_sum
  have hgp_sum : Summable gp := hgp_has.summable
  have hshift_sum : Summable (fun t : ℕ => gp (t + (r + 1))) :=
    (summable_nat_add_iff (r + 1)).mpr hgp_sum
  have hgp_lt_r : ∀ j < r, gp j = 1 + q := by
    intro j hj
    dsimp [gp, g]
    have hdvd1 : ((p ^ (2 * j + 1) : ℕ) : ℤ) ∣ d := by
      rw [hd_eq]
      refine dvd_trans ?_ (dvd_mul_right _ _)
      have hnat : p ^ (2 * j + 1) ∣ p ^ (2 * r) := pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    have hdvd2 : ((p ^ (2 * j + 2) : ℕ) : ℤ) ∣ d := by
      rw [hd_eq]
      refine dvd_trans ?_ (dvd_mul_right _ _)
      have hnat : p ^ (2 * j + 2) ∣ p ^ (2 * r) := pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    rw [quadRootCount_of_dvd_prime_pow hp hdvd1, quadRootCount_of_dvd_prime_pow hp hdvd2]
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : (2 * j + 2) / 2 = j + 1 := by omega
    have h3 : (2 * j + 1 + 2) / 2 = j + 1 := by omega
    rw [h1, h2, h3]
    push_cast
    dsimp [q]
    rw [pow_succ]
    field_simp [hp_ne, pow_ne_zero j hp_ne]
    ring
  have hgp_at_r : gp r = q * (quadRootCount d_r p : ℝ) + q * (quadRootCount d_r (p ^ 2) : ℝ) := by
    dsimp [gp, g]
    have hq1 : quadRootCount d (p ^ (2 * r + 1)) = p ^ r * quadRootCount d_r p := by
      conv_lhs => rw [hd_eq]
      simpa [pow_one] using quadRootCount_mul_prime_sq_pow hp d_r r 1
    have hq2 : quadRootCount d (p ^ (2 * r + 1 + 1)) = p ^ r * quadRootCount d_r (p ^ 2) := by
      conv_lhs => rw [hd_eq]
      simpa [show 2 * r + 1 + 1 = 2 * r + 2 by omega] using
        quadRootCount_mul_prime_sq_pow hp d_r r 2
    rw [hq1, hq2,
      show (2 * r + 2) / 2 = r + 1 by omega,
      show (2 * r + 1 + 2) / 2 = r + 1 by omega]
    push_cast
    dsimp [q]
    rw [pow_succ (p : ℝ) r]
    field_simp [hp_ne, pow_ne_zero r hp_ne]
  have hgp_tail : ∀ t : ℕ, gp (t + (r + 1)) = tailTerm t := by
    intro t
    dsimp [gp, g, tailTerm]
    have hq1 : quadRootCount d (p ^ (2 * (t + (r + 1)) + 1)) =
        p ^ r * quadRootCount d_r (p ^ (2 * (t + 1) + 1)) := by
      conv_lhs => rw [hd_eq]
      rw [show 2 * (t + (r + 1)) + 1 = 2 * r + (2 * (t + 1) + 1) by omega]
      exact quadRootCount_mul_prime_sq_pow hp d_r r (2 * (t + 1) + 1)
    have hq2 : quadRootCount d (p ^ (2 * (t + (r + 1)) + 1 + 1)) =
        p ^ r * quadRootCount d_r (p ^ (2 * (t + 1) + 2)) := by
      conv_lhs => rw [hd_eq]
      rw [show 2 * (t + (r + 1)) + 1 + 1 = 2 * r + (2 * (t + 1) + 2) by omega]
      exact quadRootCount_mul_prime_sq_pow hp d_r r (2 * (t + 1) + 2)
    rw [hq1, hq2,
      show (2 * (t + (r + 1)) + 2) / 2 = r + (t + 2) by omega,
      show (2 * (t + (r + 1)) + 1 + 2) / 2 = r + (t + 2) by omega]
    push_cast
    dsimp [q]
    rw [pow_add (p : ℝ) r (t + 2), inv_pow]
    field_simp [hp_ne, pow_ne_zero r hp_ne, pow_ne_zero (t + 2) hp_ne]
  have htail_sum : Summable tailTerm := hshift_sum.congr hgp_tail
  refine ⟨htail_sum, ?_⟩
  have hsplit := (hgp_sum.sum_add_tsum_nat_add (r + 1)).symm
  rw [hgp_has.tsum_eq, Finset.sum_range_succ,
    Finset.sum_congr rfl (fun j hj => hgp_lt_r j (Finset.mem_range.mp hj)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hgp_at_r,
    tsum_congr hgp_tail] at hsplit
  unfold omegaAdic
  change 1 + 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + (((p : ℝ) - 1) / (p : ℝ)) * (∑' k : ℕ, g k) = _
  rw [hsplit]
  have h1mq : ((p : ℝ) - 1) / (p : ℝ) = 1 - q := by
    dsimp [q]; field_simp [hp_ne]
  have h2p : 2 / (p : ℝ) = 2 * q := by dsimp [q]; ring
  have h1p2 : 1 / (p : ℝ) ^ 2 = q ^ 2 := by dsimp [q]; rw [inv_pow, one_div]
  rw [h1mq, h2p, h1p2]
  ring

private def validExpBox (r M : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (r + 1) ×ˢ
    (Finset.range M ×ˢ (Finset.range 2 ×ˢ (Finset.range M ×ˢ Finset.range M)))).filter
    fun e => e.1 < r → e.2.1 = 0

private def validExpBoxSum (d : ℤ) (p r M : ℕ) : ℝ :=
  ∑ e ∈ validExpBox r M, localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

private lemma validExpBoxSum_eval {d : ℤ} {p r m : ℕ} (hp : p.Prime)
    (hnsq : ¬ ((p : ℤ) ^ 2 ∣ dEff d (p ^ r)))
    (hsp : squarePart d = p ^ r * m) (K : ℕ) :
    let q : ℝ := (p : ℝ)⁻¹
    let d_r : ℤ := dEff d (p ^ r)
    validExpBoxSum d p r ((K + 1) + 1) =
      (if r = 0 then 0
        else (1 + q - q ^ ((K + 1) + 1)) +
          ((r - 1 : ℕ) : ℝ) * (1 - q) * (1 + q - q ^ ((K + 1) + 1))) +
      ((if r = 0 then 1 else 1 - q) * (1 + q - q ^ ((K + 1) + 1)) +
        (q - q ^ ((K + 1) + 1)) * (1 - q * (quadRootCount d_r p : ℝ)) +
        (q - q ^ ((K + 1) + 1)) ^ 2) +
      (q - q ^ ((K + 1) + 2)) *
        ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ)) +
      ((1 - q ^ ((K + 1) + 1)) *
          (q * (quadRootCount d_r (p ^ 2) : ℝ) -
            q ^ ((K + 1) + 1) * (quadRootCount d_r (p ^ (2 * (K + 1) + 2)) : ℝ)) +
        (1 - q) * ∑ t ∈ Finset.range (K + 1),
          (q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
            (1 - q ^ ((K + 1) + 1)) * q ^ (t + 2) *
              (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ))) := by
  intro q d_r
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hpow_q : ∀ a : ℕ, 1 / ((p : ℝ) ^ a) = q ^ a := fun a => by
    dsimp [q]; rw [inv_pow, one_div]
  have hw_ey1_pos_ey2_pos : ∀ eg ew1 ev2 ey1 ey2 : ℕ, 1 ≤ ey1 → 1 ≤ ey2 →
      localExponentWeight d p eg ew1 ev2 ey1 ey2 = 0 := by
    intro eg ew1 ev2 ey1 ey2 hey1 hey2
    have hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2 := by
      refine dvd_mul_of_dvd_right ?_ _
      have hnat : p ^ 2 ∣ (p ^ ey2) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    have h0_1 := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp hey1 (δ := 0) (ev2 := ev2) hsq
    have h0_p := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp hey1 (δ := 1) (ev2 := ev2) hsq
    unfold localExponentWeight
    simp only [pow_zero, pow_one] at h0_1 h0_p
    simp [h0_1, h0_p]
  have hw_lt_r_ey1_pos : ∀ eg ew1 ev2 ey1 ey2 : ℕ, eg < r → 1 ≤ ey1 →
      localExponentWeight d p eg ew1 ev2 ey1 ey2 = 0 := by
    intro eg ew1 ev2 ey1 ey2 heg hey1
    have hsq : (p : ℤ) ^ 2 ∣ dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2 := by
      refine dvd_mul_of_dvd_left ?_ _
      rw [dEff_prime_pow_of_le d hp hsp (le_of_lt heg)]
      refine dvd_mul_of_dvd_left ?_ _
      have hnat : p ^ 2 ∣ p ^ (2 * (r - eg)) := pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    have h0_1 := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp hey1 (δ := 0) (ev2 := ev2) hsq
    have h0_p := resCountY3_eq_zero_of_ey1_pos_of_sq_dvd hp hey1 (δ := 1) (ev2 := ev2) hsq
    unfold localExponentWeight
    simp only [pow_zero, pow_one] at h0_1 h0_p
    simp [h0_1, h0_p]
  have hw_ey1_zero_ev2_one_sq : ∀ eg ew1 ey2 : ℕ,
      (p : ℤ) ^ 2 ∣ dEff d (p ^ eg) * (p ^ ey2 : ℤ) ^ 2 →
      localExponentWeight d p eg ew1 1 0 ey2 = 0 := by
    intro eg ew1 ey2 hsq
    have h1 : resCountY3 d (p ^ eg) (p ^ 1) (p ^ 0) (p ^ ey2) 1 = 1 := by
      simp only [pow_zero]
      have hr := resCountY3_of_ey1_zero d hp (p ^ eg) (p ^ ey2) 1 0
      simp only [pow_zero, zero_add] at hr
      rw [hr, quadRootCount_of_dvd_prime_pow hp (b := 1)]
      · simp
      · refine dvd_trans ?_ hsq
        push_cast; exact pow_dvd_pow (p : ℤ) one_le_two
    have hp_c : resCountY3 d (p ^ eg) (p ^ 1) (p ^ 0) (p ^ ey2) p = p := by
      simp only [pow_zero, pow_one]
      have hr := resCountY3_of_ey1_zero d hp (p ^ eg) (p ^ ey2) 1 1
      simp only [pow_one] at hr
      rw [hr, quadRootCount_of_dvd_prime_pow hp (b := 2) (by simpa using hsq)]
      simp
    unfold localExponentWeight
    have hne : ew1 + 1 + ey2 ≠ 0 := by omega
    simp only [h1, hp_c, hne, ↓reduceIte, Nat.cast_one, div_self hp_ne, sub_self, mul_zero]
  set M' : ℕ := K + 1
  have hsum_M' : ∀ F : ℕ → ℝ,
      ∑ x ∈ Finset.range (M' + 1), F x = F 0 + ∑ x ∈ Finset.Icc 1 M', F x := by
    intro F
    have hrange : Finset.range (M' + 1) = insert 0 (Finset.Icc 1 M') := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
  have hsum_2 : ∀ F : ℕ → ℝ, ∑ x ∈ Finset.range 2, F x = F 0 + F 1 := by
    intro F
    have hr2 : Finset.range 2 = insert 0 {1} := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hr2, Finset.sum_insert (by simp), Finset.sum_singleton]
  have hqrc_p1 : ∀ ey2 : ℕ, 1 ≤ ey2 → ∀ g : ℕ,
      resCountY3 d g 1 1 (p ^ ey2) p = 1 := by
    intro ey2 hey2 g
    have h := resCountY3_of_ey1_zero d hp g (p ^ ey2) 0 1
    simp only [pow_zero, pow_one, add_zero] at h
    have hdvd : ((p ^ 1 : ℕ) : ℤ) ∣ dEff d g * (p ^ ey2 : ℤ) ^ 2 := by
      refine dvd_mul_of_dvd_right ?_ _
      have hnat : p ^ 1 ∣ (p ^ ey2) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow p (by omega)
      exact_mod_cast hnat
    have hq1 := quadRootCount_of_dvd_prime_pow hp hdvd
    simp only [pow_one, show 1 / 2 = 0 by rfl, pow_zero] at hq1
    exact h.trans hq1
  have hsplit_eg : validExpBoxSum d p r (M' + 1) =
      (∑ eg ∈ Finset.range r, ∑ ev2 ∈ Finset.range 2,
        ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p eg 0 ev2 ey1 ey2) +
      (∑ ew1 ∈ Finset.range (M' + 1), ∑ ev2 ∈ Finset.range 2,
        ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p r ew1 ev2 ey1 ey2) := by
    unfold validExpBoxSum validExpBox
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun eg heg => ?_
      have hlt : eg < r := Finset.mem_range.mp heg
      simp only [hlt, forall_true_left]
      rw [hsum_M']
      simp only [↓reduceIte]
      have hz : ∑ x ∈ Finset.Icc 1 M',
          ∑ x_1 ∈ Finset.range 2, ∑ x_2 ∈ Finset.range (M' + 1), ∑ x_3 ∈ Finset.range (M' + 1),
            (if x = 0 then localExponentWeight d p eg x x_1 x_2 x_3 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
        simp [hx0]
      rw [hz, add_zero]
    · simp
  have hpiece1 :
      (∑ eg ∈ Finset.range r, ∑ ev2 ∈ Finset.range 2,
        ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p eg 0 ev2 ey1 ey2) =
      if r = 0 then 0
      else (1 + q - q ^ (M' + 1)) + ((r - 1 : ℕ) : ℝ) * (1 - q) * (1 + q - q ^ (M' + 1)) := by
    have hper_eg : ∀ eg < r,
        (∑ ev2 ∈ Finset.range 2, ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p eg 0 ev2 ey1 ey2) =
        (if eg = 0 then 1 else 1 - q) * (1 + q - q ^ (M' + 1)) := by
      intro eg heg
      rw [hsum_2]
      have hev2_1 : ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p eg 0 1 ey1 ey2 = 0 := by
        rw [hsum_M']
        have h0 : ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p eg 0 1 0 ey2 = 0 := by
          refine Finset.sum_eq_zero fun ey2 _ => hw_ey1_zero_ev2_one_sq eg 0 ey2 ?_
          refine dvd_mul_of_dvd_left ?_ _
          rw [dEff_prime_pow_of_le d hp hsp (le_of_lt heg)]
          refine dvd_mul_of_dvd_left ?_ _
          have hnat : p ^ 2 ∣ p ^ (2 * (r - eg)) := pow_dvd_pow p (by omega)
          exact_mod_cast hnat
        have h1 : ∑ ey1 ∈ Finset.Icc 1 M', ∑ ey2 ∈ Finset.range (M' + 1),
            localExponentWeight d p eg 0 1 ey1 ey2 = 0 :=
          Finset.sum_eq_zero fun ey1 hey1 => Finset.sum_eq_zero fun ey2 _ =>
            hw_lt_r_ey1_pos eg 0 1 ey1 ey2 heg (Finset.mem_Icc.mp hey1).1
        rw [h0, h1, add_zero]
      rw [hev2_1, add_zero, hsum_M']
      have hey1_pos : ∑ ey1 ∈ Finset.Icc 1 M', ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p eg 0 0 ey1 ey2 = 0 :=
        Finset.sum_eq_zero fun ey1 hey1 => Finset.sum_eq_zero fun ey2 _ =>
          hw_lt_r_ey1_pos eg 0 0 ey1 ey2 heg (Finset.mem_Icc.mp hey1).1
      rw [hey1_pos, add_zero, hsum_M']
      have h00 : localExponentWeight d p eg 0 0 0 0 = (if eg = 0 then 1 else 1 - q) := by
        unfold localExponentWeight
        have hr0 : resCountY3 d (p ^ eg) 1 1 1 1 = 1 := by
          have h := resCountY3_of_ey1_zero d hp (p ^ eg) 1 0 0
          simpa [quadRootCount_one] using h
        simp [hr0, q]
      have hey2_pos : ∀ ey2 ∈ Finset.Icc 1 M',
          localExponentWeight d p eg 0 0 0 ey2 =
            (if eg = 0 then 1 else 1 - q) * (q ^ ey2 * (1 - q)) := by
        intro ey2 hey2
        have hey2_1 : 1 ≤ ey2 := (Finset.mem_Icc.mp hey2).1
        have hr1 : resCountY3 d (p ^ eg) 1 1 (p ^ ey2) 1 = 1 := by
          have h := resCountY3_of_ey1_zero d hp (p ^ eg) (p ^ ey2) 0 0
          simpa [quadRootCount_one] using h
        have hrp : resCountY3 d (p ^ eg) 1 1 (p ^ ey2) p = 1 :=
          hqrc_p1 ey2 hey2_1 (p ^ eg)
        unfold localExponentWeight
        simp only [pow_zero, add_zero, zero_add]
        rw [hpow_q ey2, hr1, hrp]
        have hne : ey2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.cast_one]
        dsimp [q]; rw [one_div]; ring
      rw [h00, Finset.sum_congr rfl hey2_pos, ← Finset.mul_sum]
      have hgeom : ∑ x ∈ Finset.Icc 1 M', q ^ x * (1 - q) = q - q ^ (M' + 1) := by
        rw [← Finset.sum_mul, geom_Icc_mul_one_sub]
      rw [hgeom]; ring
    rcases r with _ | r'
    · simp
    · have hsplit_r : Finset.range (r' + 1) = insert 0 (Finset.Icc 1 r') := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl (fun eg heg => hper_eg eg (Finset.mem_range.mp heg)),
        hsplit_r, Finset.sum_insert (by simp)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul, Nat.add_sub_cancel]
      have hrest : ∑ x ∈ Finset.Icc 1 r',
          (if x = 0 then (1 : ℝ) else 1 - q) * (1 + q - q ^ (M' + 1)) =
          (r' : ℝ) * (1 - q) * (1 + q - q ^ (M' + 1)) := by
        have hcongr : ∀ x ∈ Finset.Icc 1 r',
            (if x = 0 then (1 : ℝ) else 1 - q) * (1 + q - q ^ (M' + 1)) =
              (1 - q) * (1 + q - q ^ (M' + 1)) := fun x hx => by
          have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
          simp [hx0]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
      rw [hrest]
  have hpiece2_reorder :
      (∑ ew1 ∈ Finset.range (M' + 1), ∑ ev2 ∈ Finset.range 2,
        ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p r ew1 ev2 ey1 ey2) =
      (∑ ew1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p r ew1 0 0 ey2) +
      (∑ ew1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p r ew1 1 0 ey2) +
      (∑ ey1 ∈ Finset.Icc 1 M',
        ∑ ew1 ∈ Finset.range (M' + 1),
          (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 ey1 ey2 +
           ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 ey1 ey2)) := by
    have hper_ew1 : ∀ ew1 : ℕ,
        (∑ ev2 ∈ Finset.range 2, ∑ ey1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
          localExponentWeight d p r ew1 ev2 ey1 ey2) =
        (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 0 ey2) +
        (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 0 ey2) +
        ∑ ey1 ∈ Finset.Icc 1 M',
          (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 ey1 ey2 +
           ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 ey1 ey2) := by
      intro ew1
      rw [hsum_2,
        hsum_M' (fun ey1 => ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 ey1 ey2),
        hsum_M' (fun ey1 => ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 ey1 ey2),
        Finset.sum_add_distrib]
      ring
    simp_rw [hper_ew1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hpiece2a :
      (∑ ew1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
        localExponentWeight d p r ew1 0 0 ey2) =
      (if r = 0 then 1 else 1 - q) * (1 + q - q ^ (M' + 1)) +
        (q - q ^ (M' + 1)) * (1 - q * (quadRootCount d_r p : ℝ)) +
        (q - q ^ (M' + 1)) ^ 2 := by
    rw [hsum_M']
    have hew1_0 : ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r 0 0 0 ey2 =
        (if r = 0 then 1 else 1 - q) * (1 + q - q ^ (M' + 1)) := by
      rw [hsum_M']
      have h0 : localExponentWeight d p r 0 0 0 0 = (if r = 0 then 1 else 1 - q) := by
        unfold localExponentWeight
        have hr1 : resCountY3 d (p ^ r) 1 1 1 1 = 1 := by
          simpa [quadRootCount_one] using resCountY3_of_ey1_zero d hp (p ^ r) 1 0 0
        simp [hr1, q]
      have hpos : ∀ ey2 ∈ Finset.Icc 1 M',
          localExponentWeight d p r 0 0 0 ey2 =
            (if r = 0 then 1 else 1 - q) * (q ^ ey2 * (1 - q)) := by
        intro ey2 hey2
        have hey2_1 : 1 ≤ ey2 := (Finset.mem_Icc.mp hey2).1
        have hr1 : resCountY3 d (p ^ r) 1 1 (p ^ ey2) 1 = 1 := by
          simpa [quadRootCount_one] using resCountY3_of_ey1_zero d hp (p ^ r) (p ^ ey2) 0 0
        have hrp : resCountY3 d (p ^ r) 1 1 (p ^ ey2) p = 1 :=
          hqrc_p1 ey2 hey2_1 (p ^ r)
        unfold localExponentWeight
        simp only [pow_zero, add_zero, zero_add]
        rw [hpow_q ey2, hr1, hrp]
        have hne : ey2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.cast_one]
        dsimp [q]; rw [one_div]; ring
      rw [h0, Finset.sum_congr rfl hpos, ← Finset.mul_sum, ← Finset.sum_mul,
        geom_Icc_mul_one_sub]
      ring
    have hew1_pos : ∀ ew1 ∈ Finset.Icc 1 M',
        (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 0 ey2) =
          (q ^ ew1 * (1 - q)) * ((1 - q * (quadRootCount d_r p : ℝ)) + (q - q ^ (M' + 1))) := by
      intro ew1 hew1
      have hew1_1 : 1 ≤ ew1 := (Finset.mem_Icc.mp hew1).1
      rw [hsum_M']
      have hy2_0 : localExponentWeight d p r ew1 0 0 0 =
          (q ^ ew1 * (1 - q)) * (1 - q * (quadRootCount d_r p : ℝ)) := by
        have hr1 : resCountY3 d (p ^ r) 1 1 1 1 = 1 := by
          simpa [quadRootCount_one] using resCountY3_of_ey1_zero d hp (p ^ r) 1 0 0
        have hrp : resCountY3 d (p ^ r) 1 1 1 p = quadRootCount d_r p := by
          have h := resCountY3_of_ey1_zero d hp (p ^ r) 1 0 1
          simpa [d_r] using h
        unfold localExponentWeight
        simp only [pow_zero, add_zero]
        rw [hpow_q ew1, hr1, hrp]
        have hne1 : r + ew1 ≠ 0 := by omega
        have hne2 : ew1 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte, Nat.cast_one]
        dsimp [q]; rw [div_eq_mul_inv]; ring
      have hy2_pos : ∀ ey2 ∈ Finset.Icc 1 M',
          localExponentWeight d p r ew1 0 0 ey2 =
            (q ^ ew1 * (1 - q)) * (q ^ ey2 * (1 - q)) := by
        intro ey2 hey2
        have hey2_1 : 1 ≤ ey2 := (Finset.mem_Icc.mp hey2).1
        have hr1 : resCountY3 d (p ^ r) 1 1 (p ^ ey2) 1 = 1 := by
          simpa [quadRootCount_one] using resCountY3_of_ey1_zero d hp (p ^ r) (p ^ ey2) 0 0
        have hrp : resCountY3 d (p ^ r) 1 1 (p ^ ey2) p = 1 :=
          hqrc_p1 ey2 hey2_1 (p ^ r)
        unfold localExponentWeight
        simp only [pow_zero, add_zero]
        rw [hpow_q (ew1 + ey2), pow_add q ew1 ey2, hr1, hrp]
        have hne1 : r + ew1 ≠ 0 := by omega
        have hne2 : ew1 + ey2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte, Nat.cast_one]
        dsimp [q]; rw [one_div]; ring
      rw [hy2_0, Finset.sum_congr rfl hy2_pos, ← Finset.mul_sum, ← Finset.sum_mul,
        geom_Icc_mul_one_sub]
      ring
    rw [hew1_0, Finset.sum_congr rfl hew1_pos, ← Finset.sum_mul, ← Finset.sum_mul,
      geom_Icc_mul_one_sub]
    ring
  have hpiece2b :
      (∑ ew1 ∈ Finset.range (M' + 1), ∑ ey2 ∈ Finset.range (M' + 1),
        localExponentWeight d p r ew1 1 0 ey2) =
      (q - q ^ (M' + 2)) * ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ)) := by
    have hper_ew1 : ∀ ew1 ∈ Finset.range (M' + 1),
        (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 0 ey2) =
          (q ^ ew1 * (1 - q)) *
            (q * ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ))) := by
      intro ew1 _
      rw [hsum_M']
      have hy2_pos : ∑ ey2 ∈ Finset.Icc 1 M', localExponentWeight d p r ew1 1 0 ey2 = 0 := by
        refine Finset.sum_eq_zero fun ey2 hey2 => hw_ey1_zero_ev2_one_sq r ew1 ey2 ?_
        refine dvd_mul_of_dvd_right ?_ _
        have hnat : p ^ 2 ∣ (p ^ ey2) ^ 2 := by
          rw [← pow_mul]; exact pow_dvd_pow p (by have := (Finset.mem_Icc.mp hey2).1; omega)
        exact_mod_cast hnat
      rw [hy2_pos, add_zero]
      have hr1 : resCountY3 d (p ^ r) p 1 1 1 = quadRootCount d_r p := by
        have h := resCountY3_of_ey1_zero d hp (p ^ r) 1 1 0
        simpa [d_r] using h
      have hrp : resCountY3 d (p ^ r) p 1 1 p = quadRootCount d_r (p ^ 2) := by
        have h := resCountY3_of_ey1_zero d hp (p ^ r) 1 1 1
        simpa [d_r] using h
      unfold localExponentWeight
      simp only [pow_zero, pow_one, add_zero]
      rw [hpow_q (ew1 + 1), pow_succ q ew1, hr1, hrp]
      have hne1 : r + ew1 + 1 ≠ 0 := by omega
      have hne2 : ew1 + 1 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      dsimp [q]; rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl hper_ew1, ← Finset.sum_mul, ← Finset.sum_mul,
      geom_range_mul_one_sub]
    rw [pow_succ q (M' + 1)]
    ring
  have hpiece2c :
      (∑ ey1 ∈ Finset.Icc 1 M',
        ∑ ew1 ∈ Finset.range (M' + 1),
          (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 ey1 ey2 +
           ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 ey1 ey2)) =
      (1 - q ^ (M' + 1)) *
          (q * (quadRootCount d_r (p ^ 2) : ℝ) -
            q ^ (M' + 1) * (quadRootCount d_r (p ^ (2 * M' + 2)) : ℝ)) +
        (1 - q) * ∑ t ∈ Finset.range M',
          (q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
            (1 - q ^ (M' + 1)) * q ^ (t + 2) *
              (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)) := by
    have hper_ey1 : ∀ ey1 ∈ Finset.Icc 1 M',
        (∑ ew1 ∈ Finset.range (M' + 1),
          (∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 ey1 ey2 +
           ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 ey1 ey2)) =
        (1 - q ^ (M' + 1)) *
            (q ^ ey1 * (quadRootCount d_r (p ^ (2 * ey1)) : ℝ) -
              q ^ (ey1 + 1) * (quadRootCount d_r (p ^ (2 * (ey1 + 1))) : ℝ)) +
          (1 - q) *
            (q ^ (ey1 + 1) * (quadRootCount d_r (p ^ (2 * ey1 + 1)) : ℝ) +
              (1 - q ^ (M' + 1)) * q ^ (ey1 + 1) *
                (quadRootCount d_r (p ^ (2 * ey1 + 2)) : ℝ)) := by
      intro ey1 hey1
      have hey1_1 : 1 ≤ ey1 := (Finset.mem_Icc.mp hey1).1
      have hdrop_ey2 : ∀ ew1 ev2 : ℕ,
          ∑ ey2 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 ev2 ey1 ey2 =
            localExponentWeight d p r ew1 ev2 ey1 0 := by
        intro ew1 ev2
        rw [hsum_M']
        have hz : ∑ ey2 ∈ Finset.Icc 1 M', localExponentWeight d p r ew1 ev2 ey1 ey2 = 0 :=
          Finset.sum_eq_zero fun ey2 hey2 =>
            hw_ey1_pos_ey2_pos r ew1 ev2 ey1 ey2 hey1_1 (Finset.mem_Icc.mp hey2).1
        rw [hz, add_zero]
      simp_rw [hdrop_ey2]
      rw [Finset.sum_add_distrib]
      have hsum_ev0 :
          ∑ ew1 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 0 ey1 0 =
            q ^ ey1 * (1 - q ^ (M' + 1)) * (quadRootCount d_r (p ^ (2 * ey1)) : ℝ) -
              q ^ (ey1 + 1) * (q - q ^ (M' + 1)) *
                (quadRootCount d_r (p ^ (2 * ey1 + 1)) : ℝ) := by
        rw [hsum_M']
        have hr_00 : resCountY3 d (p ^ r) 1 (p ^ ey1) 1 1 =
            quadRootCount d_r (p ^ (2 * ey1)) := by
          simpa [d_r] using resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq (ev2 := 0) (δ := 0) hey1_1
        have hr_01 : resCountY3 d (p ^ r) 1 (p ^ ey1) 1 p =
            quadRootCount d_r (p ^ (2 * ey1 + 1)) := by
          have h := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq (ev2 := 0) (δ := 1) hey1_1
          simpa [d_r, show 1 + 0 + 2 * ey1 = 2 * ey1 + 1 by omega] using h
        have hw0 : localExponentWeight d p r 0 0 ey1 0 =
            q ^ ey1 * (1 - q) * (quadRootCount d_r (p ^ (2 * ey1)) : ℝ) := by
          unfold localExponentWeight
          simp only [pow_zero, add_zero, zero_add]
          rw [hpow_q ey1, hr_00]
          have hne : r + ey1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, sub_zero]
          rfl
        have hw_pos : ∀ ew1 ∈ Finset.Icc 1 M',
            localExponentWeight d p r ew1 0 ey1 0 =
              (q ^ ew1 * (1 - q)) *
                (q ^ ey1 * ((quadRootCount d_r (p ^ (2 * ey1)) : ℝ) -
                  q * (quadRootCount d_r (p ^ (2 * ey1 + 1)) : ℝ))) := by
          intro ew1 hew1
          have hew1_1 : 1 ≤ ew1 := (Finset.mem_Icc.mp hew1).1
          unfold localExponentWeight
          simp only [pow_zero, add_zero]
          rw [hpow_q (ew1 + ey1), pow_add q ew1 ey1, hr_00, hr_01]
          have hne1 : r + ew1 + ey1 ≠ 0 := by omega
          have hne2 : ew1 ≠ 0 := by omega
          simp only [hne1, hne2, ↓reduceIte]
          dsimp [q]; rw [div_eq_mul_inv]; ring
        rw [hw0, Finset.sum_congr rfl hw_pos, ← Finset.sum_mul, ← Finset.sum_mul,
          geom_Icc_mul_one_sub]
        rw [pow_succ q ey1]
        ring
      have hsum_ev1 :
          ∑ ew1 ∈ Finset.range (M' + 1), localExponentWeight d p r ew1 1 ey1 0 =
            q ^ (ey1 + 1) * (1 - q ^ (M' + 1)) *
              ((quadRootCount d_r (p ^ (2 * ey1 + 1)) : ℝ) -
                q * (quadRootCount d_r (p ^ (2 * ey1 + 2)) : ℝ)) := by
        have hr_10 : resCountY3 d (p ^ r) p (p ^ ey1) 1 1 =
            quadRootCount d_r (p ^ (2 * ey1 + 1)) := by
          have h := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq (ev2 := 1) (δ := 0) hey1_1
          simpa [d_r, show 0 + 1 + 2 * ey1 = 2 * ey1 + 1 by omega] using h
        have hr_11 : resCountY3 d (p ^ r) p (p ^ ey1) 1 p =
            quadRootCount d_r (p ^ (2 * ey1 + 2)) := by
          have h := resCountY3_eq_quadRootCount_of_ey1_pos hp hnsq (ev2 := 1) (δ := 1) hey1_1
          simpa [d_r, show 1 + 1 + 2 * ey1 = 2 * ey1 + 2 by omega] using h
        have hw_all : ∀ ew1 ∈ Finset.range (M' + 1),
            localExponentWeight d p r ew1 1 ey1 0 =
              (q ^ ew1 * (1 - q)) *
                (q ^ (ey1 + 1) *
                  ((quadRootCount d_r (p ^ (2 * ey1 + 1)) : ℝ) -
                    q * (quadRootCount d_r (p ^ (2 * ey1 + 2)) : ℝ))) := by
          intro ew1 _
          unfold localExponentWeight
          simp only [pow_zero, pow_one, add_zero]
          rw [hpow_q (ew1 + 1 + ey1),
            show ew1 + 1 + ey1 = ew1 + (ey1 + 1) by omega, pow_add q ew1 (ey1 + 1),
            hr_10, hr_11]
          have hne1 : r + ew1 + 1 + ey1 ≠ 0 := by omega
          have hne2 : ew1 + 1 ≠ 0 := by omega
          simp only [hne1, hne2, ↓reduceIte]
          dsimp [q]; rw [div_eq_mul_inv]; ring
        rw [Finset.sum_congr rfl hw_all, ← Finset.sum_mul, ← Finset.sum_mul,
          geom_range_mul_one_sub]
        ring
      rw [hsum_ev0, hsum_ev1, show 2 * (ey1 + 1) = 2 * ey1 + 2 by omega]
      ring
    have hshift_Icc : ∀ F : ℕ → ℝ,
        ∑ ey1 ∈ Finset.Icc 1 M', F ey1 = ∑ t ∈ Finset.range M', F (t + 1) := by
      intro F
      refine Finset.sum_bij (fun ey1 _ => ey1 - 1) ?_ ?_ ?_ ?_
      · intro ey1 h
        rcases Finset.mem_Icc.mp h with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb heq
        have ha1 := (Finset.mem_Icc.mp ha).1
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega
      · intro t ht
        have ht_lt := Finset.mem_range.mp ht
        exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro ey1 h
        have h1 := (Finset.mem_Icc.mp h).1
        rw [Nat.sub_add_cancel h1]
    rw [Finset.sum_congr rfl hper_ey1, hshift_Icc, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 1
    congr 1
    let G : ℕ → ℝ := fun k => q ^ (k + 1) * (quadRootCount d_r (p ^ (2 * (k + 1))) : ℝ)
    have htel := Finset.sum_range_sub' G M'
    dsimp [G] at htel
    have h0_eq : q ^ (0 + 1) * (quadRootCount d_r (p ^ (2 * (0 + 1))) : ℝ) =
        q * (quadRootCount d_r (p ^ 2) : ℝ) := by simp
    rw [h0_eq, show 2 * (M' + 1) = 2 * M' + 2 by omega] at htel
    exact htel
  rw [hsplit_eg, hpiece1, hpiece2_reorder, hpiece2a, hpiece2b, hpiece2c]
  ring

/-- **Prime-Power Local Tamagawa Telescope**:
For every non-zero integer `d : ℤ` and every prime `p`, the sum of the sub-torsor local weights
`torsorCoeff d (p ^ k)` over all prime powers `k ≥ 0` converges and equals the `p`-adic Peyre
Tamagawa density `omegaAdic d p` (including `p = 2` and primes dividing `squarePart d`). -/
theorem tsum_torsorCoeff_prime_pow_eq_omegaAdic {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => torsorCoeff d (p ^ k)) (omegaAdic d p) ∧
      (∑' k : ℕ, torsorCoeff d (p ^ k)) = omegaAdic d p := by
  suffices hhas : HasSum (fun k : ℕ => torsorCoeff d (p ^ k)) (omegaAdic d p) by
    exact ⟨hhas, hhas.tsum_eq⟩
  obtain ⟨r, m, hpm, hsp⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp (squarePart_pos d)) p hp.ne_one
  have hnsq : ¬ ((p : ℤ) ^ 2 ∣ dEff d (p ^ r)) :=
    not_sq_dvd_dEff_prime_pow hd hp hpm hsp
  set d_r : ℤ := dEff d (p ^ r)
  have hdr_ne : d_r ≠ 0 := dEff_prime_pow_ne_zero hd hsp
  set q : ℝ := (p : ℝ)⁻¹
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : 0 < q := inv_pos.mpr hp_pos
  have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let w : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun e =>
    localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
  have hw_nn : ∀ e, 0 ≤ w e := fun e =>
    localExponentWeight_nonneg d hp e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
  let deg : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ := fun e =>
    2 * e.1 + 4 * e.2.1 + 3 * e.2.2.1 + 2 * e.2.2.2.1 + 2 * e.2.2.2.2
  let B_sum : ℕ → ℝ := validExpBoxSum d p r
  let S_sum : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, torsorCoeff d (p ^ k)
  have hS_eq_box_filter : ∀ N : ℕ,
      S_sum N = ∑ e ∈ (validExpBox r (N + 1)).filter (fun e => deg e < N), w e := by
    intro N
    dsimp [S_sum]
    have hper_k : ∀ k ∈ Finset.range N,
        torsorCoeff d (p ^ k) =
          ∑ e ∈ validExpBox r (N + 1), (if deg e = k then w e else 0) := by
      intro k hkN
      have hk_lt : k < N := Finset.mem_range.mp hkN
      rw [torsorCoeff_prime_pow_eq d hp hpm hsp k, ← Finset.sum_filter]
      congr 1
      ext ⟨eg, ew1, ev2, ey1, ey2⟩
      simp only [validExpBox, deg, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨_, heg, hlt, hev2, hdeg⟩
        exact ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, hlt⟩, hdeg⟩
      · rintro ⟨⟨⟨_, _, _, _, _⟩, hlt⟩, hdeg⟩
        exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, hlt, by omega, hdeg⟩
    rw [Finset.sum_congr rfl hper_k, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hlt : deg e < N
    · have hmem : deg e ∈ Finset.range N := Finset.mem_range.mpr hlt
      rw [Finset.sum_ite_eq (Finset.range N) (deg e) (fun _ => w e)]
      simp only [hmem, hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : deg e ≠ k := fun heq => hlt (heq ▸ Finset.mem_range.mp hk)
      simp only [hne, ↓reduceIte]
  have hS_le_B : ∀ N : ℕ, S_sum N ≤ B_sum (N + 1) := by
    intro N
    rw [hS_eq_box_filter N]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hw_nn e
  have hB_le_S : ∀ M : ℕ, B_sum M ≤ S_sum (2 * r + 8 * M + 4) := by
    intro M
    set N' : ℕ := 2 * r + 8 * M + 4
    rw [hS_eq_box_filter N']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hw_nn e
    rintro ⟨eg, ew1, ev2, ey1, ey2⟩ he
    simp only [validExpBox, deg, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he ⊢
    rcases he with ⟨⟨heg, hew1, hev2, hey1, hey2⟩, hlt⟩
    refine ⟨⟨⟨heg, by dsimp [N']; omega, hev2, by dsimp [N']; omega, by dsimp [N']; omega⟩, hlt⟩, ?_⟩
    dsimp [N']; omega
  have hB_mono : Monotone B_sum := by
    intro M₁ M₂ hle
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hw_nn e
    rintro ⟨eg, ew1, ev2, ey1, ey2⟩ he
    simp only [validExpBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he ⊢
    rcases he with ⟨⟨heg, hew1, hev2, hey1, hey2⟩, hlt⟩
    exact ⟨⟨heg, by omega, hev2, by omega, by omega⟩, hlt⟩
  have hS_mono : Monotone S_sum := by
    intro N₁ N₂ hle
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun k _ _ =>
      torsorCoeff_nonneg d (p ^ k)
  let tailTerm : ℕ → ℝ := fun t =>
    q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
      q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)
  have homega_pair := omegaAdic_eq_paired hd hp hsp
  have htail_sum : Summable tailTerm := homega_pair.1
  have homega_eq : omegaAdic d p =
      1 + 2 * q + q ^ 2 + (r : ℝ) * (1 - q ^ 2) +
        (1 - q) * q * (quadRootCount d_r p : ℝ) +
        (1 - q) * q * (quadRootCount d_r (p ^ 2) : ℝ) +
        (1 - q) * ∑' t : ℕ, tailTerm t := homega_pair.2
  have hB_eval := validExpBoxSum_eval hp hnsq hsp
  -- Pass to the limit K → ∞ on B_sum (K + 2):
  have hpow_tendsto : ∀ s : ℕ, Tendsto (fun K : ℕ => q ^ (K + s)) atTop (𝓝 0) := by
    intro s
    simpa [pow_add] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).mul_const (q ^ s)
  have hq_tail_zero :
      Tendsto (fun K : ℕ =>
        q ^ (K + 2) * (quadRootCount d_r (p ^ (2 * (K + 1) + 2)) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun K => by positivity)
      (fun K => show q ^ (K + 2) * (quadRootCount d_r (p ^ (2 * (K + 1) + 2)) : ℝ) ≤
          q ^ (K + 2) * (4 * d_r.natAbs : ℝ) from
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast quadRootCount_prime_pow_le hdr_ne hp (2 * (K + 1) + 2))
          (by positivity)) ?_
    simpa using (hpow_tendsto 2).mul_const (4 * d_r.natAbs : ℝ)
  have hseries_tendsto :
      Tendsto (fun K : ℕ =>
        ∑ t ∈ Finset.range (K + 1),
          (q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
            (1 - q ^ (K + 2)) * q ^ (t + 2) *
              (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)))
        atTop (𝓝 (∑' t : ℕ, tailTerm t)) := by
    let u2 : ℕ → ℝ := fun t =>
      q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)
    have hu2_le : ∀ t, u2 t ≤ tailTerm t := fun t => by
      dsimp [u2, tailTerm]; linarith [show 0 ≤ q ^ (t + 2) *
        (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) by positivity]
    have hu2_sum : Summable u2 :=
      htail_sum.of_nonneg_of_le (fun _ => by dsimp [u2]; positivity) hu2_le
    have hrew : ∀ K : ℕ,
        ∑ t ∈ Finset.range (K + 1),
          (q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
            (1 - q ^ (K + 2)) * q ^ (t + 2) *
              (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)) =
        (∑ t ∈ Finset.range (K + 1), tailTerm t) -
          q ^ (K + 2) * ∑ t ∈ Finset.range (K + 1), u2 t := by
      intro K
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [tailTerm, u2]; ring
    simp_rw [hrew]
    have ht1 := htail_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht2 := (hpow_tendsto 2).mul
      (hu2_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    simpa using ht1.sub ht2
  have hB_shift_tendsto : Tendsto (fun K : ℕ => B_sum (K + 2)) atTop (𝓝 (omegaAdic d p)) := by
    have heq_fn : (fun K : ℕ => B_sum (K + 2)) = fun K : ℕ =>
        (if r = 0 then 0
          else (1 + q - q ^ (K + 2)) + ((r - 1 : ℕ) : ℝ) * (1 - q) * (1 + q - q ^ (K + 2))) +
        ((if r = 0 then 1 else 1 - q) * (1 + q - q ^ (K + 2)) +
          (q - q ^ (K + 2)) * (1 - q * (quadRootCount d_r p : ℝ)) +
          (q - q ^ (K + 2)) ^ 2) +
        (q - q ^ (K + 3)) * ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ)) +
        ((1 - q ^ (K + 2)) *
            (q * (quadRootCount d_r (p ^ 2) : ℝ) -
              q ^ (K + 2) * (quadRootCount d_r (p ^ (2 * (K + 1) + 2)) : ℝ)) +
          (1 - q) * ∑ t ∈ Finset.range (K + 1),
            (q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
              (1 - q ^ (K + 2)) * q ^ (t + 2) *
                (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ))) := by
      funext K
      exact hB_eval K
    rw [heq_fn]
    have h1q : Tendsto (fun K : ℕ => 1 + q - q ^ (K + 2)) atTop (𝓝 (1 + q)) := by
      simpa using tendsto_const_nhds.sub (hpow_tendsto 2)
    have hqq : Tendsto (fun K : ℕ => q - q ^ (K + 2)) atTop (𝓝 q) := by
      simpa using tendsto_const_nhds.sub (hpow_tendsto 2)
    have hqq3 : Tendsto (fun K : ℕ => q - q ^ (K + 3)) atTop (𝓝 q) := by
      simpa using tendsto_const_nhds.sub (hpow_tendsto 3)
    have h1m : Tendsto (fun K : ℕ => 1 - q ^ (K + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hpow_tendsto 2)
    have ht_p1 : Tendsto (fun K : ℕ =>
        if r = 0 then (0 : ℝ)
        else (1 + q - q ^ (K + 2)) + ((r - 1 : ℕ) : ℝ) * (1 - q) * (1 + q - q ^ (K + 2)))
        atTop (𝓝 (if r = 0 then 0 else (1 + q) + ((r - 1 : ℕ) : ℝ) * (1 - q) * (1 + q))) := by
      split_ifs
      · exact tendsto_const_nhds
      · exact h1q.add ((tendsto_const_nhds.mul h1q))
    have ht_p2 : Tendsto (fun K : ℕ =>
        (if r = 0 then (1 : ℝ) else 1 - q) * (1 + q - q ^ (K + 2)) +
          (q - q ^ (K + 2)) * (1 - q * (quadRootCount d_r p : ℝ)) +
          (q - q ^ (K + 2)) ^ 2)
        atTop (𝓝 ((if r = 0 then 1 else 1 - q) * (1 + q) +
          q * (1 - q * (quadRootCount d_r p : ℝ)) + q ^ 2)) :=
      ((tendsto_const_nhds.mul h1q).add (hqq.mul_const _)).add (hqq.pow 2)
    have ht_p3 : Tendsto (fun K : ℕ =>
        (q - q ^ (K + 3)) * ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ)))
        atTop (𝓝 (q * ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ)))) :=
      hqq3.mul_const _
    have ht_p4 : Tendsto (fun K : ℕ =>
        (1 - q ^ (K + 2)) *
            (q * (quadRootCount d_r (p ^ 2) : ℝ) -
              q ^ (K + 2) * (quadRootCount d_r (p ^ (2 * (K + 1) + 2)) : ℝ)) +
          (1 - q) * ∑ t ∈ Finset.range (K + 1),
            (q ^ (t + 2) * (quadRootCount d_r (p ^ (2 * (t + 1) + 1)) : ℝ) +
              (1 - q ^ (K + 2)) * q ^ (t + 2) *
                (quadRootCount d_r (p ^ (2 * (t + 1) + 2)) : ℝ)))
        atTop (𝓝 (1 * (q * (quadRootCount d_r (p ^ 2) : ℝ) - 0) +
          (1 - q) * ∑' t : ℕ, tailTerm t)) :=
      (h1m.mul (tendsto_const_nhds.sub hq_tail_zero)).add (tendsto_const_nhds.mul hseries_tendsto)
    have hall := ((ht_p1.add ht_p2).add ht_p3).add ht_p4
    have hlim_eq :
        (if r = 0 then (0 : ℝ) else (1 + q) + ((r - 1 : ℕ) : ℝ) * (1 - q) * (1 + q)) +
          ((if r = 0 then (1 : ℝ) else 1 - q) * (1 + q) +
            q * (1 - q * (quadRootCount d_r p : ℝ)) + q ^ 2) +
          q * ((quadRootCount d_r p : ℝ) - q * (quadRootCount d_r (p ^ 2) : ℝ)) +
          (1 * (q * (quadRootCount d_r (p ^ 2) : ℝ) - 0) +
            (1 - q) * ∑' t : ℕ, tailTerm t) =
        omegaAdic d p := by
      rw [homega_eq]
      rcases r with _ | r'
      · simp; ring
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]
        ring
    rwa [hlim_eq] at hall
  -- Deduce B_sum M ≤ omegaAdic d p for all M, then squeeze S_sum N → omegaAdic d p:
  have hB_le_omega : ∀ M : ℕ, B_sum M ≤ omegaAdic d p := by
    intro M
    have hle_shift : B_sum M ≤ B_sum (M + 2) := hB_mono (by omega)
    have hshift_le : B_sum (M + 2) ≤ omegaAdic d p :=
      ge_of_tendsto hB_shift_tendsto
        (Filter.eventually_atTop.mpr ⟨M, fun K hKM => hB_mono (by omega)⟩)
    exact le_trans hle_shift hshift_le
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => torsorCoeff_nonneg d (p ^ k)) _).mpr ?_
  rw [Metric.tendsto_atTop] at hB_shift_tendsto ⊢
  intro ε hε
  rcases hB_shift_tendsto ε hε with ⟨K₀, hK₀⟩
  have hK₀_dist := hK₀ K₀ le_rfl
  have hB_gt : omegaAdic d p - ε < B_sum (K₀ + 2) := by
    rw [Real.dist_eq] at hK₀_dist
    have h1 := (abs_lt.mp hK₀_dist).1
    linarith
  set N₀ : ℕ := 2 * r + 8 * (K₀ + 2) + 4
  refine ⟨N₀, fun N hN => ?_⟩
  have hSN_ge : B_sum (K₀ + 2) ≤ S_sum N :=
    le_trans (hB_le_S (K₀ + 2)) (hS_mono hN)
  have hSN_le : S_sum N ≤ omegaAdic d p :=
    le_trans (hS_le_B N) (hB_le_omega (N + 1))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith


/-! ### Section 2: Dirichlet Cofactor `h_d = A_d * M_d⁻¹` and Local Euler Factor Identity -/

/-- Dirichlet convolution `(1 * χ_{D_K})(m) = ∑_{b ∣ m} χ_{D_K}(b)` (`0` at `m = 0`). -/
def oneConvChiVal (d : ℤ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∑ b ∈ m.divisors, (quadChar d b : ℝ)

private lemma sum_divisors_moebius_real {n : ℕ} (_hn : 1 ≤ n) :
    ∑ a ∈ n.divisors, (μ a : ℝ) = if n = 1 then 1 else 0 := by
  have hid := congr_arg (fun f : ArithmeticFunction ℤ => (f n : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hid
  simp only [Int.cast_sum] at hid
  rw [hid]
  change _ = if n = 1 then (1 : ℝ) else 0
  split_ifs <;> simp

/-- Arithmetic function `n ↦ n^s` (`0` at `n = 0`). -/
def afMulId (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ s, by simp⟩

/-- Arithmetic function `n ↦ μ(n) n^s` (`0` at `n = 0`). -/
def afMulMuId (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (μ n : ℝ) * (n : ℝ) ^ s, by simp⟩

/-- Arithmetic function `n ↦ χ_{D_K}(n) n^s` (`0` at `n = 0`). -/
def afMulChiId (d : ℤ) (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (quadChar d n : ℝ) * (n : ℝ) ^ s, by simp⟩

/-- Arithmetic function `n ↦ μ(n) χ_{D_K}(n) n^s` (`0` at `n = 0`). -/
def afMulMuChiId (d : ℤ) (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (μ n : ℝ) * (quadChar d n : ℝ) * (n : ℝ) ^ s, by simp⟩

lemma isMultiplicative_afMulId (s : ℕ) : IsMultiplicative (afMulId s) := by
  refine ⟨by simp [afMulId], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [afMulId, hm]
  by_cases hn : n = 0
  · simp [afMulId, hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp [afMulId, hm, hn, hmn, mul_pow]

private lemma isMultiplicative_afMulMuId (s : ℕ) : IsMultiplicative (afMulMuId s) := by
  refine ⟨by simp [afMulMuId], fun {m n} hcop => ?_⟩
  by_cases hm : m = 0
  · simp [afMulMuId, hm]
  by_cases hn : n = 0
  · simp [afMulMuId, hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hmu : (μ (m * n) : ℝ) = (μ m : ℝ) * (μ n : ℝ) := by
    exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hcop
  simp only [afMulMuId, ArithmeticFunction.coe_mk, hm, hn, hmn, ↓reduceIte, hmu,
    Nat.cast_mul, mul_pow]
  ring

lemma isMultiplicative_afMulChiId {d : ℤ} (hd : ¬ IsSquare d) (s : ℕ) :
    IsMultiplicative (afMulChiId d s) := by
  refine ⟨by simp [afMulChiId, quadChar_one hd], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [afMulChiId, hm]
  by_cases hn : n = 0
  · simp [afMulChiId, hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [afMulChiId, ArithmeticFunction.coe_mk, hm, hn, hmn, ↓reduceIte,
    quadChar_mul hd m n, Int.cast_mul, Nat.cast_mul, mul_pow]
  ring

private lemma isMultiplicative_afMulMuChiId {d : ℤ} (hd : ¬ IsSquare d) (s : ℕ) :
    IsMultiplicative (afMulMuChiId d s) := by
  refine ⟨by simp [afMulMuChiId, quadChar_one hd], fun {m n} hcop => ?_⟩
  by_cases hm : m = 0
  · simp [afMulMuChiId, hm]
  by_cases hn : n = 0
  · simp [afMulMuChiId, hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hmu : (μ (m * n) : ℝ) = (μ m : ℝ) * (μ n : ℝ) := by
    exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hcop
  simp only [afMulMuChiId, ArithmeticFunction.coe_mk, hm, hn, hmn, ↓reduceIte, hmu,
    quadChar_mul hd m n, Int.cast_mul, Nat.cast_mul, mul_pow]
  ring

private lemma afMulMuId_mul_afMulId (s : ℕ) :
    afMulMuId s * afMulId s = 1 := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => afMulMuId s a * afMulId s b)]
  have hcongr : ∀ a ∈ n.divisors,
      afMulMuId s a * afMulId s (n / a) = (μ a : ℝ) * (n : ℝ) ^ s := by
    intro a ha
    rcases Nat.mem_divisors.mp ha with ⟨han, _⟩
    have ha0 : a ≠ 0 := fun h0 => hn0 (by rwa [h0, zero_dvd_iff] at han)
    have hq0 : n / a ≠ 0 := fun h0 => by
      have hm := Nat.mul_div_cancel' han
      rw [h0, mul_zero] at hm; exact hn0 hm.symm
    simp only [afMulMuId, afMulId, ArithmeticFunction.coe_mk, ha0, hq0, ↓reduceIte]
    have hprod : (a : ℝ) ^ s * ((n / a : ℕ) : ℝ) ^ s = (n : ℝ) ^ s := by
      rw [← mul_pow]
      congr 1
      exact_mod_cast Nat.mul_div_cancel' han
    rw [mul_assoc, hprod]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, sum_divisors_moebius_real hn1,
    ArithmeticFunction.one_apply]
  by_cases h1 : n = 1
  · subst h1; simp
  · simp [h1]

private lemma afMulMuChiId_mul_afMulChiId {d : ℤ} (hd : ¬ IsSquare d) (s : ℕ) :
    afMulMuChiId d s * afMulChiId d s = 1 := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => afMulMuChiId d s a * afMulChiId d s b)]
  have hcongr : ∀ a ∈ n.divisors,
      afMulMuChiId d s a * afMulChiId d s (n / a) =
        (μ a : ℝ) * ((quadChar d n : ℝ) * (n : ℝ) ^ s) := by
    intro a ha
    rcases Nat.mem_divisors.mp ha with ⟨han, _⟩
    have ha0 : a ≠ 0 := fun h0 => hn0 (by rwa [h0, zero_dvd_iff] at han)
    have hq0 : n / a ≠ 0 := fun h0 => by
      have hm := Nat.mul_div_cancel' han
      rw [h0, mul_zero] at hm; exact hn0 hm.symm
    simp only [afMulMuChiId, afMulChiId, ArithmeticFunction.coe_mk, ha0, hq0, ↓reduceIte]
    have hprod_n : a * (n / a) = n := Nat.mul_div_cancel' han
    have hchi : (quadChar d a : ℝ) * (quadChar d (n / a) : ℝ) = (quadChar d n : ℝ) := by
      conv_rhs => rw [← hprod_n, quadChar_mul hd a (n / a), Int.cast_mul]
    have hpow : (a : ℝ) ^ s * ((n / a : ℕ) : ℝ) ^ s = (n : ℝ) ^ s := by
      rw [← mul_pow]; congr 1; exact_mod_cast hprod_n
    calc (μ a : ℝ) * (quadChar d a : ℝ) * (a : ℝ) ^ s *
            ((quadChar d (n / a) : ℝ) * ((n / a : ℕ) : ℝ) ^ s)
        = (μ a : ℝ) * ((quadChar d a : ℝ) * (quadChar d (n / a) : ℝ)) *
            ((a : ℝ) ^ s * ((n / a : ℕ) : ℝ) ^ s) := by ring
      _ = (μ a : ℝ) * ((quadChar d n : ℝ) * (n : ℝ) ^ s) := by rw [hchi, hpow]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, sum_divisors_moebius_real hn1,
    ArithmeticFunction.one_apply]
  by_cases h1 : n = 1
  · subst h1; simp [quadChar_one hd]
  · simp [h1]

lemma afMulId_mul_afMulChiId_apply (d : ℤ) (s : ℕ) (m : ℕ) :
    (afMulId s * afMulChiId d s) m = (m : ℝ) ^ s * oneConvChiVal d m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [oneConvChiVal]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => afMulId s a * afMulChiId d s b)]
  unfold oneConvChiVal
  simp only [hm0, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rcases Nat.mem_divisors.mp hb with ⟨hbm, _⟩
  have hb0 : b ≠ 0 := fun h0 => hm0 (by rwa [h0, zero_dvd_iff] at hbm)
  have hq0 : m / b ≠ 0 := fun h0 => by
    have hm := Nat.mul_div_cancel' hbm
    rw [h0, mul_zero] at hm; exact hm0 hm.symm
  simp only [afMulId, afMulChiId, ArithmeticFunction.coe_mk, hq0, hb0, ↓reduceIte]
  have hpow : ((m / b : ℕ) : ℝ) ^ s * (b : ℝ) ^ s = (m : ℝ) ^ s := by
    rw [← mul_pow]; congr 1
    rw [mul_comm]; exact_mod_cast Nat.mul_div_cancel' hbm
  calc ((m / b : ℕ) : ℝ) ^ s * ((quadChar d b : ℝ) * (b : ℝ) ^ s)
      = (((m / b : ℕ) : ℝ) ^ s * (b : ℝ) ^ s) * (quadChar d b : ℝ) := by ring
    _ = (m : ℝ) ^ s * (quadChar d b : ℝ) := by rw [hpow]

/-- `e`-th power pushforward `powPush e φ` of an arithmetic function (`m^e ↦ φ(m)` for `m ≥ 1`,
`0` off positive `e`-th powers). -/
def powPush (e : ℕ) (φ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n =>
    if h : ∃ m : ℕ, 1 ≤ m ∧ m ^ e = n then φ (Classical.choose h) else 0,
   by
    have hnot : ¬ (∃ m : ℕ, 1 ≤ m ∧ m ^ e = 0) := by
      rintro ⟨m, hm1, hm0⟩
      have : 0 < m ^ e := pow_pos (by omega) e
      omega
    simp only [hnot, ↓reduceDIte]⟩

lemma powPush_apply_pow {e : ℕ} (he : 1 ≤ e) (φ : ArithmeticFunction ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    powPush e φ (m ^ e) = φ m := by
  have hex : ∃ m' : ℕ, 1 ≤ m' ∧ m' ^ e = m ^ e := ⟨m, hm, rfl⟩
  unfold powPush
  simp only [ArithmeticFunction.coe_mk, hex, ↓reduceDIte]
  have hspec := (Classical.choose_spec hex).2
  have heq : Classical.choose hex = m :=
    (Nat.pow_left_inj (by omega : e ≠ 0)).mp hspec
  rw [heq]

lemma powPush_apply_of_not_pow {e : ℕ} (φ : ArithmeticFunction ℝ) {n : ℕ}
    (hn : ¬ ∃ m : ℕ, 1 ≤ m ∧ m ^ e = n) :
    powPush e φ n = 0 := by
  unfold powPush
  simp only [ArithmeticFunction.coe_mk, hn, ↓reduceDIte]

private lemma powPush_one {e : ℕ} (he : 1 ≤ e) :
    powPush e (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ m ^ e = n
  · rcases hex with ⟨m, hm1, rfl⟩
    rw [powPush_apply_pow he 1 hm1, ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
    have hiff : m = 1 ↔ m ^ e = 1 := by
      constructor
      · rintro rfl; simp
      · intro h1
        exact (Nat.pow_left_inj (by omega : e ≠ 0)).mp (by simpa using h1)
    by_cases hm : m = 1
    · simp only [hm, one_pow, ↓reduceIte]
    · have hme : m ^ e ≠ 1 := fun h => hm (hiff.mpr h)
      simp only [hm, hme, ↓reduceIte]
  · rw [powPush_apply_of_not_pow 1 hex, ArithmeticFunction.one_apply]
    have hn1 : n ≠ 1 := fun h1 => hex ⟨1, le_rfl, by simp [h1]⟩
    simp only [hn1, ↓reduceIte]

private lemma powPush_mul {e : ℕ} (he : 1 ≤ e) (φ ψ : ArithmeticFunction ℝ) :
    powPush e (φ * ψ) = powPush e φ * powPush e ψ := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ m ^ e = n
  · rcases hex with ⟨m, hm1, rfl⟩
    rw [powPush_apply_pow he (φ * ψ) hm1, ArithmeticFunction.mul_apply]
    let g : ℕ × ℕ → ℕ × ℕ := fun ab => (ab.1 ^ e, ab.2 ^ e)
    have hg_inj : Set.InjOn g (m.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨h1, h2⟩
      dsimp at h1 h2
      rw [(Nat.pow_left_inj (by omega : e ≠ 0)).mp h1,
        (Nat.pow_left_inj (by omega : e ≠ 0)).mp h2]
    have hg_sub : m.divisorsAntidiagonal.image g ⊆ (m ^ e).divisorsAntidiagonal := by
      intro xy hxy
      rcases Finset.mem_image.mp hxy with ⟨⟨a, b⟩, hab, rfl⟩
      have hprod : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, pow_ne_zero e (by omega)⟩
      dsimp [g]
      rw [← mul_pow, hprod]
    have hrestr :
        ∑ x ∈ (m ^ e).divisorsAntidiagonal, powPush e φ x.1 * powPush e ψ x.2 =
          ∑ x ∈ m.divisorsAntidiagonal.image g, powPush e φ x.1 * powPush e ψ x.2 := by
      rw [← Finset.sum_subset hg_sub]
      intro x hx hnot
      by_cases ha : ∃ a : ℕ, 1 ≤ a ∧ a ^ e = x.1
      · by_cases hb : ∃ b : ℕ, 1 ≤ b ∧ b ^ e = x.2
        · exfalso
          rcases ha with ⟨a, _, hx1⟩
          rcases hb with ⟨b, _, hx2⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨(a, b), ?_, Prod.ext hx1 hx2⟩
          have hprod_e : (a * b) ^ e = m ^ e := by
            rw [mul_pow, hx1, hx2, (Nat.mem_divisorsAntidiagonal.mp hx).1]
          exact Nat.mem_divisorsAntidiagonal.mpr
            ⟨(Nat.pow_left_inj (by omega : e ≠ 0)).mp hprod_e, by omega⟩
        · rw [powPush_apply_of_not_pow ψ hb, mul_zero]
      · rw [powPush_apply_of_not_pow φ ha, zero_mul]
    rw [hrestr, Finset.sum_image hg_inj]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    have hprod : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hprod; omega
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hprod; omega
    dsimp [g]
    rw [powPush_apply_pow he φ ha1, powPush_apply_pow he ψ hb1]
  · rw [powPush_apply_of_not_pow (φ * ψ) hex]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases ha : ∃ a : ℕ, 1 ≤ a ∧ a ^ e = x.1
    · by_cases hb : ∃ b : ℕ, 1 ≤ b ∧ b ^ e = x.2
      · rcases ha with ⟨a, ha1, hx1⟩
        rcases hb with ⟨b, hb1, hx2⟩
        exfalso
        apply hex
        refine ⟨a * b, Nat.mul_pos ha1 hb1, ?_⟩
        rw [mul_pow, hx1, hx2, (Nat.mem_divisorsAntidiagonal.mp hx).1]
      · rw [powPush_apply_of_not_pow ψ hb, mul_zero]
    · rw [powPush_apply_of_not_pow φ ha, zero_mul]

private lemma exists_pow_of_coprime_mul_eq_pow {e x y m : ℕ} (_he : 1 ≤ e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime x y) (hxy : x * y = m ^ e) :
    (∃ a : ℕ, 1 ≤ a ∧ a ^ e = x) ∧ (∃ b : ℕ, 1 ≤ b ∧ b ^ e = y) := by
  have hme_pos : 0 < m ^ e := pow_pos (by omega) e
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hxy; omega
  have hy_ne : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hxy; omega
  have hside : ∀ {u v : ℕ}, u ≠ 0 → v ≠ 0 → Nat.Coprime u v → u * v = m ^ e →
      ∃ a : ℕ, 1 ≤ a ∧ a ^ e = u := by
    intro u v hu hv hc huv
    set a : ℕ := u.factorization.prod (fun p k => p ^ (k / e))
    have ha_ne : a ≠ 0 := by
      dsimp [a]
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization u ▸ hp)).ne_zero
    refine ⟨a, Nat.pos_of_ne_zero ha_ne, ?_⟩
    apply Nat.eq_of_factorization_eq (pow_ne_zero e ha_ne) hu
    intro p
    by_cases hp : p.Prime
    · have hdiv_e : e ∣ u.factorization p := by
        by_cases hpu : p ∣ u
        · have hnpv : ¬ (p ∣ v) := fun hpv =>
            hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hpu hpv))
          have hfv : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpv
          have hsum : u.factorization p + v.factorization p = (m ^ e).factorization p := by
            rw [← huv, Nat.factorization_mul hu hv, Finsupp.add_apply]
          rw [hfv, add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hsum
          exact ⟨m.factorization p, hsum⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd hpu]
          exact dvd_zero e
      have ha_fac : a.factorization p = u.factorization p / e := by
        dsimp [a]
        rw [Finsupp.prod]
        by_cases hmem : p ∈ u.factorization.support
        · rw [← Finset.mul_prod_erase _ _ hmem]
          have hrest_ndvd : ¬ (p ∣ ∏ q ∈ u.factorization.support.erase p,
              q ^ (u.factorization q / e)) := by
            intro hdvd
            rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq_er, hqp_pow⟩
            have hq_pr : q.Prime :=
              Nat.prime_of_mem_primeFactors (Nat.support_factorization u ▸ Finset.mem_of_mem_erase hq_er)
            have hqp : p = q :=
              ((Nat.dvd_prime hq_pr).mp (hp.dvd_of_dvd_pow hqp_pow)).resolve_left hp.ne_one
            exact (Finset.mem_erase.mp hq_er).1 hqp.symm
          have hrest_ne : (∏ q ∈ u.factorization.support.erase p,
              q ^ (u.factorization q / e)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun q hq =>
              pow_ne_zero _
                (Nat.prime_of_mem_primeFactors
                  (Nat.support_factorization u ▸ Finset.mem_of_mem_erase hq)).ne_zero
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hrest_ne,
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
            hp.factorization_self, smul_eq_mul, mul_one,
            Nat.factorization_eq_zero_of_not_dvd hrest_ndvd, add_zero]
        · have hndvd : ¬ (p ∣ ∏ q ∈ u.factorization.support, q ^ (u.factorization q / e)) := by
            intro hdvd
            rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq_s, hqp_pow⟩
            have hq_pr : q.Prime :=
              Nat.prime_of_mem_primeFactors (Nat.support_factorization u ▸ hq_s)
            have hqp : p = q :=
              ((Nat.dvd_prime hq_pr).mp (hp.dvd_of_dvd_pow hqp_pow)).resolve_left hp.ne_one
            exact hmem (hqp ▸ hq_s)
          have hfu0 : u.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd, hfu0, Nat.zero_div]
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ha_fac,
        Nat.mul_div_cancel' hdiv_e]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact ⟨hside hx_ne hy_ne hcop hxy, hside hy_ne hx_ne hcop.symm (mul_comm x y ▸ hxy)⟩

lemma isMultiplicative_powPush {e : ℕ} (he : 1 ≤ e) {φ : ArithmeticFunction ℝ}
    (hφ : IsMultiplicative φ) :
    IsMultiplicative (powPush e φ) := by
  refine ⟨?_, fun {x y} hcop => ?_⟩
  · have h1 := powPush_apply_pow he φ (m := 1) le_rfl
    simpa [hφ.map_one] using h1
  · by_cases hxy_pow : ∃ m : ℕ, 1 ≤ m ∧ m ^ e = x * y
    · rcases hxy_pow with ⟨m, hm1, hm_eq⟩
      rcases exists_pow_of_coprime_mul_eq_pow he hm1 hcop hm_eq.symm with
        ⟨⟨a, ha1, rfl⟩, ⟨b, hb1, rfl⟩⟩
      have hab_cop : Nat.Coprime a b :=
        (hcop.coprime_dvd_left (dvd_pow_self a (by omega))).coprime_dvd_right
          (dvd_pow_self b (by omega))
      rw [← mul_pow, powPush_apply_pow he φ (Nat.mul_pos ha1 hb1),
        powPush_apply_pow he φ ha1, powPush_apply_pow he φ hb1]
      exact hφ.map_mul_of_coprime hab_cop
    · rw [powPush_apply_of_not_pow φ hxy_pow]
      symm
      by_cases hx_pow : ∃ a : ℕ, 1 ≤ a ∧ a ^ e = x
      · have hy_not : ¬ ∃ b : ℕ, 1 ≤ b ∧ b ^ e = y := by
          rintro ⟨b, hb1, rfl⟩
          rcases hx_pow with ⟨a, ha1, rfl⟩
          exact hxy_pow ⟨a * b, Nat.mul_pos ha1 hb1, mul_pow a b e⟩
        rw [powPush_apply_of_not_pow φ hy_not, mul_zero]
      · rw [powPush_apply_of_not_pow φ hx_pow, zero_mul]

lemma powPush_prime_pow {e : ℕ} (he : 1 ≤ e) (φ : ArithmeticFunction ℝ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    powPush e φ (p ^ k) = if e ∣ k then φ (p ^ (k / e)) else 0 := by
  by_cases hdiv : e ∣ k
  · simp only [hdiv, ↓reduceIte]
    have hk_eq : (p ^ (k / e)) ^ e = p ^ k := by
      rw [← pow_mul, Nat.mul_comm, Nat.mul_div_cancel' hdiv]
    rw [← hk_eq]
    exact powPush_apply_pow he φ (pow_pos hp.pos _)
  · simp only [hdiv, ↓reduceIte]
    refine powPush_apply_of_not_pow φ ?_
    rintro ⟨m, hm1, hm_eq⟩
    apply hdiv
    have hfac := congr_arg (fun n : ℕ => n.factorization p) hm_eq
    rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      hp.factorization_self, smul_eq_mul, smul_eq_mul, mul_one] at hfac
    exact ⟨m.factorization p, hfac.symm⟩

/-- Weighted sub-torsor arithmetic function `A_d(n) = n · torsorCoeff d n` (`0` at `n = 0`). -/
def afA (d : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) * torsorCoeff d n, by simp⟩

lemma isMultiplicative_afA (d : ℤ) : IsMultiplicative (afA d) := by
  refine ⟨by simp [afA, torsorCoeff_one], fun {m n} hcop => ?_⟩
  simp only [afA, ArithmeticFunction.coe_mk, Nat.cast_mul, torsorCoeff_mul_of_coprime d hcop]
  ring

/-- The `6` weighted Euler-factor building blocks of `M_d` (`ζ(s)⁴ L(s, χ_{D_K})²`). -/
def afF1 : ArithmeticFunction ℝ := powPush 2 (afMulId 1)
def afF2 : ArithmeticFunction ℝ := powPush 2 (afMulId 1)
def afF3 (d : ℤ) : ArithmeticFunction ℝ := powPush 2 (afMulChiId d 1)
def afF4 : ArithmeticFunction ℝ := powPush 3 (afMulId 2)
def afF5 (d : ℤ) : ArithmeticFunction ℝ := powPush 3 (afMulChiId d 2)
def afF6 : ArithmeticFunction ℝ := powPush 4 (afMulId 3)

/-- Paired non-negative quadratic blocks `g₁ = f₁ * f₃` and `g₂ = f₄ * f₅`. -/
def afG1 (d : ℤ) : ArithmeticFunction ℝ := afF1 * afF3 d
def afG2 (d : ℤ) : ArithmeticFunction ℝ := afF4 * afF5 d

/-- Main `4`-block model function `M_d = f₆ * f₂ * g₁ * g₂`. -/
def afM (d : ℤ) : ArithmeticFunction ℝ := afF6 * afF2 * afG1 d * afG2 d

/-- Dirichlet inverses of `f₁, …, f₆` grouped by `powPush` exponent `2, 3, 4`. -/
def afF1Inv : ArithmeticFunction ℝ := powPush 2 (afMulMuId 1)
def afF2Inv : ArithmeticFunction ℝ := powPush 2 (afMulMuId 1)
def afF3Inv (d : ℤ) : ArithmeticFunction ℝ := powPush 2 (afMulMuChiId d 1)
def afF4Inv : ArithmeticFunction ℝ := powPush 3 (afMulMuId 2)
def afF5Inv (d : ℤ) : ArithmeticFunction ℝ := powPush 3 (afMulMuChiId d 2)
def afF6Inv : ArithmeticFunction ℝ := powPush 4 (afMulMuId 3)

def afB2Inv (d : ℤ) : ArithmeticFunction ℝ := afF1Inv * afF2Inv * afF3Inv d
def afB3Inv (d : ℤ) : ArithmeticFunction ℝ := afF4Inv * afF5Inv d
def afB4Inv : ArithmeticFunction ℝ := afF6Inv

/-- Dirichlet inverse `M_d⁻¹ = B₂⁻¹ * B₃⁻¹ * B₄⁻¹` of `M_d` (local prime-power degree `16`:
`afMInv d (p ^ j) = 0` for all `j > 16`). -/
def afMInv (d : ℤ) : ArithmeticFunction ℝ := afB2Inv d * afB3Inv d * afB4Inv

/-- Tamagawa Dirichlet cofactor `h_d = A_d * M_d⁻¹`, defined as the Dirichlet convolution of
`afA d` with the degree-`16` inverse factor `afMInv d`. -/
def afH (d : ℤ) : ArithmeticFunction ℝ := afA d * afMInv d

lemma afG1_eq_powPush (d : ℤ) :
    afG1 d = powPush 2 (afMulId 1 * afMulChiId d 1) :=
  (powPush_mul (by norm_num) _ _).symm

lemma afG2_eq_powPush (d : ℤ) :
    afG2 d = powPush 3 (afMulId 2 * afMulChiId d 2) :=
  (powPush_mul (by norm_num) _ _).symm

theorem afMInv_mul_afM {d : ℤ} (hd : ¬ IsSquare d) :
    afMInv d * afM d = 1 := by
  have h1 : afF1Inv * afF1 = 1 := by
    unfold afF1Inv afF1
    rw [← powPush_mul (by norm_num), afMulMuId_mul_afMulId, powPush_one (by norm_num)]
  have h2 : afF2Inv * afF2 = 1 := h1
  have h3 : afF3Inv d * afF3 d = 1 := by
    unfold afF3Inv afF3
    rw [← powPush_mul (by norm_num), afMulMuChiId_mul_afMulChiId hd, powPush_one (by norm_num)]
  have h4 : afF4Inv * afF4 = 1 := by
    unfold afF4Inv afF4
    rw [← powPush_mul (by norm_num), afMulMuId_mul_afMulId, powPush_one (by norm_num)]
  have h5 : afF5Inv d * afF5 d = 1 := by
    unfold afF5Inv afF5
    rw [← powPush_mul (by norm_num), afMulMuChiId_mul_afMulChiId hd, powPush_one (by norm_num)]
  have h6 : afF6Inv * afF6 = 1 := by
    unfold afF6Inv afF6
    rw [← powPush_mul (by norm_num), afMulMuId_mul_afMulId, powPush_one (by norm_num)]
  unfold afMInv afB2Inv afB3Inv afB4Inv afM afG1 afG2
  calc (afF1Inv * afF2Inv * afF3Inv d * (afF4Inv * afF5Inv d) * afF6Inv) *
          (afF6 * afF2 * (afF1 * afF3 d) * (afF4 * afF5 d))
      = (afF1Inv * afF1) * (afF2Inv * afF2) * (afF3Inv d * afF3 d) *
          (afF4Inv * afF4) * (afF5Inv d * afF5 d) * (afF6Inv * afF6) := by ring
    _ = 1 := by rw [h1, h2, h3, h4, h5, h6]; ring

theorem afH_mul_afM {d : ℤ} (hd : ¬ IsSquare d) :
    afH d * afM d = afA d := by
  unfold afH
  rw [mul_assoc, afMInv_mul_afM hd, mul_one]

lemma isMultiplicative_afMInv {d : ℤ} (hd : ¬ IsSquare d) :
    IsMultiplicative (afMInv d) := by
  have h1 : IsMultiplicative afF1Inv :=
    isMultiplicative_powPush (by norm_num) (isMultiplicative_afMulMuId 1)
  have h3 : IsMultiplicative (afF3Inv d) :=
    isMultiplicative_powPush (by norm_num) (isMultiplicative_afMulMuChiId hd 1)
  have h4 : IsMultiplicative afF4Inv :=
    isMultiplicative_powPush (by norm_num) (isMultiplicative_afMulMuId 2)
  have h5 : IsMultiplicative (afF5Inv d) :=
    isMultiplicative_powPush (by norm_num) (isMultiplicative_afMulMuChiId hd 2)
  have h6 : IsMultiplicative afF6Inv :=
    isMultiplicative_powPush (by norm_num) (isMultiplicative_afMulMuId 3)
  exact ((h1.mul h1 |>.mul h3).mul (h4.mul h5)).mul h6

lemma isMultiplicative_afH {d : ℤ} (hd : ¬ IsSquare d) :
    IsMultiplicative (afH d) :=
  (isMultiplicative_afA d).mul (isMultiplicative_afMInv hd)

lemma af_mul_prime_pow (U V : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (U * V) (p ^ k) = ∑ j ∈ Finset.range (k + 1), U (p ^ (k - j)) * V (p ^ j) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => U a * V b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
    have hmul : p ^ (k - j) * p ^ j = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hj_le]
    exact Nat.div_eq_of_eq_mul_left (pow_pos hp.pos j) hmul.symm
  rw [hdiv]

lemma cauchy_bounded_prime_pow {U V : ArithmeticFunction ℝ} {p dU dV : ℕ} (hp : p.Prime)
    (hU : ∀ i, dU < i → U (p ^ i) = 0) (hV : ∀ j, dV < j → V (p ^ j) = 0) :
    (∀ k, dU + dV < k → (U * V) (p ^ k) = 0) ∧
      (∑ k ∈ Finset.range (dU + dV + 1), (U * V) (p ^ k) / ((p : ℝ) ^ k)) =
        (∑ i ∈ Finset.range (dU + 1), U (p ^ i) / ((p : ℝ) ^ i)) *
          (∑ j ∈ Finset.range (dV + 1), V (p ^ j) / ((p : ℝ) ^ j)) := by
  have hvan : ∀ k, dU + dV < k → (U * V) (p ^ k) = 0 := by
    intro k hk
    rw [af_mul_prime_pow U V hp k]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjV : dV < j
    · rw [hV j hjV, mul_zero]
    · have hiU : dU < k - j := by omega
      rw [hU (k - j) hiU, zero_mul]
  refine ⟨hvan, ?_⟩
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  -- Map (i, j) ∈ range (dU+1) × range (dV+1) by grouping i + j = k:
  symm
  calc ∑ ij ∈ Finset.range (dU + 1) ×ˢ Finset.range (dV + 1),
          (U (p ^ ij.1) / (p : ℝ) ^ ij.1) * (V (p ^ ij.2) / (p : ℝ) ^ ij.2)
      = ∑ ij ∈ Finset.range (dU + 1) ×ˢ Finset.range (dV + 1),
          ∑ k ∈ Finset.range (dU + dV + 1),
            if ij.1 + ij.2 = k then (U (p ^ ij.1) * V (p ^ ij.2)) / (p : ℝ) ^ k else 0 := by
        refine Finset.sum_congr rfl fun ij hij => ?_
        rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
        have hmem : ij.1 + ij.2 ∈ Finset.range (dU + dV + 1) := by
          have := Finset.mem_range.mp hi
          have := Finset.mem_range.mp hj
          exact Finset.mem_range.mpr (by omega)
        rw [Finset.sum_ite_eq (Finset.range (dU + dV + 1)) (ij.1 + ij.2)]
        simp only [hmem, ↓reduceIte, pow_add, div_mul_div_comm]
    _ = ∑ k ∈ Finset.range (dU + dV + 1),
          ∑ ij ∈ Finset.range (dU + 1) ×ˢ Finset.range (dV + 1),
            if ij.1 + ij.2 = k then (U (p ^ ij.1) * V (p ^ ij.2)) / (p : ℝ) ^ k else 0 :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (dU + dV + 1), (U * V) (p ^ k) / (p : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun k _hk => ?_
        rw [af_mul_prime_pow U V hp k, Finset.sum_div]
        set S_k := (Finset.range (dU + 1) ×ˢ Finset.range (dV + 1)).filter
          fun ij : ℕ × ℕ => ij.1 + ij.2 = k
        have hflt :
            ∑ ij ∈ Finset.range (dU + 1) ×ˢ Finset.range (dV + 1),
              (if ij.1 + ij.2 = k then (U (p ^ ij.1) * V (p ^ ij.2)) / (p : ℝ) ^ k else 0) =
            ∑ ij ∈ S_k, (U (p ^ ij.1) * V (p ^ ij.2)) / (p : ℝ) ^ k :=
          (Finset.sum_filter (p := fun ij : ℕ × ℕ => ij.1 + ij.2 = k) _).symm
        rw [hflt]
        set T_k := (Finset.range (k + 1)).filter fun j : ℕ => k - j ≤ dU ∧ j ≤ dV
        have hT_sub : T_k ⊆ Finset.range (k + 1) :=
          Finset.filter_subset (fun j : ℕ => k - j ≤ dU ∧ j ≤ dV) (Finset.range (k + 1))
        have hT_eq : ∑ j ∈ Finset.range (k + 1), (U (p ^ (k - j)) * V (p ^ j)) / (p : ℝ) ^ k =
            ∑ j ∈ T_k, (U (p ^ (k - j)) * V (p ^ j)) / (p : ℝ) ^ k := by
          rw [← Finset.sum_subset hT_sub]
          intro j hj hnot
          rw [Finset.mem_filter] at hnot
          by_cases hjV : j ≤ dV
          · have hiU : dU < k - j := by
              by_contra hle
              exact hnot ⟨hj, Nat.le_of_not_lt hle, hjV⟩
            rw [hU (k - j) hiU, zero_mul, zero_div]
          · rw [hV j (Nat.lt_of_not_le hjV), mul_zero, zero_div]
        rw [hT_eq]
        refine Finset.sum_bij (fun ij : ℕ × ℕ => fun _ => ij.2) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hij
          rcases Finset.mem_filter.mp hij with ⟨hprod, hsum⟩
          rcases Finset.mem_product.mp hprod with ⟨hi, hj⟩
          have hi_le : i ≤ dU := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hj_le : j ≤ dV := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hj_le⟩
        · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
          dsimp at heq
          have hs₁ := (Finset.mem_filter.mp h₁).2
          have hs₂ := (Finset.mem_filter.mp h₂).2
          dsimp at hs₁ hs₂
          subst heq
          have hi_eq : i₁ = i₂ := by omega
          subst hi_eq; rfl
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjk, hiU, hjV⟩
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjk)
          refine ⟨(k - j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
        · rintro ⟨i, j⟩ hij
          have hsum := (Finset.mem_filter.mp hij).2
          dsimp at hsum ⊢
          rw [show k - j = i by omega]

lemma afFInv_prime_pow_data (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (∀ i, 2 < i → afF1Inv (p ^ i) = 0) ∧
    (∀ i, 2 < i → afF2Inv (p ^ i) = 0) ∧
    (∀ i, 2 < i → afF3Inv d (p ^ i) = 0) ∧
    (∀ i, 3 < i → afF4Inv (p ^ i) = 0) ∧
    (∀ i, 3 < i → afF5Inv d (p ^ i) = 0) ∧
    (∀ i, 4 < i → afF6Inv (p ^ i) = 0) ∧
    (∑ i ∈ Finset.range 3, afF1Inv (p ^ i) / (p : ℝ) ^ i = 1 - (p : ℝ)⁻¹) ∧
    (∑ i ∈ Finset.range 3, afF3Inv d (p ^ i) / (p : ℝ) ^ i =
      1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ∧
    (∑ i ∈ Finset.range 4, afF4Inv (p ^ i) / (p : ℝ) ^ i = 1 - (p : ℝ)⁻¹) ∧
    (∑ i ∈ Finset.range 4, afF5Inv d (p ^ i) / (p : ℝ) ^ i =
      1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ∧
    (∑ i ∈ Finset.range 5, afF6Inv (p ^ i) / (p : ℝ) ^ i = 1 - (p : ℝ)⁻¹) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmu_zero : ∀ {e i : ℕ}, 1 ≤ e → e < i →
      powPush e (afMulMuId (e - 1)) (p ^ i) = 0 := by
    intro e i he hlt
    rw [powPush_prime_pow he _ hp i]
    by_cases hdiv : e ∣ i
    · simp only [hdiv, ↓reduceIte, afMulMuId, ArithmeticFunction.coe_mk,
        pow_ne_zero _ hp.ne_zero]
      have hge2 : 2 ≤ i / e := by
        rcases hdiv with ⟨t, rfl⟩
        rw [Nat.mul_div_cancel_left t (by omega)]
        nlinarith
      rcases Nat.exists_eq_add_of_le hge2 with ⟨m, hm⟩
      have hmu0 : μ (p ^ (m + 1 + 1)) = 0 := moebius_apply_prime_pow hp (by omega)
      rw [hm, show 2 + m = m + 1 + 1 by omega, hmu0, Int.cast_zero, zero_mul]
    · simp only [hdiv, ↓reduceIte]
  have hmuChi_zero : ∀ {e i : ℕ}, 1 ≤ e → e < i →
      powPush e (afMulMuChiId d (e - 1)) (p ^ i) = 0 := by
    intro e i he hlt
    rw [powPush_prime_pow he _ hp i]
    by_cases hdiv : e ∣ i
    · simp only [hdiv, ↓reduceIte, afMulMuChiId, ArithmeticFunction.coe_mk,
        pow_ne_zero _ hp.ne_zero]
      have hge2 : 2 ≤ i / e := by
        rcases hdiv with ⟨t, rfl⟩
        rw [Nat.mul_div_cancel_left t (by omega)]
        nlinarith
      rcases Nat.exists_eq_add_of_le hge2 with ⟨m, hm⟩
      have hmu0 : μ (p ^ (m + 1 + 1)) = 0 := moebius_apply_prime_pow hp (by omega)
      rw [hm, show 2 + m = m + 1 + 1 by omega, hmu0, Int.cast_zero, zero_mul, zero_mul]
    · simp only [hdiv, ↓reduceIte]
  have hf1_0 : ∀ i, 2 < i → afF1Inv (p ^ i) = 0 := fun i hi =>
    hmu_zero (e := 2) (by norm_num) hi
  have hf3_0 : ∀ i, 2 < i → afF3Inv d (p ^ i) = 0 := fun i hi =>
    hmuChi_zero (e := 2) (by norm_num) hi
  have hf4_0 : ∀ i, 3 < i → afF4Inv (p ^ i) = 0 := fun i hi =>
    hmu_zero (e := 3) (by norm_num) hi
  have hf5_0 : ∀ i, 3 < i → afF5Inv d (p ^ i) = 0 := fun i hi =>
    hmuChi_zero (e := 3) (by norm_num) hi
  have hf6_0 : ∀ i, 4 < i → afF6Inv (p ^ i) = 0 := fun i hi =>
    hmu_zero (e := 4) (by norm_num) hi
  have heval_mu : ∀ e : ℕ, 2 ≤ e →
      ∑ i ∈ Finset.range (e + 1),
        powPush e (afMulMuId (e - 1)) (p ^ i) / (p : ℝ) ^ i = 1 - (p : ℝ)⁻¹ := by
    intro e he
    have he1 : 1 ≤ e := by omega
    rw [Finset.sum_range_succ, show Finset.range e = Finset.range ((e - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range (e - 1),
        powPush e (afMulMuId (e - 1)) (p ^ (k + 1)) / (p : ℝ) ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k + 1 < e := by have := Finset.mem_range.mp hk; omega
      have hndvd : ¬ (e ∣ k + 1) := Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
      rw [powPush_prime_pow he1 _ hp (k + 1)]
      simp [hndvd]
    rw [hmid, zero_add, powPush_prime_pow he1 _ hp 0, powPush_prime_pow he1 _ hp e]
    simp only [dvd_zero, dvd_refl, ↓reduceIte, Nat.zero_div, Nat.div_self (by omega : 0 < e),
      pow_zero, pow_one, afMulMuId, ArithmeticFunction.coe_mk, one_ne_zero, hp.ne_zero,
      moebius_apply_one, moebius_apply_prime hp, Int.cast_one, Int.cast_neg, Nat.cast_one,
      one_pow, mul_one, div_one]
    have hpow_e : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel he1]
    rw [hpow_e]
    field_simp [hp_ne, pow_ne_zero (e - 1) hp_ne]
    ring
  have heval_muChi : ∀ e : ℕ, 2 ≤ e →
      ∑ i ∈ Finset.range (e + 1),
        powPush e (afMulMuChiId d (e - 1)) (p ^ i) / (p : ℝ) ^ i =
          1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹ := by
    intro e he
    have he1 : 1 ≤ e := by omega
    rw [Finset.sum_range_succ, show Finset.range e = Finset.range ((e - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range (e - 1),
        powPush e (afMulMuChiId d (e - 1)) (p ^ (k + 1)) / (p : ℝ) ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k + 1 < e := by have := Finset.mem_range.mp hk; omega
      have hndvd : ¬ (e ∣ k + 1) := Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
      rw [powPush_prime_pow he1 _ hp (k + 1)]
      simp [hndvd]
    have hq1 : quadChar d 1 = 1 := by
      unfold quadChar; simp
    rw [hmid, zero_add, powPush_prime_pow he1 _ hp 0, powPush_prime_pow he1 _ hp e]
    simp only [dvd_zero, dvd_refl, ↓reduceIte, Nat.zero_div, Nat.div_self (by omega : 0 < e),
      pow_zero, pow_one, afMulMuChiId, ArithmeticFunction.coe_mk, one_ne_zero, hp.ne_zero,
      moebius_apply_one, moebius_apply_prime hp, hq1, Int.cast_one, Int.cast_neg, Nat.cast_one,
      one_pow, mul_one, div_one]
    have hpow_e : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel he1]
    rw [hpow_e]
    field_simp [hp_ne, pow_ne_zero (e - 1) hp_ne]
    ring
  exact ⟨hf1_0, hf1_0, hf3_0, hf4_0, hf5_0, hf6_0,
    heval_mu 2 (by norm_num), heval_muChi 2 (by norm_num),
    heval_mu 3 (by norm_num), heval_muChi 3 (by norm_num),
    heval_mu 4 (by norm_num)⟩

theorem afMInv_prime_pow_vanish_and_sum (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (∀ j : ℕ, 16 < j → afMInv d (p ^ j) = 0) ∧
      (∑ j ∈ Finset.range 17, afMInv d (p ^ j) / (p : ℝ) ^ j =
        (1 - (p : ℝ)⁻¹) ^ 4 * (1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ^ 2) := by
  rcases afFInv_prime_pow_data d hp with
    ⟨hf1_0, hf2_0, hf3_0, hf4_0, hf5_0, hf6_0, hs1, hs3, hs4, hs5, hs6⟩
  have hc12 := cauchy_bounded_prime_pow hp hf1_0 hf2_0
  have hcB2 := cauchy_bounded_prime_pow hp hc12.1 hf3_0
  have hcB3 := cauchy_bounded_prime_pow hp hf4_0 hf5_0
  have hc23 := cauchy_bounded_prime_pow hp hcB2.1 hcB3.1
  have hcM := cauchy_bounded_prime_pow hp hc23.1 hf6_0
  unfold afMInv afB2Inv afB3Inv afB4Inv
  refine ⟨hcM.1, ?_⟩
  change ∑ j ∈ Finset.range (2 + 2 + 2 + (3 + 3) + 4 + 1), _ = _
  rw [hcM.2, hc23.2, hcB2.2, hc12.2, hcB3.2]
  have hs2 : ∑ i ∈ Finset.range 3, afF2Inv (p ^ i) / (p : ℝ) ^ i = 1 - (p : ℝ)⁻¹ := hs1
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  ring

/-- **Local Prime-Power Generating Series of `h_d = A_d * M_d⁻¹`**:
For every non-zero `d : ℤ` and every prime `p`,
`∑' k, h_d(p ^ k) / p ^ k = localEulerFactor d p`. -/
theorem hasSum_afH_prime_pow_div {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => afH d (p ^ k) / (p : ℝ) ^ k) (localEulerFactor d p) ∧
      (∑' k : ℕ, afH d (p ^ k) / (p : ℝ) ^ k) = localEulerFactor d p := by
  suffices hhas : HasSum (fun k : ℕ => afH d (p ^ k) / (p : ℝ) ^ k) (localEulerFactor d p) by
    exact ⟨hhas, hhas.tsum_eq⟩
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases afMInv_prime_pow_vanish_and_sum d hp with ⟨hM_van, hM_sum⟩
  have homega := (tsum_torsorCoeff_prime_pow_eq_omegaAdic hd hp).1
  have hA_div : ∀ l : ℕ, afA d (p ^ l) / (p : ℝ) ^ l = torsorCoeff d (p ^ l) := by
    intro l
    unfold afA
    simp only [ArithmeticFunction.coe_mk, Nat.cast_pow]
    exact mul_div_cancel_left₀ _ (pow_ne_zero l hp_ne)
  -- Express afH d (p ^ k) / p ^ k as a finite sum over j ∈ Finset.range 17:
  have hH_decomp : ∀ k : ℕ,
      afH d (p ^ k) / (p : ℝ) ^ k =
        ∑ j ∈ Finset.range 17,
          (afMInv d (p ^ j) / (p : ℝ) ^ j) *
            (if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0) := by
    intro k
    unfold afH
    rw [af_mul_prime_pow (afA d) (afMInv d) hp k, Finset.sum_div]
    have hper : ∀ j : ℕ,
        (if j ≤ k then (afA d (p ^ (k - j)) * afMInv d (p ^ j)) / (p : ℝ) ^ k else 0) =
          (afMInv d (p ^ j) / (p : ℝ) ^ j) *
            (if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0) := by
      intro j
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - j) * (p : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjk]
        rw [hpk, ← div_mul_div_comm, hA_div (k - j), mul_comm]
      · simp [hjk]
    by_cases hk16 : k ≤ 16
    · have hsub : Finset.range (k + 1) ⊆ Finset.range 17 :=
        Finset.range_mono (by omega)
      calc ∑ j ∈ Finset.range (k + 1), (afA d (p ^ (k - j)) * afMInv d (p ^ j)) / (p : ℝ) ^ k
          = ∑ j ∈ Finset.range (k + 1),
              (afMInv d (p ^ j) / (p : ℝ) ^ j) *
                (if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have h1 := hper j
              simpa [hjk] using h1
        _ = ∑ j ∈ Finset.range 17,
              (afMInv d (p ^ j) / (p : ℝ) ^ j) *
                (if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0) := by
              refine Finset.sum_subset hsub fun j _ hj_not => ?_
              have hgt : ¬ j ≤ k := fun hle => hj_not (Finset.mem_range.mpr (by omega))
              simp [hgt]
    · have hsub : Finset.range 17 ⊆ Finset.range (k + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        have h1 := hper j
        simpa [hjk] using h1
      · intro j _ hj_not
        have hgt : 16 < j := by
          by_contra hle
          exact hj_not (Finset.mem_range.mpr (by omega))
        rw [hM_van j hgt, mul_zero, zero_div]
  -- For each j ∈ range 17, HasSum (fun k => if j ≤ k then torsorCoeff d (p^(k-j)) else 0) (omegaAdic d p):
  have hshift_hasSum : ∀ j : ℕ,
      HasSum (fun k : ℕ => if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0) (omegaAdic d p) := by
    intro j
    have hzero : ∑ i ∈ Finset.range j,
        (if j ≤ i then torsorCoeff d (p ^ (i - j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have : ¬ j ≤ i := by have := Finset.mem_range.mp hi; omega
      simp [this]
    have hshifted :
        HasSum (fun k : ℕ => if j ≤ k + j then torsorCoeff d (p ^ (k + j - j)) else 0)
          (omegaAdic d p) :=
      homega.congr fun S => Finset.sum_congr rfl fun k _ => by simp
    have hmp := (hasSum_nat_add_iff (f := fun k : ℕ =>
      if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0) j).mp hshifted
    rwa [hzero, add_zero] at hmp
  have hfin_sum : ∀ S : Finset ℕ,
      HasSum
        (fun k : ℕ => ∑ j ∈ S,
          (afMInv d (p ^ j) / (p : ℝ) ^ j) *
            (if j ≤ k then torsorCoeff d (p ^ (k - j)) else 0))
        (∑ j ∈ S, (afMInv d (p ^ j) / (p : ℝ) ^ j) * omegaAdic d p) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp [hasSum_zero]
    | cons a s _ha ih =>
      simp_rw [Finset.sum_cons]
      exact ((hshift_hasSum a).mul_left _).add ih
  have hsum_17 := hfin_sum (Finset.range 17)
  have hlim_eq :
      ∑ j ∈ Finset.range 17, (afMInv d (p ^ j) / (p : ℝ) ^ j) * omegaAdic d p =
        localEulerFactor d p := by
    rw [← Finset.sum_mul, hM_sum]
    rfl
  rw [hlim_eq] at hsum_17
  exact hsum_17.congr fun S => Finset.sum_congr rfl fun k _ => (hH_decomp k).symm

end QuarticDelPezzoD4Manin

end
