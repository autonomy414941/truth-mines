import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TruthMines.CollatzGhostCyclesAndAdicBarriers.PrefixCertificatesAndTailBlindness

/-!
# `(2, 3, ∞)` Exponent-Code Subsumption Law and Contracting-Block Periodic Rate Bounds (`arXiv:2607.10041v1`)

Oliver Kramer (*Adaptive Search in Collatz Exponent-Code Space via 2-adic and 3-adic Constraints*,
`arXiv:2607.10041v1`, July 10, 2026) introduced the `2-3-∞` diagnostic for finite accelerated
Collatz exponent codes `A_0 = 0 < A_1 < ... < A_k`, pairing real drift `|A_k / k - log₂ 3|` with
the `2`-adic start representative `r_k ∈ [0, 2^{A_k})` (`3^k r_k + B_k ≡ 0 (mod 2^{A_k})`) and the
`3`-adic endpoint representative `M_k ∈ [1, 3^k]` (`2^{A_k} M_k ≡ B_k (mod 3^k)`), observed
empirically that evolutionary search never achieves vanishing residue rates
`ρ_r(k) = log(1 + r_k) / k` and `ρ_M(k) = log(1 + M_k / (3 / 2)^k) / k`, and posed the problem of
establishing provable lower bounds at arbitrary lengths.

This module proves exact finite-length coupling and contracting-block periodic residue-rate bounds
for the `2-3-∞` diagnostic:

1. **Universal `(2, 3)`-Adic Coupling and No-Wraparound Subsumption Law
   (`kramer_two_three_subsumption_law`)**:
   For *every* finite exponent code `C` of length `k ≥ 1`, whenever `r_k` lies outside the top
   `2^{-k}` slice (`2^k * r_k ≤ 2^{A_k} * (2^k - 1)`), no modulo-`3^k` wraparound occurs:
   `M_k` equals the exact integer affine endpoint `(3^k * r_k + B_k) / 2^{A_k}` identically,
   yielding the universal two-sided coupling
   `2^{k - A_k} * r_k < M_k / (3 / 2)^k < 2^{k - A_k} * r_k + 1`.
   Thus `3`-adic endpoint compatibility is algebraically subsumed once `r_k ≪ 2^{A_k - k}`, and
   conversely any `3`-adic incompatibility `M_k / (3 / 2)^k ≥ Λ > 1` forces
   `r_k > (Λ - 1) * 2^{A_k - k}`.
2. **Periodic Dichotomy and Residue-Rate Lower Bounds for Contracting Blocks (`3^y < 2^x`) vs.
   Expanding Blocks (`2^x < 3^y`) (`periodicCode_zero_one_phase_transition`,
   `periodicCode_nonIntegral_rate_lower_bounds`, `periodicCode_rate_lower_bounds_positivity`,
   `oneLetterExpandingCode_exact_startRate_log_two`)**:
   - *Expanding contrast*: Without the contracting condition `3^y < 2^x`, periodic codes populate
     `(0, log 3]`: repeating the one-letter expanding code `(1)` (`A_k = k`, `2^1 < 3^1`) gives
     `B_k = 3^k - 2^k` and `r_k = 2^k - 1`, whose start rate equals `log 2 ∈ (0, log 3]` at every
     length `k ≥ 1` (`oneLetterExpandingCode_exact_startRate_log_two`).
   - *Contracting periodic blocks (`3^y < 2^x`)*: For the `m`-fold periodic repetition `w^m`
     (`k = m y`, `A_k = m x`) of any odd-anchored contracting pattern `P : CyclePattern 3`
     (`3^y < 2^x`), either `(2^x - 3^y) ∣ C_3(P)` (an integral cycle `n₀`, so `r_{m y} = M_{m y} = n₀`
     stabilizes for `n₀ < 2^{m x}`, `n₀ ≤ 3^{m y}` and both rates tend to `0`), or
     `¬ ((2^x - 3^y) ∣ C_3(P))` (a non-integral ghost cycle), in which case
     `(2^x - 3^y) * r_{m y} ≥ 2^{m x} + C_3(P)` (for `m ≥ 2`) and
     `(2^x - 3^y) * M_{m y} ≥ 3^{m y} + C_3(P)` (whenever `C_3(P) < 3^{m y}`). Consequently, for
     `m ≥ 2` under `C_3(P) < 3^{m y}`,
     `ρ_r(m y) > (x / y) log 2 - log(2^x - 3^y) / (m y)` (strictly positive for every `m ≥ 2` and
     converging to `(x / y) log 2 > log 3`) and
     `ρ_M(m y) > log 2 - log(2^x - 3^y) / (m y)` (converging to `log 2`, and *eventually* positive:
     strictly positive iff `2^x - 3^y < 2^{m y}`, while negative for small `m` when
     `2^x - 3^y > 2^{m y}`, e.g. `log 2 - (log 13) / 2 < 0` at `(x, y, m) = (4, 1, 2)`).
-/

namespace TruthMines.CollatzGhostCyclesAndAdicBarriers

section FiniteExponentCodesAndSubsumption

/-- Finite accelerated `3 n + 1` exponent code of length `k ≥ 1` with cumulative halvings
`0 = A 0 < A 1 < ... < A k` (`arXiv:2607.10041v1` §3). -/
structure FiniteExponentCode where
  k : ℕ
  A : ℕ → ℕ
  k_pos : 1 ≤ k
  A_zero : A 0 = 0
  strictMono_on : ∀ j < k, A j < A (j + 1)

/-- Additive offset `B_k = ∑_{j = 0}^{k - 1} 3^{k - 1 - j} 2^{A_j}` of `C : FiniteExponentCode`. -/
def codeOffsetNat (C : FiniteExponentCode) : ℕ :=
  prefixKernelNat 3 C.k C.A

theorem codeOffsetNat_pos (C : FiniteExponentCode) : 0 < codeOffsetNat C := by
  unfold codeOffsetNat prefixKernelNat
  have h0_mem : (0 : ℕ) ∈ Finset.range C.k := Finset.mem_range.mpr C.k_pos
  have hterm : 0 < 3 ^ (C.k - 1 - 0) * 2 ^ (C.A 0) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun j => 3 ^ (C.k - 1 - j) * 2 ^ (C.A j))
      (fun _ _ => Nat.zero_le _) h0_mem)

theorem k_le_A_k (C : FiniteExponentCode) : C.k ≤ C.A C.k := by
  have hstep : ∀ j ≤ C.k, j ≤ C.A j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := C.strictMono_on j (by omega)
      omega
  exact hstep C.k le_rfl

theorem codeOffsetNat_le (C : FiniteExponentCode) :
    codeOffsetNat C ≤ 2 ^ (C.A C.k - C.k) * (3 ^ C.k - 2 ^ C.k) :=
  prefixKernelNat_three_le C.k C.A C.strictMono_on

/-- Kramer's `2`-adic start representative specification `r_k ∈ [0, 2^{A_k})` with
`2^{A_k} ∣ (3^k * r_k + B_k)` (`arXiv:2607.10041v1` §3.2). -/
def IsTwoAdicStartRep (C : FiniteExponentCode) (r : ℕ) : Prop :=
  r < 2 ^ (C.A C.k) ∧ 2 ^ (C.A C.k) ∣ (3 ^ C.k * r + codeOffsetNat C)

/-- Kramer's `3`-adic endpoint representative specification `M_k ∈ [1, 3^k]` with
`3^k ∣ (2^{A_k} * M_k - B_k)` (`arXiv:2607.10041v1` §3.3). -/
def IsThreeAdicEndRep (C : FiniteExponentCode) (M : ℕ) : Prop :=
  1 ≤ M ∧ M ≤ 3 ^ C.k ∧
    ((3 ^ C.k : ℕ) : ℤ) ∣ (((2 ^ (C.A C.k) * M : ℕ) : ℤ) - (codeOffsetNat C : ℤ))

/-- Existence and uniqueness of `r_k` satisfying `IsTwoAdicStartRep C r_k`. -/
theorem existsUnique_twoAdicStartRep (C : FiniteExponentCode) :
    ∃! r : ℕ, IsTwoAdicStartRep C r := by
  let D : ℕ := 2 ^ (C.A C.k)
  have hD_pos : (0 : ℤ) < (D : ℤ) := by dsimp [D]; positivity
  have hcop : Nat.Coprime (3 ^ C.k) D :=
    Nat.Coprime.pow C.k (C.A C.k) (by decide : Nat.Coprime 3 2)
  have hbez := Nat.gcd_eq_gcd_ab (3 ^ C.k) D
  rw [hcop] at hbez
  let inv3 : ℤ := Nat.gcdA (3 ^ C.k) D
  let raw : ℤ := (- (inv3 * (codeOffsetNat C : ℤ))) % (D : ℤ)
  have hraw_nn : 0 ≤ raw := Int.emod_nonneg _ hD_pos.ne'
  have hraw_lt : raw < (D : ℤ) := Int.emod_lt_of_pos _ hD_pos
  let r₀ : ℕ := raw.toNat
  have hr₀_Z : (r₀ : ℤ) = raw := Int.toNat_of_nonneg hraw_nn
  have hr₀_lt : r₀ < D := by
    have : (r₀ : ℤ) < (D : ℤ) := by rwa [hr₀_Z]
    exact_mod_cast this
  have hr₀_dvd : D ∣ (3 ^ C.k * r₀ + codeOffsetNat C) := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    have hmod : (D : ℤ) ∣ (raw - (- (inv3 * (codeOffsetNat C : ℤ)))) := by
      dsimp [raw]
      refine ⟨- ((- (inv3 * (codeOffsetNat C : ℤ))) / (D : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod (- (inv3 * (codeOffsetNat C : ℤ))) (D : ℤ)
      linarith
    have h1 : (3 : ℤ) ^ C.k * inv3 = 1 - (D : ℤ) * Nat.gcdB (3 ^ C.k) D := by
      have hb : (1 : ℤ) = ((3 ^ C.k : ℕ) : ℤ) * inv3 + (D : ℤ) * Nat.gcdB (3 ^ C.k) D := by
        simpa [inv3] using hbez
      push_cast at hb
      linarith
    rcases hmod with ⟨q, hq⟩
    rw [hr₀_Z]
    have hcalc :
        (3 : ℤ) ^ C.k * raw + (codeOffsetNat C : ℤ) =
          (D : ℤ) * ((3 : ℤ) ^ C.k * q + Nat.gcdB (3 ^ C.k) D * (codeOffsetNat C : ℤ)) := by
      have hraw_eq : raw = - (inv3 * (codeOffsetNat C : ℤ)) + (D : ℤ) * q := by linarith
      rw [hraw_eq]
      calc
        (3 : ℤ) ^ C.k * (-(inv3 * (codeOffsetNat C : ℤ)) + (D : ℤ) * q) + (codeOffsetNat C : ℤ)
          = (1 - ((3 : ℤ) ^ C.k * inv3)) * (codeOffsetNat C : ℤ) +
              (D : ℤ) * ((3 : ℤ) ^ C.k * q) := by ring
        _ = ((D : ℤ) * Nat.gcdB (3 ^ C.k) D) * (codeOffsetNat C : ℤ) +
              (D : ℤ) * ((3 : ℤ) ^ C.k * q) := by rw [h1]; ring
        _ = (D : ℤ) * ((3 : ℤ) ^ C.k * q + Nat.gcdB (3 ^ C.k) D * (codeOffsetNat C : ℤ)) := by
            ring
    exact ⟨_, hcalc⟩
  refine ⟨r₀, ⟨hr₀_lt, hr₀_dvd⟩, fun r ⟨hr_lt, hr_dvd⟩ => ?_⟩
  have hZ1 := Int.natCast_dvd_natCast.mpr hr_dvd
  have hZ0 := Int.natCast_dvd_natCast.mpr hr₀_dvd
  have hdiff : (D : ℤ) ∣ (3 : ℤ) ^ C.k * ((r : ℤ) - (r₀ : ℤ)) := by
    have hs := dvd_sub hZ1 hZ0
    have halg : ((3 ^ C.k * r + codeOffsetNat C : ℕ) : ℤ) -
        ((3 ^ C.k * r₀ + codeOffsetNat C : ℕ) : ℤ) =
        (3 : ℤ) ^ C.k * ((r : ℤ) - (r₀ : ℤ)) := by push_cast; ring
    rwa [halg] at hs
  have hcopZ : IsCoprime (D : ℤ) ((3 : ℤ) ^ C.k) := by
    simpa using hcop.symm.isCoprime
  rcases hcopZ.dvd_of_dvd_mul_left hdiff with ⟨t, ht⟩
  have ht0 : t = 0 := by
    by_contra htnz
    rcases lt_or_gt_of_ne htnz with hneg | hpos
    · have ht1 : t ≤ -1 := by omega
      have : (D : ℤ) * t ≤ (D : ℤ) * (-1) := mul_le_mul_of_nonneg_left ht1 (by positivity)
      omega
    · have ht1 : 1 ≤ t := by omega
      have : (D : ℤ) * 1 ≤ (D : ℤ) * t := mul_le_mul_of_nonneg_left ht1 (by positivity)
      omega
  rw [ht0, mul_zero] at ht
  omega

/-- Existence and uniqueness of `M_k` satisfying `IsThreeAdicEndRep C M_k`. -/
theorem existsUnique_threeAdicEndRep (C : FiniteExponentCode) :
    ∃! M : ℕ, IsThreeAdicEndRep C M := by
  let Q : ℕ := 3 ^ C.k
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by dsimp [Q]; positivity
  have hcop : Nat.Coprime (2 ^ (C.A C.k)) Q :=
    Nat.Coprime.pow (C.A C.k) C.k (by decide : Nat.Coprime 2 3)
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ (C.A C.k)) Q
  rw [hcop] at hbez
  let inv2 : ℤ := Nat.gcdA (2 ^ (C.A C.k)) Q
  let raw : ℤ := (inv2 * (codeOffsetNat C : ℤ) - 1) % (Q : ℤ)
  have hraw_nn : 0 ≤ raw := Int.emod_nonneg _ hQ_pos.ne'
  have hraw_lt : raw < (Q : ℤ) := Int.emod_lt_of_pos _ hQ_pos
  let M₀ : ℕ := raw.toNat + 1
  have hM₀_Z : (M₀ : ℤ) = raw + 1 := by
    dsimp [M₀]
    rw [Int.toNat_of_nonneg hraw_nn]
  have hM₀_ge1 : 1 ≤ M₀ := by dsimp [M₀]; omega
  have hM₀_le : M₀ ≤ Q := by
    have : (M₀ : ℤ) ≤ (Q : ℤ) := by rw [hM₀_Z]; omega
    exact_mod_cast this
  have hM₀_dvd : (Q : ℤ) ∣ (((2 ^ (C.A C.k) * M₀ : ℕ) : ℤ) - (codeOffsetNat C : ℤ)) := by
    have hmod : (Q : ℤ) ∣ ((raw + 1) - inv2 * (codeOffsetNat C : ℤ)) := by
      dsimp [raw]
      refine ⟨- ((inv2 * (codeOffsetNat C : ℤ) - 1) / (Q : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod (inv2 * (codeOffsetNat C : ℤ) - 1) (Q : ℤ)
      linarith
    have h1 : (2 : ℤ) ^ (C.A C.k) * inv2 = 1 - (Q : ℤ) * Nat.gcdB (2 ^ (C.A C.k)) Q := by
      have hb : (1 : ℤ) = ((2 ^ (C.A C.k) : ℕ) : ℤ) * inv2 +
          (Q : ℤ) * Nat.gcdB (2 ^ (C.A C.k)) Q := by
        simpa [inv2] using hbez
      push_cast at hb
      linarith
    rcases hmod with ⟨t, ht⟩
    push_cast
    rw [hM₀_Z]
    have hraw1 : raw + 1 = inv2 * (codeOffsetNat C : ℤ) + (Q : ℤ) * t := by linarith
    rw [hraw1]
    refine ⟨(2 : ℤ) ^ (C.A C.k) * t - Nat.gcdB (2 ^ (C.A C.k)) Q * (codeOffsetNat C : ℤ), ?_⟩
    calc
      (2 : ℤ) ^ (C.A C.k) * (inv2 * (codeOffsetNat C : ℤ) + (Q : ℤ) * t) - (codeOffsetNat C : ℤ)
        = (((2 : ℤ) ^ (C.A C.k) * inv2) - 1) * (codeOffsetNat C : ℤ) +
            (Q : ℤ) * ((2 : ℤ) ^ (C.A C.k) * t) := by ring
      _ = (- ((Q : ℤ) * Nat.gcdB (2 ^ (C.A C.k)) Q)) * (codeOffsetNat C : ℤ) +
            (Q : ℤ) * ((2 : ℤ) ^ (C.A C.k) * t) := by rw [h1]; ring
      _ = (Q : ℤ) *
            ((2 : ℤ) ^ (C.A C.k) * t - Nat.gcdB (2 ^ (C.A C.k)) Q * (codeOffsetNat C : ℤ)) := by
          ring
  refine ⟨M₀, ⟨hM₀_ge1, hM₀_le, hM₀_dvd⟩, fun M ⟨hM1, hM_le, hM_dvd⟩ => ?_⟩
  have hdiff : (Q : ℤ) ∣ (2 : ℤ) ^ (C.A C.k) * ((M : ℤ) - (M₀ : ℤ)) := by
    have hs := dvd_sub hM_dvd hM₀_dvd
    have halg : (((2 ^ (C.A C.k) * M : ℕ) : ℤ) - (codeOffsetNat C : ℤ)) -
        (((2 ^ (C.A C.k) * M₀ : ℕ) : ℤ) - (codeOffsetNat C : ℤ)) =
        (2 : ℤ) ^ (C.A C.k) * ((M : ℤ) - (M₀ : ℤ)) := by push_cast; ring
    rwa [halg] at hs
  have hcopZ : IsCoprime (Q : ℤ) ((2 : ℤ) ^ (C.A C.k)) := by
    simpa using hcop.symm.isCoprime
  rcases hcopZ.dvd_of_dvd_mul_left hdiff with ⟨t, ht⟩
  have ht0 : t = 0 := by
    by_contra htnz
    rcases lt_or_gt_of_ne htnz with hneg | hpos
    · have ht1 : t ≤ -1 := by omega
      have : (Q : ℤ) * t ≤ (Q : ℤ) * (-1) := mul_le_mul_of_nonneg_left ht1 (by positivity)
      omega
    · have ht1 : 1 ≤ t := by omega
      have : (Q : ℤ) * 1 ≤ (Q : ℤ) * t := mul_le_mul_of_nonneg_left ht1 (by positivity)
      omega
  rw [ht0, mul_zero] at ht
  omega

/-- **Universal `(2, 3)`-Adic Coupling and No-Wraparound Subsumption Law**:
for *every* finite exponent code `C : FiniteExponentCode` and its canonical representatives `r`
(`IsTwoAdicStartRep C r`) and `M` (`IsThreeAdicEndRep C M`), the exact integer quotient
`u := (3 ^ C.k * r + codeOffsetNat C) / 2 ^ (C.A C.k)` satisfies `M ≤ u` unconditionally; and
whenever `2 ^ C.k * r ≤ 2 ^ (C.A C.k) * (2 ^ C.k - 1)` (every code outside the top `2^{-k}` slice),
**`M = u` identically** (`2 ^ (C.A C.k) * M = 3 ^ C.k * r + codeOffsetNat C`), yielding the sharp
two-sided coupling
`2 ^ (C.k : ℤ) * (r : ℝ) / 2 ^ (C.A C.k) < (M : ℝ) / (3 / 2 : ℝ) ^ C.k` and
`(M : ℝ) / (3 / 2 : ℝ) ^ C.k < 2 ^ (C.k : ℤ) * (r : ℝ) / 2 ^ (C.A C.k) + 1`. -/
theorem kramer_two_three_subsumption_law (C : FiniteExponentCode) {r M : ℕ}
    (hr : IsTwoAdicStartRep C r) (hM : IsThreeAdicEndRep C M) :
    let u := (3 ^ C.k * r + codeOffsetNat C) / 2 ^ (C.A C.k)
    2 ^ (C.A C.k) * u = 3 ^ C.k * r + codeOffsetNat C ∧
      M ≤ u ∧
      (2 ^ C.k * r ≤ 2 ^ (C.A C.k) * (2 ^ C.k - 1) →
        M = u ∧
        2 ^ (C.A C.k) * M = 3 ^ C.k * r + codeOffsetNat C ∧
        (2 : ℝ) ^ C.k * (r : ℝ) / (2 : ℝ) ^ (C.A C.k) <
          (M : ℝ) / ((3 : ℝ) / 2) ^ C.k ∧
        (M : ℝ) / ((3 : ℝ) / 2) ^ C.k <
          (2 : ℝ) ^ C.k * (r : ℝ) / (2 : ℝ) ^ (C.A C.k) + 1) := by
  intro u
  have hu_eq : 2 ^ (C.A C.k) * u = 3 ^ C.k * r + codeOffsetNat C :=
    Nat.mul_div_cancel' hr.2
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hz | hpos
    · have h0 : 2 ^ (C.A C.k) * u = 0 := by rw [hz, mul_zero]
      rw [hu_eq] at h0
      have := codeOffsetNat_pos C
      omega
    · exact hpos
  -- Prove `3^k ∣ (u - M)` in `ℤ`:
  have hdvd_uM : ((3 ^ C.k : ℕ) : ℤ) ∣ ((u : ℤ) - (M : ℤ)) := by
    have hu_dvd : ((3 ^ C.k : ℕ) : ℤ) ∣ (((2 ^ (C.A C.k) * u : ℕ) : ℤ) - (codeOffsetNat C : ℤ)) :=
      ⟨(r : ℤ), by rw [hu_eq]; push_cast; ring⟩
    have hdiff := dvd_sub hu_dvd hM.2.2
    have halg : (((2 ^ (C.A C.k) * u : ℕ) : ℤ) - (codeOffsetNat C : ℤ)) -
        (((2 ^ (C.A C.k) * M : ℕ) : ℤ) - (codeOffsetNat C : ℤ)) =
        (2 : ℤ) ^ (C.A C.k) * ((u : ℤ) - (M : ℤ)) := by push_cast; ring
    rw [halg] at hdiff
    have hcop : Nat.Coprime (3 ^ C.k) (2 ^ (C.A C.k)) :=
      Nat.Coprime.pow C.k (C.A C.k) (by decide : Nat.Coprime 3 2)
    have hcopZ : IsCoprime ((3 ^ C.k : ℕ) : ℤ) ((2 : ℤ) ^ (C.A C.k)) := by
      simpa using hcop.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left hdiff
  have hM_le_u : M ≤ u := by
    rcases hdvd_uM with ⟨t, ht⟩
    have hM_le_3 : (M : ℤ) ≤ ((3 ^ C.k : ℕ) : ℤ) := Nat.cast_le.mpr hM.2.1
    have hu_ge1 : (1 : ℤ) ≤ (u : ℤ) := Nat.cast_le.mpr hu_pos
    have h3_pos : (0 : ℤ) < ((3 ^ C.k : ℕ) : ℤ) := by positivity
    have ht_nn : 0 ≤ t := by
      by_contra ht_lt
      have ht1 : t ≤ -1 := by omega
      have hmul_le : ((3 ^ C.k : ℕ) : ℤ) * t ≤ ((3 ^ C.k : ℕ) : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left ht1 (le_of_lt h3_pos)
      linarith
    have hdiff_nn : 0 ≤ (u : ℤ) - (M : ℤ) := by
      rw [ht]
      exact mul_nonneg (le_of_lt h3_pos) ht_nn
    exact Nat.cast_le (α := ℤ).mp (by linarith)
  refine ⟨hu_eq, hM_le_u, fun hslice => ?_⟩
  have hk_le_A : C.k ≤ C.A C.k := k_le_A_k C
  have hpow_split : 2 ^ (C.A C.k) = 2 ^ (C.A C.k - C.k) * 2 ^ C.k := by
    rw [← pow_add]
    congr 1
    omega
  have hr_le_cap : r ≤ 2 ^ (C.A C.k - C.k) * (2 ^ C.k - 1) := by
    have h2k_pos : 0 < 2 ^ C.k := Nat.pow_pos (by decide)
    have hmul : r * 2 ^ C.k ≤ (2 ^ (C.A C.k - C.k) * (2 ^ C.k - 1)) * 2 ^ C.k := by
      calc
        r * 2 ^ C.k = 2 ^ C.k * r := mul_comm _ _
        _ ≤ 2 ^ (C.A C.k) * (2 ^ C.k - 1) := hslice
        _ = (2 ^ (C.A C.k - C.k) * (2 ^ C.k - 1)) * 2 ^ C.k := by rw [hpow_split]; ring
    exact Nat.le_of_mul_le_mul_right hmul h2k_pos
  have hu_lt_3k : u < 3 ^ C.k := by
    have hB_le := codeOffsetNat_le C
    have h1_le_2k : 1 ≤ 2 ^ C.k := Nat.one_le_pow _ 2 (by decide)
    have h2k_le_3k : 2 ^ C.k ≤ 3 ^ C.k := Nat.pow_le_pow_left (by decide) C.k
    have h1_le_3k : 1 ≤ 3 ^ C.k := le_trans h1_le_2k h2k_le_3k
    have hsum_ub : 3 ^ C.k * r + codeOffsetNat C ≤ 2 ^ (C.A C.k) * (3 ^ C.k - 1) := by
      calc
        3 ^ C.k * r + codeOffsetNat C
          ≤ 3 ^ C.k * (2 ^ (C.A C.k - C.k) * (2 ^ C.k - 1)) +
              2 ^ (C.A C.k - C.k) * (3 ^ C.k - 2 ^ C.k) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hr_le_cap) hB_le
        _ = 2 ^ (C.A C.k) * (3 ^ C.k - 1) := by
            -- Prove in `ℤ` to handle `ℕ` subtraction cleanly:
            apply Nat.cast_injective (R := ℤ)
            push_cast [Nat.cast_sub h1_le_2k, Nat.cast_sub h2k_le_3k, Nat.cast_sub h1_le_3k]
            have hpsZ : (2 : ℤ) ^ (C.A C.k) = (2 : ℤ) ^ (C.A C.k - C.k) * (2 : ℤ) ^ C.k := by
              exact_mod_cast hpow_split
            rw [hpsZ]
            ring
    rw [← hu_eq] at hsum_ub
    have h2A_pos : 0 < 2 ^ (C.A C.k) := Nat.pow_pos (by decide)
    have hu_le : u ≤ 3 ^ C.k - 1 := Nat.le_of_mul_le_mul_left hsum_ub h2A_pos
    exact lt_of_le_of_lt hu_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  have hM_eq_u : M = u := by
    rcases hdvd_uM with ⟨t, ht⟩
    have hu_Z : (u : ℤ) < ((3 ^ C.k : ℕ) : ℤ) := Nat.cast_lt.mpr hu_lt_3k
    have hM_Z1 : (1 : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr hM.1
    have hM_le_uZ : (M : ℤ) ≤ (u : ℤ) := Nat.cast_le.mpr hM_le_u
    have h3_pos : (0 : ℤ) < ((3 ^ C.k : ℕ) : ℤ) := by positivity
    have ht0 : t = 0 := by
      by_contra htnz
      rcases lt_or_gt_of_ne htnz with hneg | hpos
      · have ht1 : t ≤ -1 := by omega
        have : ((3 ^ C.k : ℕ) : ℤ) * t ≤ ((3 ^ C.k : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left ht1 (le_of_lt h3_pos)
        linarith
      · have ht1 : 1 ≤ t := by omega
        have : ((3 ^ C.k : ℕ) : ℤ) * 1 ≤ ((3 ^ C.k : ℕ) : ℤ) * t :=
          mul_le_mul_of_nonneg_left ht1 (le_of_lt h3_pos)
        linarith
    rw [ht0, mul_zero] at ht
    exact Nat.cast_injective (R := ℤ) (by linarith)
  have hM_mul : 2 ^ (C.A C.k) * M = 3 ^ C.k * r + codeOffsetNat C := by
    rwa [hM_eq_u]
  refine ⟨hM_eq_u, hM_mul, ?_, ?_⟩
  · -- Lower inequality: `2^k * r / 2^{A_k} < M / (3/2)^k`
    have hB_pos : (0 : ℝ) < (codeOffsetNat C : ℝ) := by exact_mod_cast codeOffsetNat_pos C
    have h2A_pos : (0 : ℝ) < (2 : ℝ) ^ (C.A C.k) := by positivity
    have h32_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ C.k := by positivity
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ C.k := by positivity
    have hMR : (2 : ℝ) ^ (C.A C.k) * (M : ℝ) = (3 : ℝ) ^ C.k * (r : ℝ) + (codeOffsetNat C : ℝ) := by
      exact_mod_cast hM_mul
    rw [div_lt_div_iff₀ h2A_pos h32_pos]
    have h32_rew : ((3 : ℝ) / 2) ^ C.k = (3 : ℝ) ^ C.k / (2 : ℝ) ^ C.k := div_pow 3 2 C.k
    rw [h32_rew]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ C.k := by positivity
    have hlhs : (2 : ℝ) ^ C.k * (r : ℝ) * ((3 : ℝ) ^ C.k / (2 : ℝ) ^ C.k) =
        (3 : ℝ) ^ C.k * (r : ℝ) := by
      field_simp [h2k_pos.ne']
    rw [hlhs, mul_comm (M : ℝ), hMR]
    linarith
  · -- Upper inequality: `M / (3/2)^k < 2^k * r / 2^{A_k} + 1`
    have hB_lt : (codeOffsetNat C : ℝ) < (2 : ℝ) ^ (C.A C.k - C.k) * (3 : ℝ) ^ C.k := by
      have hle_nat := codeOffsetNat_le C
      have h2k_posNat : 0 < 2 ^ C.k := Nat.pow_pos (by decide)
      have h2k_le_3k : 2 ^ C.k ≤ 3 ^ C.k := Nat.pow_le_pow_left (by decide) C.k
      have hlt_nat : codeOffsetNat C < 2 ^ (C.A C.k - C.k) * 3 ^ C.k := by
        have hlt_diff : 3 ^ C.k - 2 ^ C.k < 3 ^ C.k := by omega
        exact lt_of_le_of_lt hle_nat
          (Nat.mul_lt_mul_of_pos_left hlt_diff (Nat.pow_pos (by decide)))
      exact_mod_cast hlt_nat
    have hpsR : (2 : ℝ) ^ (C.A C.k) = (2 : ℝ) ^ (C.A C.k - C.k) * (2 : ℝ) ^ C.k := by
      exact_mod_cast hpow_split
    have h2A_pos : (0 : ℝ) < (2 : ℝ) ^ (C.A C.k) := by positivity
    have h32_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ C.k := by positivity
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ C.k := by positivity
    have hMR : (2 : ℝ) ^ (C.A C.k) * (M : ℝ) = (3 : ℝ) ^ C.k * (r : ℝ) + (codeOffsetNat C : ℝ) := by
      exact_mod_cast hM_mul
    rw [div_lt_iff₀ h32_pos]
    have h32_rew : ((3 : ℝ) / 2) ^ C.k = (3 : ℝ) ^ C.k / (2 : ℝ) ^ C.k := div_pow 3 2 C.k
    rw [h32_rew]
    have hrhs :
        ((2 : ℝ) ^ C.k * (r : ℝ) / (2 : ℝ) ^ (C.A C.k) + 1) *
          ((3 : ℝ) ^ C.k / (2 : ℝ) ^ C.k) =
        ((3 : ℝ) ^ C.k * (r : ℝ) + (2 : ℝ) ^ (C.A C.k - C.k) * (3 : ℝ) ^ C.k) /
          (2 : ℝ) ^ (C.A C.k) := by
      rw [hpsR]
      field_simp [h2k_pos.ne']
    rw [hrhs, lt_div_iff₀ h2A_pos, mul_comm (M : ℝ), hMR]
    linarith

end FiniteExponentCodesAndSubsumption

section PeriodicGhostCyclePhaseTransition

/-- The `m`-fold periodic repetition `w^m` (`k = m * P.y`, `A_{m y} = m * P.x`) of an odd-anchored
cycle-admissible pattern `P : CyclePattern 3`. -/
def periodicExponentCode (P : CyclePattern 3) (hanc : P.IsOddAnchored)
    {m : ℕ} (hm : 1 ≤ m) : FiniteExponentCode where
  k := m * P.y
  A := fun idx => (idx / P.y) * P.x + P.σ ⟨idx % P.y, Nat.mod_lt idx P.y_pos⟩
  k_pos := Nat.mul_pos hm P.y_pos
  A_zero := by
    simp only [Nat.zero_div, zero_mul, zero_add]
    have h0 : (⟨0 % P.y, Nat.mod_lt 0 P.y_pos⟩ : Fin P.y) = ⟨0, P.y_pos⟩ := by
      apply Fin.ext; simp
    rw [h0]
    exact hanc
  strictMono_on := fun j _ => by
    have hy_pos : 0 < P.y := P.y_pos
    have hj_eq : j = (j / P.y) * P.y + j % P.y := by
      have h := (Nat.div_add_mod j P.y).symm
      rw [mul_comm P.y (j / P.y)] at h
      exact h
    have hrj_lt : j % P.y < P.y := Nat.mod_lt j hy_pos
    by_cases hwrap : j % P.y + 1 < P.y
    · have hdiv1 : (j + 1) / P.y = j / P.y := by
        have h1 : j + 1 = (j % P.y + 1) + (j / P.y) * P.y := by omega
        rw [h1, Nat.add_mul_div_right _ _ hy_pos, Nat.div_eq_of_lt hwrap, zero_add]
      have hmod1 : (j + 1) % P.y = j % P.y + 1 := by
        have h1 : j + 1 = (j % P.y + 1) + (j / P.y) * P.y := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
      have hlt_σ : P.σ ⟨j % P.y, hrj_lt⟩ < P.σ ⟨(j + 1) % P.y, Nat.mod_lt (j + 1) hy_pos⟩ :=
        P.strictMono_σ (Fin.lt_def.mpr (by dsimp; omega))
      rw [hdiv1]
      exact Nat.add_lt_add_left hlt_σ _
    · have hrj_eq : j % P.y + 1 = P.y := by omega
      have hj1_eq : j + 1 = (j / P.y + 1) * P.y := by
        calc
          j + 1 = (j / P.y) * P.y + (j % P.y + 1) := by omega
          _ = (j / P.y) * P.y + P.y := by rw [hrj_eq]
          _ = (j / P.y + 1) * P.y := by ring
      have hdiv1 : (j + 1) / P.y = j / P.y + 1 := by
        rw [hj1_eq, Nat.mul_div_cancel _ hy_pos]
      have hmod1 : (j + 1) % P.y = 0 := by
        rw [hj1_eq, Nat.mul_mod_left]
      have h0 : (⟨(j + 1) % P.y, Nat.mod_lt (j + 1) hy_pos⟩ : Fin P.y) = ⟨0, P.y_pos⟩ := by
        apply Fin.ext; exact hmod1
      have hσ_lt : P.σ ⟨j % P.y, hrj_lt⟩ < P.x := P.σ_lt_x _
      rw [hdiv1, h0, (hanc : P.σ ⟨0, P.y_pos⟩ = 0), add_zero, add_mul, one_mul]
      exact Nat.add_lt_add_left hσ_lt _

theorem periodicExponentCode_A_end (P : CyclePattern 3) (hanc : P.IsOddAnchored)
    {m : ℕ} (hm : 1 ≤ m) :
    (periodicExponentCode P hanc hm).A ((periodicExponentCode P hanc hm).k) = m * P.x := by
  dsimp [periodicExponentCode]
  rw [Nat.mul_div_cancel _ P.y_pos]
  have h0 : (⟨(m * P.y) % P.y, Nat.mod_lt (m * P.y) P.y_pos⟩ : Fin P.y) = ⟨0, P.y_pos⟩ := by
    apply Fin.ext; exact Nat.mul_mod_left m P.y
  rw [h0, (hanc : P.σ ⟨0, P.y_pos⟩ = 0), add_zero]

/-- Telescoping geometric-series formula for the additive offset `B_{m y}` of `w^m`:
`(2^x - 3^y) * B_{m y} = C_3(P) * (2^{m x} - 3^{m y})`. -/
theorem codeOffsetNat_periodic_mul_denom (P : CyclePattern 3) (hanc : P.IsOddAnchored)
    {m : ℕ} (hm : 1 ≤ m) :
    cycleDenomInt 3 P * (codeOffsetNat (periodicExponentCode P hanc hm) : ℤ) =
      (cycleKernelNat 3 P : ℤ) * ((2 : ℤ) ^ (m * P.x) - (3 : ℤ) ^ (m * P.y)) := by
  -- Prove for all `t ≥ 1` that `prefixKernelNat 3 (t * P.y) A` satisfies the geometric sum:
  let A : ℕ → ℕ := fun idx => (idx / P.y) * P.x + P.σ ⟨idx % P.y, Nat.mod_lt idx P.y_pos⟩
  have hrec : ∀ t : ℕ,
      cycleDenomInt 3 P * (prefixKernelNat 3 (t * P.y) A : ℤ) =
        (cycleKernelNat 3 P : ℤ) * ((2 : ℤ) ^ (t * P.x) - (3 : ℤ) ^ (t * P.y)) := by
    intro t
    induction t with
    | zero =>
      simp [prefixKernelNat]
    | succ t ih =>
      have hsplit : (t + 1) * P.y = t * P.y + P.y := by ring
      have hpref_split :
          prefixKernelNat 3 ((t + 1) * P.y) A =
            3 ^ P.y * prefixKernelNat 3 (t * P.y) A +
              2 ^ (t * P.x) * cycleKernelNat 3 P := by
        unfold prefixKernelNat
        rw [hsplit, Finset.sum_range_add]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < t * P.y := Finset.mem_range.mp hj
          have hexp : t * P.y + P.y - 1 - j = P.y + (t * P.y - 1 - j) := by omega
          rw [hexp, pow_add]
          ring
        · rw [cycleKernelNat_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < P.y := Finset.mem_range.mp hr
          simp only [hr_lt, ↓reduceDIte]
          have hdiv : (t * P.y + r) / P.y = t := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.y_pos,
              Nat.div_eq_of_lt hr_lt, zero_add]
          have hmod : (t * P.y + r) % P.y = r := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hA : A (t * P.y + r) = t * P.x + P.σ ⟨r, hr_lt⟩ := by
            dsimp [A]
            have hfin : (⟨(t * P.y + r) % P.y, Nat.mod_lt (t * P.y + r) P.y_pos⟩ : Fin P.y) =
                ⟨r, hr_lt⟩ := Fin.ext hmod
            rw [hdiv, hfin]
          have hexp : t * P.y + P.y - 1 - (t * P.y + r) = P.y - 1 - r := by omega
          rw [hexp, hA, pow_add]
          ring
      have hZ_split : (prefixKernelNat 3 ((t + 1) * P.y) A : ℤ) =
          (3 : ℤ) ^ P.y * (prefixKernelNat 3 (t * P.y) A : ℤ) +
            (2 : ℤ) ^ (t * P.x) * (cycleKernelNat 3 P : ℤ) := by
        rw [hpref_split]; push_cast; rfl
      rw [hZ_split]
      have h2_succ : (2 : ℤ) ^ ((t + 1) * P.x) = (2 : ℤ) ^ (t * P.x) * (2 : ℤ) ^ P.x := by
        rw [← pow_add, add_mul, one_mul]
      have h3_succ : (3 : ℤ) ^ ((t + 1) * P.y) = (3 : ℤ) ^ (t * P.y) * (3 : ℤ) ^ P.y := by
        rw [← pow_add, add_mul, one_mul]
      rw [h2_succ, h3_succ]
      calc
        cycleDenomInt 3 P *
            ((3 : ℤ) ^ P.y * (prefixKernelNat 3 (t * P.y) A : ℤ) +
              (2 : ℤ) ^ (t * P.x) * (cycleKernelNat 3 P : ℤ))
          = (3 : ℤ) ^ P.y * (cycleDenomInt 3 P * (prefixKernelNat 3 (t * P.y) A : ℤ)) +
              ((2 : ℤ) ^ P.x - (3 : ℤ) ^ P.y) *
                ((2 : ℤ) ^ (t * P.x) * (cycleKernelNat 3 P : ℤ)) := by
            unfold cycleDenomInt; ring
        _ = (3 : ℤ) ^ P.y *
              ((cycleKernelNat 3 P : ℤ) * ((2 : ℤ) ^ (t * P.x) - (3 : ℤ) ^ (t * P.y))) +
              ((2 : ℤ) ^ P.x - (3 : ℤ) ^ P.y) *
                ((2 : ℤ) ^ (t * P.x) * (cycleKernelNat 3 P : ℤ)) := by rw [ih]
        _ = (cycleKernelNat 3 P : ℤ) *
              ((2 : ℤ) ^ (t * P.x) * (2 : ℤ) ^ P.x - (3 : ℤ) ^ (t * P.y) * (3 : ℤ) ^ P.y) := by
            ring
  exact hrec m

/-- Every odd-anchored pattern `P : CyclePattern 3` satisfies `cycleKernelNat 3 P < 2 ^ (2 * P.x)`. -/
theorem cycleKernelNat_three_lt_two_pow_two_x (P : CyclePattern 3) :
    cycleKernelNat 3 P < 2 ^ (2 * P.x) := by
  have h1 : cycleKernelNat 3 P ≤
      2 ^ (P.x - P.y) * (3 ^ P.y - 2 ^ P.y) := by
    let σext (j : ℕ) : ℕ := if hj : j < P.y then P.σ ⟨j, hj⟩ else P.x
    have hinc : ∀ k < P.y, σext k < σext (k + 1) := by
      intro k hk
      by_cases hk1 : k + 1 < P.y
      · simp only [σext, hk, hk1, ↓reduceDIte]
        exact P.strictMono_σ (Fin.lt_def.mpr (Nat.lt_succ_self k))
      · simp only [σext, hk, hk1, ↓reduceDIte]
        exact P.σ_lt_x ⟨k, hk⟩
    have hker_eq : cycleKernelNat 3 P = prefixKernelNat 3 P.y σext := by
      rw [cycleKernelNat_eq_sum_range]
      unfold prefixKernelNat
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < P.y := Finset.mem_range.mp hj
      simp [σext, hj']
    have hσy : σext P.y = P.x := by simp [σext]
    rw [hker_eq]
    simpa [hσy] using prefixKernelNat_three_le P.y σext hinc
  have hlt1 : 3 ^ P.y - 2 ^ P.y < 3 ^ P.y := by
    have : 0 < 2 ^ P.y := Nat.pow_pos (by decide)
    have : 2 ^ P.y ≤ 3 ^ P.y := Nat.pow_le_pow_left (by decide) P.y
    omega
  have hlt2 : 3 ^ P.y < 2 ^ P.x := P.pow_lt
  have hle_px : 2 ^ (P.x - P.y) ≤ 2 ^ P.x := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  calc
    cycleKernelNat 3 P ≤ 2 ^ (P.x - P.y) * (3 ^ P.y - 2 ^ P.y) := h1
    _ < 2 ^ P.x * 2 ^ P.x :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_px)
        (Nat.mul_lt_mul_of_pos_left (lt_trans hlt1 hlt2) (Nat.pow_pos (by decide)))
    _ = 2 ^ (2 * P.x) := by rw [← pow_add, two_mul]

/-- **Exact Zero-One Phase Transition for Periodic Ghost-Cycle Exponent Codes**:
for any odd-anchored `P : CyclePattern 3`, `m ≥ 1`, and canonical representatives `r` and `M` of
`periodicExponentCode P hanc hm`:
1. Both mirror-symmetric congruences hold:
   `2^(m x) ∣ ((2^x - 3^y) * r - C_3(P))` and `3^(m y) ∣ ((2^x - 3^y) * M - C_3(P))`.
2. **Integral Branch**: If `cycleDenomInt 3 P * n₀ = cycleKernelNat 3 P` (`n₀ ≥ 1`) with
   `n₀ < 2^(m x)` and `n₀ ≤ 3^(m y)`, then `r = n₀` and `M = n₀` stabilize identically.
3. **Non-Integral Ghost-Cycle Branch**: If `¬ (cycleDenomInt 3 P ∣ cycleKernelNat 3 P)`, then:
   - whenever `2 ≤ m`, `2 ^ (m * P.x) + cycleKernelNat 3 P ≤ (2 ^ P.x - 3 ^ P.y) * r`, and
   - whenever `cycleKernelNat 3 P < 3 ^ (m * P.y)`,
     `3 ^ (m * P.y) + cycleKernelNat 3 P ≤ (2 ^ P.x - 3 ^ P.y) * M`. -/
theorem periodicCode_zero_one_phase_transition (P : CyclePattern 3) (hanc : P.IsOddAnchored)
    {m : ℕ} (hm : 1 ≤ m) {r M : ℕ}
    (hr : IsTwoAdicStartRep (periodicExponentCode P hanc hm) r)
    (hM : IsThreeAdicEndRep (periodicExponentCode P hanc hm) M) :
    let D := cycleDenomInt 3 P
    let Ck := (cycleKernelNat 3 P : ℤ)
    ((2 : ℤ) ^ (m * P.x) ∣ (D * (r : ℤ) - Ck)) ∧
      ((3 : ℤ) ^ (m * P.y) ∣ (D * (M : ℤ) - Ck)) ∧
      (∀ n₀ : ℕ, 1 ≤ n₀ → D * (n₀ : ℤ) = Ck →
        n₀ < 2 ^ (m * P.x) → n₀ ≤ 3 ^ (m * P.y) → r = n₀ ∧ M = n₀) ∧
      (¬ (D ∣ Ck) →
        (2 ≤ m →
          (2 : ℤ) ^ (m * P.x) + Ck ≤ D * (r : ℤ)) ∧
        (cycleKernelNat 3 P < 3 ^ (m * P.y) →
          (3 : ℤ) ^ (m * P.y) + Ck ≤ D * (M : ℤ))) := by
  intro D Ck
  let code := periodicExponentCode P hanc hm
  have hk_eq : code.k = m * P.y := rfl
  have hA_eq : code.A code.k = m * P.x := periodicExponentCode_A_end P hanc hm
  have hgeom := codeOffsetNat_periodic_mul_denom P hanc hm
  -- 1. Mirror congruence modulo `2^(m x)`:
  have hdvd_2 : (2 : ℤ) ^ (m * P.x) ∣ (D * (r : ℤ) - Ck) := by
    have hr_dvdZ : (2 : ℤ) ^ (m * P.x) ∣
        ((3 : ℤ) ^ (m * P.y) * (r : ℤ) + (codeOffsetNat code : ℤ)) := by
      have h : 2 ^ (m * P.x) ∣ 3 ^ (m * P.y) * r + codeOffsetNat code := by
        have h' := hr.2
        change 2 ^ (code.A code.k) ∣ 3 ^ code.k * r + codeOffsetNat code at h'
        rwa [hA_eq, hk_eq] at h'
      have hZ := Int.natCast_dvd_natCast.mpr h
      push_cast at hZ
      exact hZ
    have hmulD : (2 : ℤ) ^ (m * P.x) ∣
        D * ((3 : ℤ) ^ (m * P.y) * (r : ℤ) + (codeOffsetNat code : ℤ)) :=
      dvd_mul_of_dvd_right hr_dvdZ D
    have hId :
        D * ((3 : ℤ) ^ (m * P.y) * (r : ℤ) + (codeOffsetNat code : ℤ)) =
          (2 : ℤ) ^ (m * P.x) * Ck + (3 : ℤ) ^ (m * P.y) * (D * (r : ℤ) - Ck) := by
      calc
        D * ((3 : ℤ) ^ (m * P.y) * (r : ℤ) + (codeOffsetNat code : ℤ))
          = (3 : ℤ) ^ (m * P.y) * D * (r : ℤ) + (D * (codeOffsetNat code : ℤ)) := by ring
        _ = (3 : ℤ) ^ (m * P.y) * D * (r : ℤ) +
              Ck * ((2 : ℤ) ^ (m * P.x) - (3 : ℤ) ^ (m * P.y)) := by exact congr_arg (_ + ·) hgeom
        _ = (2 : ℤ) ^ (m * P.x) * Ck + (3 : ℤ) ^ (m * P.y) * (D * (r : ℤ) - Ck) := by ring
    rw [hId] at hmulD
    have hdvd_3prod : (2 : ℤ) ^ (m * P.x) ∣ (3 : ℤ) ^ (m * P.y) * (D * (r : ℤ) - Ck) := by
      have hsub := dvd_sub hmulD (dvd_mul_right ((2 : ℤ) ^ (m * P.x)) Ck)
      have halg : ((2 : ℤ) ^ (m * P.x) * Ck + (3 : ℤ) ^ (m * P.y) * (D * (r : ℤ) - Ck)) -
          (2 : ℤ) ^ (m * P.x) * Ck =
          (3 : ℤ) ^ (m * P.y) * (D * (r : ℤ) - Ck) := by ring
      rwa [halg] at hsub
    have hcop : Nat.Coprime (2 ^ (m * P.x)) (3 ^ (m * P.y)) :=
      Nat.Coprime.pow (m * P.x) (m * P.y) (by decide : Nat.Coprime 2 3)
    have hcopZ : IsCoprime ((2 : ℤ) ^ (m * P.x)) ((3 : ℤ) ^ (m * P.y)) := by
      simpa using hcop.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left hdvd_3prod
  -- 2. Mirror congruence modulo `3^(m y)`:
  have hdvd_3 : (3 : ℤ) ^ (m * P.y) ∣ (D * (M : ℤ) - Ck) := by
    have hM_dvdZ : (3 : ℤ) ^ (m * P.y) ∣
        ((2 : ℤ) ^ (m * P.x) * (M : ℤ) - (codeOffsetNat code : ℤ)) := by
      have h := hM.2.2
      change ((3 ^ code.k : ℕ) : ℤ) ∣ (((2 ^ (code.A code.k) * M : ℕ) : ℤ) - (codeOffsetNat code : ℤ)) at h
      rw [hA_eq, hk_eq] at h
      push_cast at h
      exact h
    have hmulD : (3 : ℤ) ^ (m * P.y) ∣
        D * ((2 : ℤ) ^ (m * P.x) * (M : ℤ) - (codeOffsetNat code : ℤ)) :=
      dvd_mul_of_dvd_right hM_dvdZ D
    have hId :
        D * ((2 : ℤ) ^ (m * P.x) * (M : ℤ) - (codeOffsetNat code : ℤ)) =
          (2 : ℤ) ^ (m * P.x) * (D * (M : ℤ) - Ck) + (3 : ℤ) ^ (m * P.y) * Ck := by
      calc
        D * ((2 : ℤ) ^ (m * P.x) * (M : ℤ) - (codeOffsetNat code : ℤ))
          = (2 : ℤ) ^ (m * P.x) * D * (M : ℤ) - (D * (codeOffsetNat code : ℤ)) := by ring
        _ = (2 : ℤ) ^ (m * P.x) * D * (M : ℤ) -
              Ck * ((2 : ℤ) ^ (m * P.x) - (3 : ℤ) ^ (m * P.y)) := by exact congr_arg (_ - ·) hgeom
        _ = (2 : ℤ) ^ (m * P.x) * (D * (M : ℤ) - Ck) + (3 : ℤ) ^ (m * P.y) * Ck := by ring
    rw [hId] at hmulD
    have hdvd_2prod : (3 : ℤ) ^ (m * P.y) ∣ (2 : ℤ) ^ (m * P.x) * (D * (M : ℤ) - Ck) := by
      have hsub := dvd_sub hmulD (dvd_mul_right ((3 : ℤ) ^ (m * P.y)) Ck)
      have halg : ((2 : ℤ) ^ (m * P.x) * (D * (M : ℤ) - Ck) + (3 : ℤ) ^ (m * P.y) * Ck) -
          (3 : ℤ) ^ (m * P.y) * Ck =
          (2 : ℤ) ^ (m * P.x) * (D * (M : ℤ) - Ck) := by ring
      rwa [halg] at hsub
    have hcop : Nat.Coprime (3 ^ (m * P.y)) (2 ^ (m * P.x)) :=
      Nat.Coprime.pow (m * P.y) (m * P.x) (by decide : Nat.Coprime 3 2)
    have hcopZ : IsCoprime ((3 : ℤ) ^ (m * P.y)) ((2 : ℤ) ^ (m * P.x)) := by
      simpa using hcop.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left hdvd_2prod
  have hD_pos : 0 < D := cycleDenomInt_pos P
  refine ⟨hdvd_2, hdvd_3, ?_, ?_⟩
  · -- Integral stabilization `r = n₀ ∧ M = n₀`
    intro n₀ hn₀_ge1 hn₀_eq hn₀_lt2 hn₀_le3
    have hoddD : Odd D := odd_cycleDenomInt ⟨1, rfl⟩ P
    have hcopD2 : IsCoprime ((2 : ℤ) ^ (m * P.x)) D := by
      have hnot2 : ¬ ((2 : ℤ) ∣ D) := by
        rcases hoddD with ⟨t, ht⟩; rw [ht]; omega
      have hprime2 : Prime (2 : ℤ) := Int.prime_two
      exact (hprime2.coprime_iff_not_dvd.mpr hnot2).pow_left
    have hcopD3 : IsCoprime ((3 : ℤ) ^ (m * P.y)) D := by
      have hnot3 : ¬ ((3 : ℤ) ∣ D) := by
        intro hd3
        have h3_dvd_3y : (3 : ℤ) ∣ (3 : ℤ) ^ P.y := dvd_pow_self 3 (by have := P.y_pos; omega)
        have h3_dvd_2x : (3 : ℤ) ∣ (2 : ℤ) ^ P.x := by
          have := dvd_add hd3 h3_dvd_3y
          have heq : D + (3 : ℤ) ^ P.y = (2 : ℤ) ^ P.x := by dsimp [D, cycleDenomInt]; ring
          rwa [heq] at this
        have hcop32 : IsCoprime (3 : ℤ) ((2 : ℤ) ^ P.x) := by
          simpa using (Nat.Coprime.pow_right P.x (by decide : Nat.Coprime 3 2)).isCoprime
        have h3_unit : IsUnit (3 : ℤ) := isUnit_of_dvd_one (hcop32.dvd_of_dvd_mul_right (by simpa using h3_dvd_2x))
        rcases Int.isUnit_iff.mp h3_unit with h | h <;> omega
      have hprime3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
      exact (hprime3.coprime_iff_not_dvd.mpr hnot3).pow_left
    constructor
    · have hr_lt2 : r < 2 ^ (m * P.x) := by
        have := hr.1; rwa [hA_eq] at this
      have hdvd_diff : (2 : ℤ) ^ (m * P.x) ∣ D * ((r : ℤ) - (n₀ : ℤ)) := by
        have : D * ((r : ℤ) - (n₀ : ℤ)) = D * (r : ℤ) - Ck := by rw [← hn₀_eq]; ring
        rwa [this]
      rcases hcopD2.dvd_of_dvd_mul_left hdvd_diff with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra htnz
        rcases lt_or_gt_of_ne htnz with hneg | hpos
        · have : (2 : ℤ) ^ (m * P.x) * t ≤ - (2 : ℤ) ^ (m * P.x) := by
            exact le_trans (mul_le_mul_of_nonneg_left (by omega : t ≤ -1) (by positivity)) (by ring_nf; exact le_rfl)
          have hr_nn : (0 : ℤ) ≤ (r : ℤ) := by positivity
          have hn₀_Z : (n₀ : ℤ) < (2 : ℤ) ^ (m * P.x) := by exact_mod_cast hn₀_lt2
          linarith
        · have : (2 : ℤ) ^ (m * P.x) ≤ (2 : ℤ) ^ (m * P.x) * t := by
            exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left (by omega : 1 ≤ t) (by positivity))
          have hn₀_nn : (0 : ℤ) ≤ (n₀ : ℤ) := by positivity
          have hr_Z : (r : ℤ) < (2 : ℤ) ^ (m * P.x) := by exact_mod_cast hr_lt2
          linarith
      rw [ht0, mul_zero] at ht; omega
    · have hM_le3 : M ≤ 3 ^ (m * P.y) := by
        have := hM.2.1; rwa [hk_eq] at this
      have hM_ge1 : 1 ≤ M := hM.1
      have hdvd_diff : (3 : ℤ) ^ (m * P.y) ∣ D * ((M : ℤ) - (n₀ : ℤ)) := by
        have : D * ((M : ℤ) - (n₀ : ℤ)) = D * (M : ℤ) - Ck := by rw [← hn₀_eq]; ring
        rwa [this]
      rcases hcopD3.dvd_of_dvd_mul_left hdvd_diff with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra htnz
        rcases lt_or_gt_of_ne htnz with hneg | hpos
        · have : (3 : ℤ) ^ (m * P.y) * t ≤ - (3 : ℤ) ^ (m * P.y) := by
            exact le_trans (mul_le_mul_of_nonneg_left (by omega : t ≤ -1) (by positivity)) (by ring_nf; exact le_rfl)
          have hM_Z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_ge1
          have hn₀_Z : (n₀ : ℤ) ≤ (3 : ℤ) ^ (m * P.y) := by exact_mod_cast hn₀_le3
          linarith
        · have : (3 : ℤ) ^ (m * P.y) ≤ (3 : ℤ) ^ (m * P.y) * t := by
            exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left (by omega : 1 ≤ t) (by positivity))
          have hn₀_Z : (1 : ℤ) ≤ (n₀ : ℤ) := by exact_mod_cast hn₀_ge1
          have hM_Z : (M : ℤ) ≤ (3 : ℤ) ^ (m * P.y) := by exact_mod_cast hM_le3
          linarith
      rw [ht0, mul_zero] at ht; omega
  · -- Non-integral lower bounds
    intro hnot_dvd
    constructor
    · intro hm2
      rcases hdvd_2 with ⟨q2, hq2⟩
      have hCk_lt : Ck < (2 : ℤ) ^ (m * P.x) := by
        have h1 := cycleKernelNat_three_lt_two_pow_two_x P
        have h2 : 2 ^ (2 * P.x) ≤ 2 ^ (m * P.x) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right P.x hm2)
        have hlt_nat := lt_of_lt_of_le h1 h2
        have hZ : (cycleKernelNat 3 P : ℤ) < ((2 ^ (m * P.x) : ℕ) : ℤ) := by exact_mod_cast hlt_nat
        push_cast at hZ
        exact hZ
      have hq2_ge1 : 1 ≤ q2 := by
        by_contra hlt1
        rcases lt_or_eq_of_le (by omega : q2 ≤ 0) with hneg | hzero
        · have hle_neg : (2 : ℤ) ^ (m * P.x) * q2 ≤ - (2 : ℤ) ^ (m * P.x) := by
            exact le_trans (mul_le_mul_of_nonneg_left (by omega : q2 ≤ -1) (by positivity)) (by ring_nf; exact le_rfl)
          have hDr_nn : 0 ≤ D * (r : ℤ) := mul_nonneg (le_of_lt hD_pos) (by positivity)
          linarith
        · rw [hzero, mul_zero] at hq2
          exact hnot_dvd ⟨(r : ℤ), by linarith⟩
      have hmul_ge : (2 : ℤ) ^ (m * P.x) ≤ (2 : ℤ) ^ (m * P.x) * q2 :=
        le_mul_of_one_le_right (by positivity) hq2_ge1
      linarith
    · intro hCk_lt3_nat
      rcases hdvd_3 with ⟨q3, hq3⟩
      have hCk_lt3 : Ck < (3 : ℤ) ^ (m * P.y) := by
        have hZ : (cycleKernelNat 3 P : ℤ) < ((3 ^ (m * P.y) : ℕ) : ℤ) := by exact_mod_cast hCk_lt3_nat
        push_cast at hZ
        exact hZ
      have hq3_ge1 : 1 ≤ q3 := by
        by_contra hlt1
        rcases lt_or_eq_of_le (by omega : q3 ≤ 0) with hneg | hzero
        · have hle_neg : (3 : ℤ) ^ (m * P.y) * q3 ≤ - (3 : ℤ) ^ (m * P.y) := by
            exact le_trans (mul_le_mul_of_nonneg_left (by omega : q3 ≤ -1) (by positivity)) (by ring_nf; exact le_rfl)
          have hDM_nn : 0 ≤ D * (M : ℤ) := mul_nonneg (le_of_lt hD_pos) (by positivity)
          linarith
        · rw [hzero, mul_zero] at hq3
          exact hnot_dvd ⟨(M : ℤ), by linarith⟩
      have hmul_ge : (3 : ℤ) ^ (m * P.y) ≤ (3 : ℤ) ^ (m * P.y) * q3 :=
        le_mul_of_one_le_right (by positivity) hq3_ge1
      linarith

/-- Explicit logarithmic lower bounds on Kramer's `2`-adic and `3`-adic residue rates
`ρ_r(m y) = log(1 + r_{m y}) / (m y)` and `ρ_M(m y) = log(1 + M_{m y} / (3 / 2)^{m y}) / (m y)`
for every non-integral odd-anchored *contracting* (`3^y < 2^x`) periodic block `w^m` under `m ≥ 2`
and `cycleKernelNat 3 P < 3 ^ (m * P.y)` (`arXiv:2607.10041v1` §6). Note that the start-rate lower
bound is strictly positive for all `m ≥ 2`, while the endpoint-rate lower bound is eventually
positive (strictly positive iff `2^x - 3^y < 2^{m y}`; see `periodicCode_rate_lower_bounds_positivity`). -/
theorem periodicCode_nonIntegral_rate_lower_bounds (P : CyclePattern 3) (hanc : P.IsOddAnchored)
    (hnot_dvd : ¬ (cycleDenomInt 3 P ∣ (cycleKernelNat 3 P : ℤ)))
    {m : ℕ} (hm2 : 2 ≤ m) {r M : ℕ}
    (hr : IsTwoAdicStartRep (periodicExponentCode P hanc (by omega : 1 ≤ m)) r)
    (hM : IsThreeAdicEndRep (periodicExponentCode P hanc (by omega : 1 ≤ m)) M)
    (hCk_lt3 : cycleKernelNat 3 P < 3 ^ (m * P.y)) :
    ((P.x : ℝ) / (P.y : ℝ)) * Real.log 2 -
        Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
      Real.log (1 + (r : ℝ)) / ((m * P.y : ℕ) : ℝ) ∧
    Real.log 2 - Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
      Real.log (1 + (M : ℝ) / ((3 : ℝ) / 2) ^ (m * P.y)) / ((m * P.y : ℕ) : ℝ) := by
  obtain ⟨_, _, _, hnon⟩ :=
    periodicCode_zero_one_phase_transition P hanc (by omega : 1 ≤ m) hr hM
  obtain ⟨h2_lb, h3_lb⟩ := hnon hnot_dvd
  have hr_lbZ := h2_lb hm2
  have hM_lbZ := h3_lb hCk_lt3
  have hD_posZ : 0 < cycleDenomInt 3 P := cycleDenomInt_pos P
  have hD_pos : (0 : ℝ) < (cycleDenomInt 3 P : ℝ) := by exact_mod_cast hD_posZ
  have hCk_pos : (0 : ℝ) < (cycleKernelNat 3 P : ℝ) := by
    exact_mod_cast cycleKernelNat_pos (by decide) P
  have hmy_pos : (0 : ℝ) < ((m * P.y : ℕ) : ℝ) := by
    have : 0 < m * P.y := Nat.mul_pos (by omega) P.y_pos
    exact_mod_cast this
  have hy_posR : (0 : ℝ) < (P.y : ℝ) := by exact_mod_cast P.y_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
  constructor
  · have hr_gt : (2 : ℝ) ^ (m * P.x) / (cycleDenomInt 3 P : ℝ) < 1 + (r : ℝ) := by
      have hrZ_R : (2 : ℝ) ^ (m * P.x) + (cycleKernelNat 3 P : ℝ) ≤
          (cycleDenomInt 3 P : ℝ) * (r : ℝ) := by exact_mod_cast hr_lbZ
      rw [div_lt_iff₀ hD_pos]
      have h1 : (cycleDenomInt 3 P : ℝ) ≥ 1 := by
        have : 1 ≤ cycleDenomInt 3 P := by omega
        exact_mod_cast this
      nlinarith
    have hlog_lt := Real.log_lt_log (by positivity) hr_gt
    rw [Real.log_div (by positivity) hD_pos.ne', Real.log_pow] at hlog_lt
    have hdiv_lt := (div_lt_div_iff_of_pos_right hmy_pos).mpr hlog_lt
    refine lt_of_eq_of_lt ?_ hdiv_lt
    rw [sub_div]
    congr 1
    push_cast
    field_simp [hm_posR.ne', hy_posR.ne']
  · have hM_gt : (2 : ℝ) ^ (m * P.y) / (cycleDenomInt 3 P : ℝ) <
        1 + (M : ℝ) / ((3 : ℝ) / 2) ^ (m * P.y) := by
      have hMZ_R : (3 : ℝ) ^ (m * P.y) + (cycleKernelNat 3 P : ℝ) ≤
          (cycleDenomInt 3 P : ℝ) * (M : ℝ) := by exact_mod_cast hM_lbZ
      have h32_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ (m * P.y) := by positivity
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (m * P.y) := by positivity
      have hrew : (M : ℝ) / ((3 : ℝ) / 2) ^ (m * P.y) =
          (M : ℝ) * (2 : ℝ) ^ (m * P.y) / (3 : ℝ) ^ (m * P.y) := by
        rw [div_pow, div_div_eq_mul_div]
      rw [hrew, div_lt_iff₀ hD_pos]
      have h2my_pos : (0 : ℝ) < (2 : ℝ) ^ (m * P.y) := by positivity
      have hMD : (3 : ℝ) ^ (m * P.y) < (cycleDenomInt 3 P : ℝ) * (M : ℝ) := by linarith
      have hprod : (2 : ℝ) ^ (m * P.y) <
          (cycleDenomInt 3 P : ℝ) * ((M : ℝ) * (2 : ℝ) ^ (m * P.y) / (3 : ℝ) ^ (m * P.y)) := by
        rw [mul_div_assoc', lt_div_iff₀ h3_pos]
        nlinarith
      linarith
    have hlog_lt := Real.log_lt_log (by positivity) hM_gt
    rw [Real.log_div (by positivity) hD_pos.ne', Real.log_pow] at hlog_lt
    have hdiv_lt := (div_lt_div_iff_of_pos_right hmy_pos).mpr hlog_lt
    refine lt_of_eq_of_lt ?_ hdiv_lt
    rw [sub_div]
    congr 1
    push_cast
    have hmyR_ne : (m : ℝ) * (P.y : ℝ) ≠ 0 := mul_ne_zero hm_posR.ne' hy_posR.ne'
    field_simp [hmyR_ne]

/-- Positivity characterization for the displayed residue-rate lower bounds on contracting periodic
blocks (`3^y < 2^x`):
1. For every `m ≥ 2`, the start-rate lower bound `(x / y) log 2 - log(2^x - 3^y) / (m y)` is
   strictly positive (`> 0`).
2. For every `m ≥ 1`, the endpoint-rate lower bound `log 2 - log(2^x - 3^y) / (m y)` is strictly
   positive if and only if `cycleDenomInt 3 P < 2 ^ (m * P.y)` (hence eventually positive as
   `m → ∞`, and negative whenever `2^x - 3^y > 2^{m y}`). -/
theorem periodicCode_rate_lower_bounds_positivity (P : CyclePattern 3) :
    (∀ {m : ℕ}, 2 ≤ m →
      0 < ((P.x : ℝ) / (P.y : ℝ)) * Real.log 2 -
        Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ)) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (0 < Real.log 2 - Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) ↔
        cycleDenomInt 3 P < (2 : ℤ) ^ (m * P.y))) := by
  have hD_posZ : 0 < cycleDenomInt 3 P := cycleDenomInt_pos P
  have hD_pos : (0 : ℝ) < (cycleDenomInt 3 P : ℝ) := by exact_mod_cast hD_posZ
  have hy_posR : (0 : ℝ) < (P.y : ℝ) := by exact_mod_cast P.y_pos
  constructor
  · intro m hm2
    have hmy_pos : (0 : ℝ) < ((m * P.y : ℕ) : ℝ) := by
      have : 0 < m * P.y := Nat.mul_pos (by omega) P.y_pos
      exact_mod_cast this
    have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
    have hD_lt_2mx : (cycleDenomInt 3 P : ℝ) < (2 : ℝ) ^ (m * P.x) := by
      have h3_pos : (0 : ℤ) < (3 : ℤ) ^ P.y := by positivity
      have hD_lt_2x : cycleDenomInt 3 P < (2 : ℤ) ^ P.x := by
        unfold cycleDenomInt; push_cast; linarith
      have hx_lt_mx : P.x < m * P.x := by
        have hx1 : 1 ≤ P.x := P.x_pos
        nlinarith
      have h2x_lt : (2 : ℤ) ^ P.x < (2 : ℤ) ^ (m * P.x) :=
        pow_lt_pow_right₀ (by norm_num) hx_lt_mx
      have hZ := lt_trans hD_lt_2x h2x_lt
      exact_mod_cast hZ
    have hlog_lt : Real.log (cycleDenomInt 3 P : ℝ) < ((m * P.x : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_lt_log hD_pos hD_lt_2mx
      rwa [Real.log_pow] at h
    have hdiv_lt :
        Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) <
          ((P.x : ℝ) / (P.y : ℝ)) * Real.log 2 := by
      have h := (div_lt_div_iff_of_pos_right hmy_pos).mpr hlog_lt
      refine lt_of_lt_of_eq h ?_
      push_cast
      field_simp [hm_posR.ne', hy_posR.ne']
    linarith
  · intro m hm1
    have hmy_pos : (0 : ℝ) < ((m * P.y : ℕ) : ℝ) := by
      have : 0 < m * P.y := Nat.mul_pos (by omega) P.y_pos
      exact_mod_cast this
    constructor
    · intro hpos
      have hdiv_lt : Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) < Real.log 2 := by
        linarith
      have hlog_lt : Real.log (cycleDenomInt 3 P : ℝ) < Real.log ((2 : ℝ) ^ (m * P.y)) := by
        rw [Real.log_pow]
        have := (div_lt_iff₀ hmy_pos).mp hdiv_lt
        push_cast at this ⊢
        linarith
      have hR_lt : (cycleDenomInt 3 P : ℝ) < (2 : ℝ) ^ (m * P.y) :=
        (Real.log_lt_log_iff hD_pos (by positivity)).mp hlog_lt
      have hR_lt' : ((cycleDenomInt 3 P : ℤ) : ℝ) < (((2 : ℤ) ^ (m * P.y) : ℤ) : ℝ) := by
        push_cast; exact hR_lt
      exact_mod_cast hR_lt'
    · intro hZ_lt
      have hR_lt : (cycleDenomInt 3 P : ℝ) < (2 : ℝ) ^ (m * P.y) := by
        have h : ((cycleDenomInt 3 P : ℤ) : ℝ) < (((2 : ℤ) ^ (m * P.y) : ℤ) : ℝ) := by
          exact_mod_cast hZ_lt
        push_cast at h; exact h
      have hlog_lt : Real.log (cycleDenomInt 3 P : ℝ) < Real.log 2 * ((m * P.y : ℕ) : ℝ) := by
        have h := Real.log_lt_log hD_pos hR_lt
        rw [Real.log_pow] at h
        linarith
      have hdiv_lt : Real.log (cycleDenomInt 3 P : ℝ) / ((m * P.y : ℕ) : ℝ) < Real.log 2 :=
        (div_lt_iff₀ hmy_pos).mpr hlog_lt
      linarith

/-- Contracting single-odd-step pattern `(x, y) = (4, 1)` (`σ 0 = 0`, `3^1 < 2^4`, `D = 13`,
`C_3 = 1`). -/
def contractingBlockFourOne : CyclePattern 3 where
  y := 1
  x := 4
  σ := fun _ => 0
  y_pos := by decide
  strictMono_σ := fun a b hab => by exfalso; omega
  σ_lt_x := fun _ => by decide
  pow_lt := by decide

/-- Concrete witness that at `(x, y, m) = (4, 1, 2)` (`σ 0 = 0`), all hypotheses of
`periodicCode_nonIntegral_rate_lower_bounds` hold (`3^1 < 2^4`, `2 ≤ m`, `C_3 = 1 < 3^2`), yet the
displayed endpoint-rate lower bound equals `log 2 - (log 13) / 2 < 0` (becoming strictly positive
for `m ≥ 4`, where `13 < 2^m`). -/
theorem endpoint_lower_bound_negative_at_four_one_two :
    let P := contractingBlockFourOne
    cycleKernelNat 3 P < 3 ^ (2 * P.y) ∧
      Real.log 2 - Real.log (cycleDenomInt 3 P : ℝ) / ((2 * P.y : ℕ) : ℝ) =
        Real.log 2 - Real.log 13 / 2 ∧
      Real.log 2 - Real.log 13 / 2 < 0 := by
  intro P
  have hker : cycleKernelNat 3 P = 1 := by decide
  have hden : cycleDenomInt 3 P = 13 := by decide
  have hy : P.y = 1 := rfl
  refine ⟨by rw [hker, hy]; norm_num, ?_, ?_⟩
  · rw [hden, hy]; norm_num
  · have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlt : Real.log 4 < Real.log 13 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith

/-- The `k`-fold repetition `(1)^k` (`A_j = j`) of the expanding one-letter exponent code `(1)`
(`x = 1, y = 1`, where `2^1 < 3^1`). -/
def oneLetterExpandingCode (k : ℕ) (hk : 1 ≤ k) : FiniteExponentCode where
  k := k
  A := fun j => j
  k_pos := hk
  A_zero := rfl
  strictMono_on := fun _ _ => by omega

/-- **Expanding Periodic Contrast (`w = (1)`)**:
repeating the one-letter expanding exponent code `(1)` (`2^1 < 3^1`, outside the contracting regime
`3^y < 2^x`) yields `A_k = k`, `B_k = 3^k - 2^k`, least `2`-adic start representative
`r_k = 2^k - 1`, and exact start residue rate `ρ_r(k) = log(1 + r_k) / k = log 2 ∈ (0, log 3]` at
every length `k ≥ 1`. -/
theorem oneLetterExpandingCode_exact_startRate_log_two (k : ℕ) (hk : 1 ≤ k) :
    let C := oneLetterExpandingCode k hk
    codeOffsetNat C = 3 ^ k - 2 ^ k ∧
      IsTwoAdicStartRep C (2 ^ k - 1) ∧
      Real.log (1 + ((2 ^ k - 1 : ℕ) : ℝ)) / (k : ℝ) = Real.log 2 := by
  intro C
  have hB : codeOffsetNat C = 3 ^ k - 2 ^ k := by
    change (∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j) = 3 ^ k - 2 ^ k
    exact sum_three_two_geom k
  have h2_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2_le_3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  refine ⟨hB, ?_, ?_⟩
  · change 2 ^ k - 1 < 2 ^ k ∧ 2 ^ k ∣ (3 ^ k * (2 ^ k - 1) + codeOffsetNat C)
    refine ⟨by omega, ?_⟩
    rw [hB]
    refine ⟨3 ^ k - 1, ?_⟩
    have h3_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    zify [h2_pos, h2_le_3, h3_pos]
    ring
  · have h1r : (1 : ℝ) + ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      rw [Nat.cast_sub h2_pos]
      push_cast
      ring
    rw [h1r, Real.log_pow]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]

end PeriodicGhostCyclePhaseTransition

end TruthMines.CollatzGhostCyclesAndAdicBarriers
