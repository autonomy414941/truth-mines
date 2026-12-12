import Mathlib.Tactic.NormNum.Prime
import TruthMines.BsdCorankPairSelmerObstructions.AdelicMonskyAndSecondDescentTower

/-!
# Gaussian–Biquadratic Diagonal-Torsor Theorem and the 4-Prime Waterhouse Counterexample

This module proves:

1. **Universal Mod-32 Primary Gaussian Homomorphism (`primaryQuarticSign_gaussianMul`)**:
   For primary Gaussian integers `(U, V)` (`U` odd, `V` even, `U + V ≡ 1 (mod 4)`), the
   quartic sign `(-1)^{(U + V - 1)/4}` (captured by `primaryQuarticSign U V := decide ((U + V) % 8 = 5)`)
   is an exact group homomorphism under Gaussian multiplication `(U₁, V₁) * (U₂, V₂)`.

2. **Even-Weight Waterhouse Splitting Family (`P₀ = 284345`, `n₁ = 3790603195`)**:
   For `P₀ = 5 * 29 * 37 * 53 = 284345` (`P₀ = 461² + (-268)²`, `primaryQuarticSign 461 (-268) = false`),
   the Waterhouse splitting `(P_v, P_v') = (185, 1537)` has even prime-factor weight `|v| = 2`, so
   `(-1 / P_v)_4 = (-1 / 5)_4 * (-1 / 37)_4 = (-1) * (-1) = +1` (in contrast to `t = 2`, `|v| = 1`,
   where `(-1 / P_v)_4 = -1`). For `q₁ = 13331 ≡ 3 (mod 8)` and `n₁ = 3790603195 = P₀ * q₁`:
   - Both sides of Eq. (4.11) of Das–De–Mondal (`(q₁ / P₀)_4 = (-1 / P_v)_4 * (x / P₀)`) equal `-1`,
     while the Case (a) proof of Theorem 1.2 on p. 13 treats `(-1 / P_v)_4` as `-1` across the
     `{P_v, P_v'} ≡ {1, 9} (mod 16)` subcases.
   - `congruentCurve 3790603195` unconditionally admits **two `ℤ`-independent infinite-order
     rational points** (`freeRankPair_counterexampleN₁`, Mordell–Weil rank `≥ 2`), coming from the
     `(P₀, P₀)` witness `(25, 4, 13339, 13323)` and the `(1537, 185)` witness
     `(2667, 4, 185 * 199, 1537 * 67)`.
   - Conversely, for `q₂ = 1459 ≡ 3 (mod 8)` and `n₂ = 414859355 = P₀ * q₂`, `(q₂ / P₀)_4 = +1`
     and the diagonal two-covering `(P₀, P₀)` is everywhere locally soluble
     (`adelicTwoCoveringSoluble_counterexampleN₂`).
   (The full machine-checked class-number counterexample refuting Das–De–Mondal Theorem 1.2,
   including its prime, `𝔽₂`-matrix-rank, Legendre-residue, `2`-covering `Sha[2]`-finiteness, and
   reduced-form class-number congruence hypotheses/conclusion, is completed in
   `ReducedFormClassNumbers.lean` and `UnconditionalCorankPairShaAndClassRank.lean`.)
-/

namespace TruthMines.BsdCorankPairSelmerObstructions

open WeierstrassCurve

/-! ## Section 1: Universal Mod-32 Primary Gaussian Homomorphism -/

/-- A Gaussian integer `U + i V` is *primary* if `U` is odd, `V` is even, and `U + V ≡ 1 (mod 4)`. -/
def IsPrimaryGaussian (U V : ℤ) : Prop :=
  U % 2 ≠ 0 ∧ V % 2 = 0 ∧ (U + V) % 4 = 1

/-- The quartic parity bit `((U + V - 1) / 4) mod 2`, which for primary `(U, V)` equals
`decide ((U + V) % 8 = 5)`. -/
def primaryQuarticSign (U V : ℤ) : Bool :=
  decide ((U + V) % 8 = 5)

/-- Gaussian integer multiplication `(U₁ + i V₁)(U₂ + i V₂)`. -/
def gaussianMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

theorem norm_gaussianMul (U₁ V₁ U₂ V₂ : ℤ) :
    (U₁ * U₂ - V₁ * V₂) ^ 2 + (U₁ * V₂ + V₁ * U₂) ^ 2 =
      (U₁ ^ 2 + V₁ ^ 2) * (U₂ ^ 2 + V₂ ^ 2) := by
  ring

theorem isPrimaryGaussian_gaussianMul {U₁ V₁ U₂ V₂ : ℤ}
    (h₁ : IsPrimaryGaussian U₁ V₁) (h₂ : IsPrimaryGaussian U₂ V₂) :
    IsPrimaryGaussian (U₁ * U₂ - V₁ * V₂) (U₁ * V₂ + V₁ * U₂) := by
  rcases h₁ with ⟨hU₁, hV₁, hS₁⟩
  rcases h₂ with ⟨hU₂, hV₂, hS₂⟩
  have hU₁m : U₁ % 2 = 1 := by omega
  have hU₂m : U₂ % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hmod2 : (U₁ * U₂ - V₁ * V₂) % 2 = 1 := by
      rw [Int.sub_emod, Int.mul_emod U₁ U₂ 2, Int.mul_emod V₁ V₂ 2, hU₁m, hU₂m, hV₁, hV₂]
      decide
    omega
  · rw [Int.add_emod, Int.mul_emod U₁ V₂ 2, Int.mul_emod V₁ U₂ 2, hV₁, hV₂]
    simp
  · have hV₁_eq : V₁ = 2 * (V₁ / 2) := by omega
    have hV₂_eq : V₂ = 2 * (V₂ / 2) := by omega
    have h8 : 2 * V₁ * V₂ = 8 * ((V₁ / 2) * (V₂ / 2)) := by
      conv_lhs => rw [hV₁_eq, hV₂_eq]
      ring
    have hev : (2 * V₁ * V₂) % 4 = 0 := by rw [h8]; omega
    have h12 : ((U₁ + V₁) * (U₂ + V₂)) % 4 = 1 := by
      rw [Int.mul_emod, hS₁, hS₂]; decide
    have hid : U₁ * U₂ - V₁ * V₂ + (U₁ * V₂ + V₁ * U₂) =
        (U₁ + V₁) * (U₂ + V₂) - 2 * V₁ * V₂ := by ring
    rw [hid, Int.sub_emod, h12, hev]; decide

/-- **Universal Mod-8/Mod-32 Primary Gaussian Homomorphism**:
for any two primary Gaussian integers `(U₁, V₁)` and `(U₂, V₂)`, the quartic sign
`primaryQuarticSign` is strictly multiplicative (`xor` in `Bool`). -/
theorem primaryQuarticSign_gaussianMul {U₁ V₁ U₂ V₂ : ℤ}
    (h₁ : IsPrimaryGaussian U₁ V₁) (h₂ : IsPrimaryGaussian U₂ V₂) :
    primaryQuarticSign (U₁ * U₂ - V₁ * V₂) (U₁ * V₂ + V₁ * U₂) =
      xor (primaryQuarticSign U₁ V₁) (primaryQuarticSign U₂ V₂) := by
  rcases h₁ with ⟨hU₁, hV₁, hS₁⟩
  rcases h₂ with ⟨hU₂, hV₂, hS₂⟩
  have hV₁_eq : V₁ = 2 * (V₁ / 2) := by omega
  have hV₂_eq : V₂ = 2 * (V₂ / 2) := by omega
  have h8 : 2 * V₁ * V₂ = 8 * ((V₁ / 2) * (V₂ / 2)) := by
    conv_lhs => rw [hV₁_eq, hV₂_eq]
    ring
  have h2V : (2 * V₁ * V₂) % 8 = 0 := by rw [h8]; omega
  have hid : U₁ * U₂ - V₁ * V₂ + (U₁ * V₂ + V₁ * U₂) =
      (U₁ + V₁) * (U₂ + V₂) - 2 * V₁ * V₂ := by ring
  have hmod : (U₁ * U₂ - V₁ * V₂ + (U₁ * V₂ + V₁ * U₂)) % 8 =
      ((U₁ + V₁) % 8 * ((U₂ + V₂) % 8)) % 8 := by
    rw [hid, Int.sub_emod, h2V, Int.sub_zero, Int.emod_emod, ← Int.mul_emod]
  have ha : (U₁ + V₁) % 8 = 1 ∨ (U₁ + V₁) % 8 = 5 := by omega
  have hb : (U₂ + V₂) % 8 = 1 ∨ (U₂ + V₂) % 8 = 5 := by omega
  dsimp [primaryQuarticSign]
  rw [hmod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

theorem primaryGaussian_norm_mod_eight {U V : ℤ} (h : IsPrimaryGaussian U V) :
    (U ^ 2 + V ^ 2) % 8 = if V % 4 = 0 then 1 else 5 := by
  rcases h with ⟨hU, hV, _⟩
  have hU_eq : U = 2 * (U / 2) + 1 := by omega
  have hUsq : U ^ 2 = 8 * ((U / 2) * ((U / 2) + 1) / 2) + 1 := by
    have hpar : ((U / 2) * ((U / 2) + 1)) % 2 = 0 := by
      have : (U / 2) % 2 = 0 ∨ (U / 2) % 2 = 1 := by omega
      rcases this with h0 | h0
      · rw [Int.mul_emod, h0]; simp
      · rw [Int.mul_emod, Int.add_emod, h0]; decide
    have h48 : 4 * ((U / 2) * ((U / 2) + 1)) + 1 =
        8 * ((U / 2) * ((U / 2) + 1) / 2) + 1 := by omega
    have hU2 : U ^ 2 = 4 * ((U / 2) * ((U / 2) + 1)) + 1 := by
      conv_lhs => rw [hU_eq]
      ring
    linarith [hU2, h48]
  have hU₂ : U ^ 2 % 8 = 1 := by rw [hUsq]; omega
  have hV_eq : V = 2 * (V / 2) := by omega
  split_ifs with hv
  · have hV4 : V = 4 * (V / 4) := by omega
    have hVsq : V ^ 2 = 8 * (2 * (V / 4) ^ 2) := by
      conv_lhs => rw [hV4]
      ring
    have hV₂ : V ^ 2 % 8 = 0 := by rw [hVsq]; omega
    omega
  · have hV2 : V % 4 = 2 := by omega
    have hV4 : V = 4 * (V / 4) + 2 := by omega
    have hVsq : V ^ 2 = 8 * (2 * (V / 4) ^ 2 + 2 * (V / 4)) + 4 := by
      conv_lhs => rw [hV4]
      ring
    have hV₂ : V ^ 2 % 8 = 4 := by rw [hVsq]; omega
    omega

/-! ## Section 2: The 4-Prime Counterexample Family (`P₀ = 284345`) -/

/-- `P₀ = 5 * 29 * 37 * 53 = 284345`. -/
def counterexampleP : ℤ := 284345

/-- `q₁ = 13331 ≡ 3 (mod 8)`. -/
def counterexampleQ₁ : ℤ := 13331

/-- `n₁ = 284345 * 13331 = 3790603195`. -/
def counterexampleN₁ : ℤ := 3790603195

/-- `q₂ = 1459 ≡ 3 (mod 8)`. -/
def counterexampleQ₂ : ℤ := 1459

/-- `n₂ = 284345 * 1459 = 414859355`. -/
def counterexampleN₂ : ℤ := 414859355

theorem counterexampleP_eq : counterexampleP = 5 * 29 * 37 * 53 := by norm_num [counterexampleP]

theorem counterexampleN₁_eq : counterexampleN₁ = counterexampleP * counterexampleQ₁ := by
  norm_num [counterexampleN₁, counterexampleP, counterexampleQ₁]

theorem counterexampleN₂_eq : counterexampleN₂ = counterexampleP * counterexampleQ₂ := by
  norm_num [counterexampleN₂, counterexampleP, counterexampleQ₂]

theorem counterexampleP_primary_gaussian :
    IsPrimaryGaussian 461 (-268) ∧
      (461 : ℤ) ^ 2 + (-268) ^ 2 = counterexampleP ∧
      primaryQuarticSign 461 (-268) = false := by
  refine ⟨⟨by decide, by decide, by decide⟩, by norm_num [counterexampleP], by decide⟩

/-- Waterhouse splitting `(P_v, P_v') = (185, 1537)` of `P₀ = 284345` with witness
`2 * 107² = 1537 * 3² + 185 * 7²` and Jacobi product `(107 / 284345) = -1`. -/
theorem waterhouse_witness_counterexampleP :
    1537 * 185 = counterexampleP ∧
      2 * (107 : ℤ) ^ 2 = 1537 * 3 ^ 2 + 185 * 7 ^ 2 ∧
      ((107 : ZMod 5) ^ 2 = 4) ∧
      (∃ r : ZMod 29, (107 : ZMod 29) = r ^ 2) ∧
      (∃ r : ZMod 37, (107 : ZMod 37) = r ^ 2) ∧
      (∃ r : ZMod 53, (107 : ZMod 53) = r ^ 2) := by
  refine ⟨by norm_num [counterexampleP], by norm_num, by decide, ?_, ?_, ?_⟩
  · exact ⟨7, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨1, by decide⟩

/-- For `q₁ = 13331 ≡ 3 (mod 8)`, `(q₁ / p) = +1` for all `p ∈ {5, 29, 37, 53}`, while the
quartic residue product `(q₁ / P₀)_4 = -1` (coming from `q₁^9 ≡ -1 (mod 37)` and `+1` at `5, 29, 53`). -/
theorem quarticResidue_counterexampleQ₁_neg :
    counterexampleQ₁ % 8 = 3 ∧
      (∃ r : ZMod 5, (counterexampleQ₁ : ZMod 5) = r ^ 2) ∧
      (∃ r : ZMod 29, (counterexampleQ₁ : ZMod 29) = r ^ 2) ∧
      (∃ r : ZMod 37, (counterexampleQ₁ : ZMod 37) = r ^ 2) ∧
      (∃ r : ZMod 53, (counterexampleQ₁ : ZMod 53) = r ^ 2) ∧
      (counterexampleQ₁ : ZMod 5) ^ 1 = 1 ∧
      (counterexampleQ₁ : ZMod 29) ^ 7 = 1 ∧
      (counterexampleQ₁ : ZMod 37) ^ 9 = -1 ∧
      (counterexampleQ₁ : ZMod 53) ^ 13 = 1 := by
  refine ⟨by decide, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨9, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-- For `q₂ = 1459 ≡ 3 (mod 8)`, `(q₂ / p) = +1` for all `p ∈ {5, 29, 37, 53}`, and the
quartic residue product `(q₂ / P₀)_4 = +1` (since `(-1) * (-1) * (+1) * (+1) = +1`). -/
theorem quarticResidue_counterexampleQ₂_pos :
    counterexampleQ₂ % 8 = 3 ∧
      (∃ r : ZMod 5, (counterexampleQ₂ : ZMod 5) = r ^ 2) ∧
      (∃ r : ZMod 29, (counterexampleQ₂ : ZMod 29) = r ^ 2) ∧
      (∃ r : ZMod 37, (counterexampleQ₂ : ZMod 37) = r ^ 2) ∧
      (∃ r : ZMod 53, (counterexampleQ₂ : ZMod 53) = r ^ 2) ∧
      (counterexampleQ₂ : ZMod 5) ^ 1 = -1 ∧
      (counterexampleQ₂ : ZMod 29) ^ 7 = -1 ∧
      (counterexampleQ₂ : ZMod 37) ^ 9 = 1 ∧
      (counterexampleQ₂ : ZMod 53) ^ 13 = 1 := by
  refine ⟨by decide, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-! ## Section 3: Unconditional Rank `≥ 2` on `E_{3790603195}` and Adelic Solubility on `E_{414859355}` -/

/-- Exact biquadratic two-covering solution `(25, 4, 13339, 13323)` on `(P₀, P₀)` for
`n₁ = 3790603195`. -/
theorem biquadratic_witness_one_counterexampleN₁ :
    BiquadraticTorsorEq counterexampleN₁ counterexampleP counterexampleP 25 4 13339 13323 := by
  constructor <;> norm_num [counterexampleN₁, counterexampleP]

/-- Exact biquadratic two-covering solution `(2667, 4, 185 * 199, 1537 * 67)` on `(1537, 185)` for
`n₁ = 3790603195`. -/
theorem biquadratic_witness_two_counterexampleN₁ :
    BiquadraticTorsorEq counterexampleN₁ 1537 185 2667 4 (185 * 199) (1537 * 67) := by
  constructor <;> norm_num [counterexampleN₁]

/-- Helper: if a prime `p` divides `m : ℤ` exactly once (`p ∣ m` and `¬ p² ∣ m`), then
`ratSquareClassOf (m : ℚ) hm ≠ 1`. -/
theorem ratSquareClassOf_ne_one_of_prime_exact {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : (m : ℚ) ≠ 0) (hdvd : (p : ℤ) ∣ m) (hndvd2 : ¬ (p : ℤ) ^ 2 ∣ m) :
    ratSquareClassOf (m : ℚ) hm ≠ 1 := by
  intro h
  rw [ratSquareClassOf_eq_one_iff hm] at h
  rcases h with ⟨q, _, hq⟩
  have hq_sq : (q.num : ℤ) ^ 2 = m * (q.den : ℤ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have := congrArg (fun t : ℚ ↦ t * (q.den : ℚ) ^ 2) hq
    have hq' : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq'] at this
    have hq_rat : (m : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
      field_simp [hden] at this ⊢; linarith
    exact_mod_cast hq_rat.symm
  rcases hdvd with ⟨k, rfl⟩
  have hpk : ¬ (p : ℤ) ∣ k := fun hk ↦ hndvd2 (by
    rcases hk with ⟨t, rfl⟩; exact ⟨t, by ring⟩)
  have hpp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hp_num : (p : ℤ) ∣ q.num :=
    hpp.dvd_or_dvd (by rw [← sq]; exact ⟨k * (q.den : ℤ) ^ 2, by linarith⟩) |>.elim id id
  rcases hp_num with ⟨a, ha⟩
  rw [ha] at hq_sq
  have hp_ne : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
  have hcancel : (p : ℤ) * a ^ 2 = k * (q.den : ℤ) ^ 2 := by
    have : (p : ℤ) * ((p : ℤ) * a ^ 2) = (p : ℤ) * (k * (q.den : ℤ) ^ 2) := by linarith
    exact mul_left_cancel₀ hp_ne this
  have hq_den : (p : ℤ) ∣ (q.den : ℤ) := by
    have hpdvd : (p : ℤ) ∣ k * (q.den : ℤ) ^ 2 := ⟨a ^ 2, by linarith⟩
    rcases hpp.dvd_or_dvd hpdvd with hp1 | hp2
    · exact absurd hp1 hpk
    · exact hpp.dvd_or_dvd (by rw [← sq]; exact hp2) |>.elim id id
  have hgcd : p ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (Int.natCast_dvd.mp ⟨a, ha⟩) (Int.ofNat_dvd.mp hq_den)
  rw [q.reduced] at hgcd
  exact hp.not_dvd_one hgcd

/-- Helper: if `x > 0` and `y > 0`, then `ratSquareClassOf (-x) ≠ ratSquareClassOf y`. -/
theorem ratSquareClassOf_neg_ne_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    ratSquareClassOf (-x) (ne_of_lt (neg_lt_zero.mpr hx)) ≠
      ratSquareClassOf y (ne_of_gt hy) := by
  intro h
  have hneg : ratSquareClassOf (-x * y) (ne_of_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hy)) = 1 := by
    rw [ratSquareClassOf_mul (ne_of_lt (neg_lt_zero.mpr hx)) (ne_of_gt hy), h, ratSquareClass_mul_self]
  exact ratSquareClassOf_neg_ne_one (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hy) hneg

/-- **Not in `2`-Torsion Kummer Image (Unit First Component)**:
if `kummerHom P = (1, b)` with `b ≠ 1` and `n > 0` is non-square, then `kummerHom P ∉ kummerHom '' E[2]`. -/
theorem not_inTwoTorsionKummerImage_of_fst_one {n : ℤ} (hn : 0 < n)
    (hn_nsq : ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr (ne_of_gt hn)) ≠ 1)
    {b : RatSquareClass} (hb : b ≠ 1) :
    ¬ InTwoTorsionKummerImage (ne_of_gt hn) (Additive.ofMul (1, b)) := by
  have hnz : n ≠ 0 := ne_of_gt hn
  rintro ⟨T, hT, hTk⟩
  rw [mem_twoTorsionFinset_iff] at hT
  rcases (isTwoTorsionPoint_iff hnz T).mp hT with rfl | rfl | rfl | rfl
  · rw [map_zero] at hTk
    have : (1 : RatSquareClass) = b := congrArg Prod.snd (Additive.toMul.injective hTk)
    exact hb this.symm
  · have hfst : kummerFirst (originTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf (-1) (by norm_num) := by
      simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_one (by norm_num) hfst
  · have hfst : kummerFirst (posTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (posTorsionPoint hnz) =
        ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr hnz) := by
      unfold posTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (Int.cast_ne_zero.mpr hnz)
    rw [hval] at hfst
    exact hn_nsq hfst
  · have hfst : kummerFirst (negTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hneg_lt : -(n : ℚ) < 0 := neg_lt_zero.mpr (Int.cast_pos.mpr hn)
    have hval : kummerFirst (negTorsionPoint hnz) =
        ratSquareClassOf (-(n : ℚ)) (ne_of_lt hneg_lt) := by
      unfold negTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (ne_of_lt hneg_lt)
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_one hneg_lt hfst

/-- **Not in `2`-Torsion Kummer Image (Positive Distinct First Component)**:
if `kummerHom P = (ratSquareClassOf a, b)` with `a > 0`, `ratSquareClassOf a ≠ 1`, and
`ratSquareClassOf a ≠ ratSquareClassOf n`, then `kummerHom P ∉ kummerHom '' E[2]`. -/
theorem not_inTwoTorsionKummerImage_of_fst_pos {n : ℤ} (hn : 0 < n)
    {a : ℚ} (ha_pos : 0 < a) (ha_ne1 : ratSquareClassOf a (ne_of_gt ha_pos) ≠ 1)
    (ha_nen : ratSquareClassOf a (ne_of_gt ha_pos) ≠
      ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr (ne_of_gt hn)))
    (b : RatSquareClass) :
    ¬ InTwoTorsionKummerImage (ne_of_gt hn)
      (Additive.ofMul (ratSquareClassOf a (ne_of_gt ha_pos), b)) := by
  have hnz : n ≠ 0 := ne_of_gt hn
  rintro ⟨T, hT, hTk⟩
  rw [mem_twoTorsionFinset_iff] at hT
  rcases (isTwoTorsionPoint_iff hnz T).mp hT with rfl | rfl | rfl | rfl
  · rw [map_zero] at hTk
    have : (1 : RatSquareClass) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    exact ha_ne1 this.symm
  · have hfst : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf (-1) (by norm_num) := by
      simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_pos (by norm_num) ha_pos hfst
  · have hfst : kummerFirst (posTorsionPoint hnz) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (posTorsionPoint hnz) =
        ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr hnz) := by
      unfold posTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (Int.cast_ne_zero.mpr hnz)
    rw [hval] at hfst
    exact ha_nen hfst.symm
  · have hfst : kummerFirst (negTorsionPoint hnz) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hneg_lt : -(n : ℚ) < 0 := neg_lt_zero.mpr (Int.cast_pos.mpr hn)
    have hval : kummerFirst (negTorsionPoint hnz) =
        ratSquareClassOf (-(n : ℚ)) (ne_of_lt hneg_lt) := by
      unfold negTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (ne_of_lt hneg_lt)
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_pos (Int.cast_pos.mpr hn) ha_pos hfst

/-- **Unconditional Rank `≥ 2` on the Even-Weight Waterhouse Curve `E_{3790603195}`**:
`congruentCurve 3790603195` unconditionally contains two `ℤ`-independent infinite-order rational
points. -/
theorem freeRankPair_counterexampleN₁ :
    ∃ P₁ P₂ : (congruentCurve counterexampleN₁).toAffine.Point,
      ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0 := by
  have hn_pos : 0 < counterexampleN₁ := by norm_num [counterexampleN₁]
  have hn_nz : counterexampleN₁ ≠ 0 := ne_of_gt hn_pos
  have h5p : Nat.Prime 5 := by norm_num
  have h13331p : Nat.Prime 13331 := by norm_num
  let P₁ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_witness_one_counterexampleN₁
  let P₂ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_witness_two_counterexampleN₁
  have hP_ne1 : ratSquareClassOf (counterexampleP : ℚ) (by norm_num [counterexampleP]) ≠ 1 :=
    ratSquareClassOf_ne_one_of_prime_exact h5p (by norm_num [counterexampleP])
      (by norm_num [counterexampleP]) (by decide)
  have hn_ne1 : ratSquareClassOf (counterexampleN₁ : ℚ) (by norm_num [counterexampleN₁]) ≠ 1 :=
    ratSquareClassOf_ne_one_of_prime_exact h5p (by norm_num [counterexampleN₁])
      (by norm_num [counterexampleN₁]) (by decide)
  have hP_nen : ratSquareClassOf (counterexampleP : ℚ) (by norm_num [counterexampleP]) ≠
      ratSquareClassOf (counterexampleN₁ : ℚ) (by norm_num [counterexampleN₁]) := by
    intro heq
    have hq_ne1 : ratSquareClassOf (counterexampleQ₁ : ℚ) (by norm_num [counterexampleQ₁]) ≠ 1 :=
      ratSquareClassOf_ne_one_of_prime_exact h13331p (by norm_num [counterexampleQ₁])
        (by norm_num [counterexampleQ₁]) (by decide)
    have hmul : ratSquareClassOf ((counterexampleP : ℚ) * counterexampleN₁)
        (by norm_num [counterexampleP, counterexampleN₁]) = 1 := by
      rw [ratSquareClassOf_mul (by norm_num [counterexampleP]) (by norm_num [counterexampleN₁]),
        heq, ratSquareClass_mul_self]
    have hmul' : ratSquareClassOf ((counterexampleP : ℚ) ^ 2 * counterexampleQ₁)
        (by norm_num [counterexampleP, counterexampleQ₁]) = 1 := by
      have hsub : ((counterexampleP : ℚ) ^ 2 * counterexampleQ₁) =
          (counterexampleP : ℚ) * counterexampleN₁ := by
        norm_num [counterexampleP, counterexampleN₁, counterexampleQ₁]
      simpa only [hsub] using hmul
    rw [ratSquareClassOf_mul (by norm_num [counterexampleP]) (by norm_num [counterexampleQ₁]),
      ratSquareClassOf_sq (by norm_num [counterexampleP]), one_mul] at hmul'
    exact hq_ne1 hmul'
  have hk₁ : kummerHom hn_nz P₁ =
      Additive.ofMul (1, ratSquareClassOf (counterexampleP : ℚ) (by norm_num [counterexampleP])) := by
    have hk := kummerHom_pointOfTorsorSolution hn_nz
      (by norm_num [counterexampleP]) (by norm_num [counterexampleP])
      (by norm_num) (by norm_num) (by norm_num) biquadratic_witness_one_counterexampleN₁
    rw [hk]
    congr 1; ext1
    · have : ((counterexampleP * counterexampleP : ℤ) : ℚ) = (counterexampleP : ℚ) ^ 2 := by
        push_cast; ring
      simp_rw [this]
      exact ratSquareClassOf_sq (by norm_num [counterexampleP])
    · rfl
  have hk₂ : kummerHom hn_nz P₂ =
      Additive.ofMul (ratSquareClassOf (counterexampleP : ℚ) (by norm_num [counterexampleP]),
        ratSquareClassOf (185 : ℚ) (by norm_num)) := by
    have hk := kummerHom_pointOfTorsorSolution hn_nz
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      biquadratic_witness_two_counterexampleN₁
    rw [hk]
    apply congrArg Additive.ofMul
    apply Prod.ext
    · have : ((1537 * 185 : ℤ) : ℚ) = (counterexampleP : ℚ) := by norm_num [counterexampleP]
      simp_rw [this]
    · rfl
  have hk₁₂ : kummerHom hn_nz P₁ + kummerHom hn_nz P₂ =
      Additive.ofMul (ratSquareClassOf (counterexampleP : ℚ) (by norm_num [counterexampleP]),
        ratSquareClassOf (counterexampleP : ℚ) (by norm_num [counterexampleP]) *
          ratSquareClassOf (185 : ℚ) (by norm_num)) := by
    rw [hk₁, hk₂]
    change Additive.ofMul (1 * ratSquareClassOf (counterexampleP : ℚ) _,
      ratSquareClassOf (counterexampleP : ℚ) _ * ratSquareClassOf (185 : ℚ) _) = _
    rw [one_mul]
  refine ⟨P₁, P₂, fun a b hab ↦ ?_⟩
  refine freeRankPair_of_kummerIndep hn_pos P₁ P₂ ?_ ?_ ?_ a b ?_
  · rw [hk₁]; exact not_inTwoTorsionKummerImage_of_fst_one hn_pos hn_ne1 hP_ne1
  · rw [hk₂]; exact not_inTwoTorsionKummerImage_of_fst_pos hn_pos
      (by norm_num [counterexampleP]) hP_ne1 hP_nen _
  · rw [hk₁₂]; exact not_inTwoTorsionKummerImage_of_fst_pos hn_pos
      (by norm_num [counterexampleP]) hP_ne1 hP_nen _
  · rw [hab]; exact (isTwoTorsionPoint_iff hn_nz 0).mpr (Or.inl rfl)

/-- **True Adelic `2`-Covering Solubility on the Twin Counterexample Curve `E_{414859355}`**:
the diagonal two-covering `(P₀, P₀)` is everywhere locally soluble over `ℝ` and `ℚ_[ℓ]` for
every prime `ℓ`. -/
theorem adelicTwoCoveringSoluble_counterexampleN₂ :
    AdelicTwoCoveringSoluble counterexampleN₂ counterexampleP counterexampleP := by
  rw [counterexampleN₂_eq]
  refine adelicTwoCoveringSoluble_diagonal_family
    (by norm_num [counterexampleP]) (by norm_num [counterexampleQ₂])
    (by norm_num [counterexampleP]) ?_ ?_
  · intro p hp hp_dvd
    have hp_mem : p = 5 ∨ p = 29 ∨ p = 37 ∨ p = 53 := by
      have hfac : p ∣ 5 * 29 * 37 * 53 := Int.ofNat_dvd.mp (by simpa [counterexampleP] using hp_dvd)
      rcases hp.dvd_mul.mp hfac with h1 | h53
      · rcases hp.dvd_mul.mp h1 with h2 | h37
        · rcases hp.dvd_mul.mp h2 with h5 | h29
          · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h29
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h37
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h53
    rcases hp_mem with rfl | rfl | rfl | rfl
    · refine ⟨by decide, by decide, ⟨2, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨3, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨4, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨9, by decide⟩⟩
  · intro r hr hr_dvd
    have hr_eq : r = 1459 := by
      have hq : Nat.Prime 1459 := by norm_num
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (Int.ofNat_dvd.mp (by simpa [counterexampleQ₂] using hr_dvd))
    subst hr_eq
    exact ⟨by decide, by decide, ⟨437, by decide⟩⟩

end TruthMines.BsdCorankPairSelmerObstructions
