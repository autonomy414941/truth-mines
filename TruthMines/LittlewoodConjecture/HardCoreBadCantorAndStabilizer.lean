import TruthMines.LittlewoodConjecture.PisotDigitAndTriplePell

/-!
# Explicit Uncountable Hard-Core `Bad(ℝ)²` Cantor Family and Biquadratic Subspace Non-Degeneracy

This module establishes two major structural results for the 1930 real Littlewood conjecture:

1. **Explicit Uncountable Cantor Continuum in the `ℚ`-Independent `Bad(ℝ)²` Hard Core
   (`isBadlyApproxReal_cfReal`, `hardCoreBadCantor_injective`, `hardCoreBadCantor_in_hard_core`,
   `littlewoodPair_sqrt2_hardCoreBadCantor`)**:
   - Builds a self-contained continued-fraction engine `[0; b₀, b₁, b₂, …]` (`cfReal b`) from first
     principles, proving the exact Möbius tail decomposition
     `cfReal b = (p_{k+1} + θ_{k+1} p_k) / (q_{k+1} + θ_{k+1} q_k)`, full sequence injectivity
     `cfReal_injective`, and the universal badly-approximable lower bound
     `1 / ((M + 1)(M + 2)) ≤ q · ‖q · cfReal b‖` whenever `1 ≤ b_n ≤ M`.
   - For every `a ≥ 1` (`d = a² + 1`, specializing at `a = 1` to `√2`), constructs an explicit
     injective Cantor family `hardCoreBadCantor a : (ℕ → Bool) → ℝ` with partial quotients in
     `{2 a - 1, 2 a, 2 a + 1}` such that for **every** `ω : ℕ → Bool`:
     1. `IsBadlyApproxReal (Real.sqrt d)` and `IsBadlyApproxReal (hardCoreBadCantor a ω)` (with
        uniform constant `1 / ((2 a + 2)(2 a + 3))`, independent of `ω`);
     2. `1`, `√d`, and `hardCoreBadCantor a ω` are linearly independent over `ℚ` (lying strictly
        inside the hard core of `littlewoodStatement_iff_hard_core`);
     3. `LittlewoodPair (Real.sqrt d) (hardCoreBadCantor a ω)` holds unconditionally (in particular
        `LittlewoodPair (Real.sqrt 2) (hardCoreBadCantor 1 ω)` for continuum many `ℚ`-independent
        `β_ω ∈ Bad(ℝ)`).

2. **Schmidt Norm-Form Subspace Non-Degeneracy & Coordinate-Plane Dichotomy in `ℤ[√a, √b, √(a b)]`
   (`biquadratic_subspace_stabilizer_iff`, `biquadratic_unit_stabilizer_eq_pm_one`,
   `biquadratic_coord_planes_stabilized`)**:
   - Proves that an algebraic integer `ε = (A, B, C, D) ∈ ℤ[√a, √b, √(a b)]` maps the 3D Littlewood
     dual subspace `W = {x₃ = 0}` into itself if and only if `B = C = D = 0`, so the unit stabilizer
     of `W` is strictly `{(±1, 0, 0, 0)}`, whereas the three 2D coordinate planes `{v = 0}`,
     `{u = 0}`, `{m = 0}` inside `W` are stabilized by `ℤ[√a]`, `ℤ[√b]`, and `ℤ[√(a b)]`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Self-Contained Simple Continued Fractions, Injectivity & Universal `Bad(ℝ)` Bound -/

/-- Numerator `p_n` of the `n`-th convergent of `[0; b₀, b₁, b₂, …]`. -/
def cfNum (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b (n + 1) * cfNum b (n + 1) + cfNum b n

/-- Denominator `q_n` of the `n`-th convergent of `[0; b₀, b₁, b₂, …]`. -/
def cfDen (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => b 0
  | n + 2 => b (n + 1) * cfDen b (n + 1) + cfDen b n

/-- Shifted partial-quotient sequence `j ↦ b (m + j)`. -/
def cfShift (b : ℕ → ℕ) (m : ℕ) : ℕ → ℕ :=
  fun j => b (m + j)

/-- Real value `cfReal b = sup_k (p_{2k} / q_{2k}) ∈ ℝ` of `[0; b₀, b₁, …]`. -/
noncomputable def cfReal (b : ℕ → ℕ) : ℝ :=
  sSup (Set.range (fun k : ℕ => (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ)))

theorem cfDen_pos {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, 1 ≤ cfDen b n ∧ n ≤ cfDen b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · exact ⟨le_rfl, Nat.zero_le _⟩
    · exact ⟨hb 0, hb 0⟩
    · have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hbm : 1 ≤ b (m + 1) := hb (m + 1)
      have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
        Nat.le_mul_of_pos_left _ hbm
      dsimp [cfDen]
      omega

theorem cfDen_mono_succ {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    cfDen b n ≤ cfDen b (n + 1) := by
  rcases n with _ | m
  · exact (cfDen_pos hb 1).1
  · dsimp [cfDen]
    have hbm : 1 ≤ b (m + 1) := hb (m + 1)
    have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
      Nat.le_mul_of_pos_left _ hbm
    omega

theorem cfDen_le_pow {b : ℕ → ℕ} {M : ℕ} (hM : ∀ n, b n ≤ M) :
    ∀ n : ℕ, cfDen b n ≤ (M + 1) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · simp [cfDen]
    · dsimp [cfDen]; rw [pow_one]; have := hM 0; omega
    · have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hbm : b (m + 1) ≤ M := hM (m + 1)
      have hpow_le : (M + 1) ^ m ≤ (M + 1) ^ (m + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [cfDen]
      calc b (m + 1) * cfDen b (m + 1) + cfDen b m
          ≤ M * (M + 1) ^ (m + 1) + (M + 1) ^ m :=
            Nat.add_le_add (Nat.mul_le_mul hbm h1) h0
        _ ≤ M * (M + 1) ^ (m + 1) + (M + 1) ^ (m + 1) := Nat.add_le_add_left hpow_le _
        _ = (M + 1) ^ (m + 2) := by rw [pow_succ]; ring

theorem cf_det_alternating (b : ℕ → ℕ) (n : ℕ) :
    (cfNum b (n + 1) : ℤ) * (cfDen b n : ℤ) -
      (cfNum b n : ℤ) * (cfDen b (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [cfNum, cfDen]
  | succ m ih =>
    dsimp [cfNum, cfDen]
    calc ((b (m + 1) : ℤ) * (cfNum b (m + 1) : ℤ) + (cfNum b m : ℤ)) * (cfDen b (m + 1) : ℤ) -
          (cfNum b (m + 1) : ℤ) * ((b (m + 1) : ℤ) * (cfDen b (m + 1) : ℤ) + (cfDen b m : ℤ))
        = -((cfNum b (m + 1) : ℤ) * (cfDen b m : ℤ) - (cfNum b m : ℤ) * (cfDen b (m + 1) : ℤ)) := by
          ring
      _ = -((-1 : ℤ) ^ m) := by rw [ih]
      _ = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring

theorem cf_det_two_step (b : ℕ → ℕ) (n : ℕ) :
    (cfNum b (n + 2) : ℤ) * (cfDen b n : ℤ) -
      (cfNum b n : ℤ) * (cfDen b (n + 2) : ℤ) = (b (n + 1) : ℤ) * (-1 : ℤ) ^ n := by
  dsimp [cfNum, cfDen]
  calc ((b (n + 1) : ℤ) * (cfNum b (n + 1) : ℤ) + (cfNum b n : ℤ)) * (cfDen b n : ℤ) -
        (cfNum b n : ℤ) * ((b (n + 1) : ℤ) * (cfDen b (n + 1) : ℤ) + (cfDen b n : ℤ))
      = (b (n + 1) : ℤ) *
          ((cfNum b (n + 1) : ℤ) * (cfDen b n : ℤ) - (cfNum b n : ℤ) * (cfDen b (n + 1) : ℤ)) := by
        ring
    _ = (b (n + 1) : ℤ) * (-1 : ℤ) ^ n := by rw [cf_det_alternating]

private lemma cf_even_strictMono {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    StrictMono (fun k : ℕ => (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ)) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  have hq1 : (0 : ℝ) < (cfDen b (2 * k) : ℝ) := by
    exact_mod_cast (show 0 < cfDen b (2 * k) by linarith [(cfDen_pos hb (2 * k)).1])
  have hq2 : (0 : ℝ) < (cfDen b (2 * (k + 1)) : ℝ) := by
    exact_mod_cast (show 0 < cfDen b (2 * (k + 1)) by linarith [(cfDen_pos hb (2 * (k + 1))).1])
  rw [div_lt_div_iff₀ hq1 hq2]
  have hdet := cf_det_two_step b (2 * k)
  have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
  rw [hpow, mul_one] at hdet
  have hb_pos : (1 : ℤ) ≤ (b (2 * k + 1) : ℤ) := by exact_mod_cast hb (2 * k + 1)
  have hsub_pos : (0 : ℤ) < (cfNum b (2 * (k + 1)) : ℤ) * (cfDen b (2 * k) : ℤ) -
      (cfNum b (2 * k) : ℤ) * (cfDen b (2 * (k + 1)) : ℤ) := by
    have : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [this, hdet]; omega
  have hreal : (0 : ℝ) < (cfNum b (2 * (k + 1)) : ℝ) * (cfDen b (2 * k) : ℝ) -
      (cfNum b (2 * k) : ℝ) * (cfDen b (2 * (k + 1)) : ℝ) := by
    exact_mod_cast hsub_pos
  linarith

private lemma cf_odd_strictAnti {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    StrictAnti (fun k : ℕ => (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ)) := by
  refine strictAnti_nat_of_succ_lt (fun k => ?_)
  have hq1 : (0 : ℝ) < (cfDen b (2 * (k + 1) + 1) : ℝ) := by
    exact_mod_cast (show 0 < cfDen b (2 * (k + 1) + 1) by linarith [(cfDen_pos hb (2 * (k + 1) + 1)).1])
  have hq2 : (0 : ℝ) < (cfDen b (2 * k + 1) : ℝ) := by
    exact_mod_cast (show 0 < cfDen b (2 * k + 1) by linarith [(cfDen_pos hb (2 * k + 1)).1])
  rw [div_lt_div_iff₀ hq1 hq2]
  have hdet := cf_det_two_step b (2 * k + 1)
  have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow, mul_neg_one] at hdet
  have hb_pos : (1 : ℤ) ≤ (b (2 * k + 2) : ℤ) := by exact_mod_cast hb (2 * k + 2)
  have hsub_neg : (cfNum b (2 * (k + 1) + 1) : ℤ) * (cfDen b (2 * k + 1) : ℤ) -
      (cfNum b (2 * k + 1) : ℤ) * (cfDen b (2 * (k + 1) + 1) : ℤ) < 0 := by
    have hidx1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    have hidx2 : (2 * k + 1) + 2 = 2 * k + 3 := by ring
    have hidx3 : (2 * k + 1) + 1 = 2 * k + 2 := by ring
    rw [hidx2, hidx3] at hdet
    rw [hidx1, hdet]; linarith
  have hreal : (cfNum b (2 * (k + 1) + 1) : ℝ) * (cfDen b (2 * k + 1) : ℝ) -
      (cfNum b (2 * k + 1) : ℝ) * (cfDen b (2 * (k + 1) + 1) : ℝ) < 0 := by
    exact_mod_cast hsub_neg
  linarith

private lemma cf_even_lt_odd {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (j m : ℕ) :
    (cfNum b (2 * j) : ℝ) / (cfDen b (2 * j) : ℝ) <
      (cfNum b (2 * m + 1) : ℝ) / (cfDen b (2 * m + 1) : ℝ) := by
  let k : ℕ := max j m
  have hj : (cfNum b (2 * j) : ℝ) / (cfDen b (2 * j) : ℝ) ≤
      (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ) :=
    (cf_even_strictMono hb).monotone (le_max_left j m)
  have hm : (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ) ≤
      (cfNum b (2 * m + 1) : ℝ) / (cfDen b (2 * m + 1) : ℝ) :=
    (cf_odd_strictAnti hb).antitone (le_max_right j m)
  have hmid : (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ) <
      (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ) := by
    have hq0 : (0 : ℝ) < (cfDen b (2 * k) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (2 * k) by linarith [(cfDen_pos hb (2 * k)).1])
    have hq1 : (0 : ℝ) < (cfDen b (2 * k + 1) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (2 * k + 1) by linarith [(cfDen_pos hb (2 * k + 1)).1])
    rw [div_lt_div_iff₀ hq0 hq1]
    have hdet := cf_det_alternating b (2 * k)
    have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow] at hdet
    have hreal : (cfNum b (2 * k + 1) : ℝ) * (cfDen b (2 * k) : ℝ) -
        (cfNum b (2 * k) : ℝ) * (cfDen b (2 * k + 1) : ℝ) = 1 := by
      exact_mod_cast hdet
    linarith
  exact lt_of_le_of_lt hj (lt_of_lt_of_le hmid hm)

theorem cfReal_strict_bounds {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (k : ℕ) :
    (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ) < cfReal b ∧
      cfReal b < (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ) := by
  let S : Set ℝ := Set.range (fun j : ℕ => (cfNum b (2 * j) : ℝ) / (cfDen b (2 * j) : ℝ))
  have hbdd : BddAbove S := by
    refine ⟨(cfNum b 1 : ℝ) / (cfDen b 1 : ℝ), ?_⟩
    rintro _ ⟨j, rfl⟩
    exact le_of_lt (cf_even_lt_odd hb j 0)
  have hne : S.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hlo : (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ) <
      (cfNum b (2 * (k + 1)) : ℝ) / (cfDen b (2 * (k + 1)) : ℝ) :=
    cf_even_strictMono hb (Nat.lt_succ_self k)
  have hle_sup : (cfNum b (2 * (k + 1)) : ℝ) / (cfDen b (2 * (k + 1)) : ℝ) ≤ cfReal b :=
    le_csSup hbdd ⟨k + 1, rfl⟩
  have hsup_le : cfReal b ≤
      (cfNum b (2 * (k + 1) + 1) : ℝ) / (cfDen b (2 * (k + 1) + 1) : ℝ) := by
    refine csSup_le hne ?_
    rintro _ ⟨j, rfl⟩
    exact le_of_lt (cf_even_lt_odd hb j (k + 1))
  have hhi : (cfNum b (2 * (k + 1) + 1) : ℝ) / (cfDen b (2 * (k + 1) + 1) : ℝ) <
      (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ) :=
    cf_odd_strictAnti hb (Nat.lt_succ_self k)
  exact ⟨lt_of_lt_of_le hlo hle_sup, lt_of_le_of_lt hsup_le hhi⟩

theorem cfReal_pos_and_lt_one {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    0 < cfReal b ∧ cfReal b < 1 := by
  have h0 := cfReal_strict_bounds hb 0
  have hlo : (cfNum b 0 : ℝ) / (cfDen b 0 : ℝ) = 0 := by simp [cfNum, cfDen]
  have hhi : (cfNum b 1 : ℝ) / (cfDen b 1 : ℝ) ≤ 1 := by
    dsimp [cfNum, cfDen]
    rw [Nat.cast_one]
    have hb0 : (1 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hb 0
    exact div_le_one_of_le₀ hb0 (by linarith)
  exact ⟨by linarith, lt_of_lt_of_le h0.2 hhi⟩

theorem cfReal_eq_of_forall_bounds {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) {x : ℝ}
    (hx : ∀ k : ℕ, (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ) ≤ x ∧
      x ≤ (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ)) :
    x = cfReal b := by
  by_contra hne
  let δ : ℝ := |x - cfReal b|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hq_even : (K : ℝ) ≤ (cfDen b (2 * K) : ℝ) := by
    have := (cfDen_pos hb (2 * K)).2
    exact_mod_cast (show K ≤ cfDen b (2 * K) by omega)
  have hq0_pos : (0 : ℝ) < (cfDen b (2 * K) : ℝ) := by
    exact_mod_cast (show 0 < cfDen b (2 * K) by linarith [(cfDen_pos hb (2 * K)).1])
  have hq1_pos : (0 : ℝ) < (cfDen b (2 * K + 1) : ℝ) := by
    exact_mod_cast (show 0 < cfDen b (2 * K + 1) by linarith [(cfDen_pos hb (2 * K + 1)).1])
  have hq1_ge1 : (1 : ℝ) ≤ (cfDen b (2 * K + 1) : ℝ) := by
    exact_mod_cast (cfDen_pos hb (2 * K + 1)).1
  have hgap_eq :
      (cfNum b (2 * K + 1) : ℝ) / (cfDen b (2 * K + 1) : ℝ) -
        (cfNum b (2 * K) : ℝ) / (cfDen b (2 * K) : ℝ) =
        1 / ((cfDen b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ)) := by
    rw [div_sub_div _ _ (ne_of_gt hq1_pos) (ne_of_gt hq0_pos)]
    congr 1
    · have hdet := cf_det_alternating b (2 * K)
      have hpow : (-1 : ℤ) ^ (2 * K) = 1 := by simp [pow_mul]
      rw [hpow] at hdet
      have hreal : (cfNum b (2 * K + 1) : ℝ) * (cfDen b (2 * K) : ℝ) -
          (cfNum b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ) = 1 := by
        exact_mod_cast hdet
      linarith
    · ring
  have hcf := cfReal_strict_bounds hb K
  have hbx := hx K
  have hδ_le_gap : δ ≤ 1 / ((cfDen b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ)) := by
    dsimp [δ]
    rw [← hgap_eq, abs_le]
    constructor <;> linarith
  have hprod_gt : (1 / δ) < (cfDen b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_trans (div_pos one_pos hδ_pos) hK
    calc 1 / δ < (K : ℝ) := hK
      _ ≤ (cfDen b (2 * K) : ℝ) := hq_even
      _ ≤ (cfDen b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ) :=
          le_mul_of_one_le_right (le_of_lt hq0_pos) hq1_ge1
  have hmul1 : 1 < δ * ((cfDen b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ)) := by
    rwa [div_lt_iff₀' hδ_pos] at hprod_gt
  have hmul2 : δ * ((cfDen b (2 * K) : ℝ) * (cfDen b (2 * K + 1) : ℝ)) ≤ 1 := by
    rwa [le_div_iff₀ (mul_pos hq0_pos hq1_pos)] at hδ_le_gap
  linarith

private lemma cfShift_num_den_succ (b : ℕ → ℕ) :
    ∀ m : ℕ,
      cfNum b (m + 1) = cfDen (cfShift b 1) m ∧
      cfDen b (m + 1) = b 0 * cfDen (cfShift b 1) m + cfNum (cfShift b 1) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | k
    · simp [cfNum, cfDen]
    · simp [cfNum, cfDen, cfShift, Nat.mul_comm]
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hshift_eq : cfShift b 1 (k + 1) = b (k + 2) := by
        dsimp [cfShift]; congr 1; omega
      constructor
      · change b (k + 2) * cfNum b (k + 2) + cfNum b (k + 1) =
          cfShift b 1 (k + 1) * cfDen (cfShift b 1) (k + 1) + cfDen (cfShift b 1) k
        rw [hshift_eq]
        have h1L : cfNum b (k + 2) = cfDen (cfShift b 1) (k + 1) := h1.1
        rw [h1L, h0.1]
      · change b (k + 2) * cfDen b (k + 2) + cfDen b (k + 1) =
          b 0 * (cfShift b 1 (k + 1) * cfDen (cfShift b 1) (k + 1) + cfDen (cfShift b 1) k) +
            (cfShift b 1 (k + 1) * cfNum (cfShift b 1) (k + 1) + cfNum (cfShift b 1) k)
        rw [hshift_eq]
        have h1R : cfDen b (k + 2) = b 0 * cfDen (cfShift b 1) (k + 1) + cfNum (cfShift b 1) (k + 1) := h1.2
        rw [h1R, h0.2]
        ring

theorem cfReal_shift_one {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    cfReal b = 1 / ((b 0 : ℝ) + cfReal (cfShift b 1)) := by
  have hb1 : ∀ n, 1 ≤ cfShift b 1 n := fun n => hb (1 + n)
  let θ : ℝ := cfReal (cfShift b 1)
  have hθ_pos : 0 < θ := (cfReal_pos_and_lt_one hb1).1
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := by exact_mod_cast (show 0 < b 0 by linarith [hb 0])
  symm
  apply cfReal_eq_of_forall_bounds hb
  intro k
  constructor
  · rcases k with _ | m
    · dsimp [cfNum, cfDen]; rw [Nat.cast_zero, zero_div]
      exact div_nonneg zero_le_one (by linarith)
    · have hodd_hi : θ < (cfNum (cfShift b 1) (2 * m + 1) : ℝ) /
          (cfDen (cfShift b 1) (2 * m + 1) : ℝ) := (cfReal_strict_bounds hb1 m).2
      have hsd := cfShift_num_den_succ b (2 * m + 1)
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [hidx, hsd.1, hsd.2]
      have hq'_pos : (0 : ℝ) < (cfDen (cfShift b 1) (2 * m + 1) : ℝ) := by
        exact_mod_cast (show 0 < cfDen (cfShift b 1) (2 * m + 1) by
          linarith [(cfDen_pos hb1 (2 * m + 1)).1])
      have hden_pos : (0 : ℝ) < ((b 0 * cfDen (cfShift b 1) (2 * m + 1) +
          cfNum (cfShift b 1) (2 * m + 1) : ℕ) : ℝ) := by
        push_cast; positivity
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      push_cast
      have hmul := (lt_div_iff₀ hq'_pos).mp hodd_hi
      linarith
  · have heven_lo : (cfNum (cfShift b 1) (2 * k) : ℝ) /
        (cfDen (cfShift b 1) (2 * k) : ℝ) < θ := (cfReal_strict_bounds hb1 k).1
    have hsd := cfShift_num_den_succ b (2 * k)
    rw [hsd.1, hsd.2]
    have hq'_pos : (0 : ℝ) < (cfDen (cfShift b 1) (2 * k) : ℝ) := by
      exact_mod_cast (show 0 < cfDen (cfShift b 1) (2 * k) by
        linarith [(cfDen_pos hb1 (2 * k)).1])
    have hden_pos : (0 : ℝ) < ((b 0 * cfDen (cfShift b 1) (2 * k) +
        cfNum (cfShift b 1) (2 * k) : ℕ) : ℝ) := by
      push_cast; positivity
    rw [div_le_div_iff₀ (by linarith) hden_pos]
    push_cast
    have hmul := (div_lt_iff₀ hq'_pos).mp heven_lo
    linarith

theorem cfReal_mobius {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ k : ℕ,
      cfReal b =
        ((cfNum b (k + 1) : ℝ) + cfReal (cfShift b (k + 1)) * (cfNum b k : ℝ)) /
        ((cfDen b (k + 1) : ℝ) + cfReal (cfShift b (k + 1)) * (cfDen b k : ℝ)) := by
  intro k
  induction k with
  | zero =>
    dsimp [cfNum, cfDen]
    simpa [add_comm] using cfReal_shift_one hb
  | succ m ih =>
    have hbm1 : ∀ n, 1 ≤ cfShift b (m + 1) n := fun n => hb (m + 1 + n)
    have hbm2 : ∀ n, 1 ≤ cfShift b (m + 2) n := fun n => hb (m + 2 + n)
    have hshift_shift : cfShift (cfShift b (m + 1)) 1 = cfShift b (m + 2) := by
      funext j; dsimp [cfShift]; congr 1; omega
    have hθ_step : cfReal (cfShift b (m + 1)) =
        1 / ((b (m + 1) : ℝ) + cfReal (cfShift b (m + 2))) := by
      have h1 := cfReal_shift_one hbm1
      dsimp [cfShift] at h1
      rw [Nat.add_zero] at h1
      rwa [hshift_shift] at h1
    let θ₂ : ℝ := cfReal (cfShift b (m + 2))
    have hθ₂_pos : 0 < θ₂ := (cfReal_pos_and_lt_one hbm2).1
    have hbm_pos : (0 : ℝ) < (b (m + 1) : ℝ) := by
      exact_mod_cast (show 0 < b (m + 1) by linarith [hb (m + 1)])
    have hsum_ne : (b (m + 1) : ℝ) + θ₂ ≠ 0 := by linarith
    have hqm1_pos : (0 : ℝ) < (cfDen b (m + 1) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (m + 1) by linarith [(cfDen_pos hb (m + 1)).1])
    have hqm_pos : (0 : ℝ) < (cfDen b m : ℝ) := by
      exact_mod_cast (show 0 < cfDen b m by linarith [(cfDen_pos hb m).1])
    have hden1_ne :
        (cfDen b (m + 1) : ℝ) + (1 / ((b (m + 1) : ℝ) + θ₂)) * (cfDen b m : ℝ) ≠ 0 :=
      ne_of_gt (add_pos hqm1_pos (mul_pos (div_pos one_pos (by linarith)) hqm_pos))
    have hden2_ne : (cfDen b (m + 2) : ℝ) + θ₂ * (cfDen b (m + 1) : ℝ) ≠ 0 := by
      have hqm2_pos : (0 : ℝ) < (cfDen b (m + 2) : ℝ) := by
        exact_mod_cast (show 0 < cfDen b (m + 2) by linarith [(cfDen_pos hb (m + 2)).1])
      exact ne_of_gt (add_pos hqm2_pos (mul_pos hθ₂_pos hqm1_pos))
    rw [ih, hθ_step]
    change ((cfNum b (m + 1) : ℝ) + (1 / ((b (m + 1) : ℝ) + θ₂)) * (cfNum b m : ℝ)) /
        ((cfDen b (m + 1) : ℝ) + (1 / ((b (m + 1) : ℝ) + θ₂)) * (cfDen b m : ℝ)) =
        ((cfNum b (m + 2) : ℝ) + θ₂ * (cfNum b (m + 1) : ℝ)) /
        ((cfDen b (m + 2) : ℝ) + θ₂ * (cfDen b (m + 1) : ℝ))
    have hnum_rec : (cfNum b (m + 2) : ℝ) =
        (b (m + 1) : ℝ) * (cfNum b (m + 1) : ℝ) + (cfNum b m : ℝ) := by
      dsimp [cfNum]; push_cast; ring
    have hden_rec : (cfDen b (m + 2) : ℝ) =
        (b (m + 1) : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ) := by
      dsimp [cfDen]; push_cast; ring
    rw [div_eq_div_iff hden1_ne hden2_ne, hnum_rec, hden_rec]
    field_simp [hsum_ne]
    ring

/-- **Full Sequence Injectivity of Simple Continued Fractions**:
if `∀ n, 1 ≤ b₁ n` and `∀ n, 1 ≤ b₂ n`, then `cfReal b₁ = cfReal b₂ → b₁ = b₂`. -/
theorem cfReal_injective {b₁ b₂ : ℕ → ℕ}
    (hb₁ : ∀ n, 1 ≤ b₁ n) (hb₂ : ∀ n, 1 ≤ b₂ n)
    (heq : cfReal b₁ = cfReal b₂) : b₁ = b₂ := by
  have hstep : ∀ {c₁ c₂ : ℕ → ℕ},
      (∀ n, 1 ≤ c₁ n) → (∀ n, 1 ≤ c₂ n) → cfReal c₁ = cfReal c₂ →
      c₁ 0 = c₂ 0 ∧ cfReal (cfShift c₁ 1) = cfReal (cfShift c₂ 1) := by
    intro c₁ c₂ hc₁ hc₂ hcf
    have hs1 := cfReal_shift_one hc₁
    have hs2 := cfReal_shift_one hc₂
    have hθ₁ : 0 < cfReal (cfShift c₁ 1) ∧ cfReal (cfShift c₁ 1) < 1 :=
      cfReal_pos_and_lt_one (b := cfShift c₁ 1) (fun n => hc₁ (1 + n))
    have hθ₂ : 0 < cfReal (cfShift c₂ 1) ∧ cfReal (cfShift c₂ 1) < 1 :=
      cfReal_pos_and_lt_one (b := cfShift c₂ 1) (fun n => hc₂ (1 + n))
    have hc10 : (0 : ℝ) < (c₁ 0 : ℝ) := by exact_mod_cast (show 0 < c₁ 0 by linarith [hc₁ 0])
    have hc20 : (0 : ℝ) < (c₂ 0 : ℝ) := by exact_mod_cast (show 0 < c₂ 0 by linarith [hc₂ 0])
    have hrec_eq :
        1 / ((c₁ 0 : ℝ) + cfReal (cfShift c₁ 1)) =
          1 / ((c₂ 0 : ℝ) + cfReal (cfShift c₂ 1)) := by
      rw [← hs1, ← hs2, hcf]
    have hsum_eq :
        (c₁ 0 : ℝ) + cfReal (cfShift c₁ 1) = (c₂ 0 : ℝ) + cfReal (cfShift c₂ 1) := by
      have h1_ne : (c₁ 0 : ℝ) + cfReal (cfShift c₁ 1) ≠ 0 := by linarith
      have h2_ne : (c₂ 0 : ℝ) + cfReal (cfShift c₂ 1) ≠ 0 := by linarith
      rw [div_eq_div_iff h1_ne h2_ne] at hrec_eq
      linarith
    have hdiff_lt1 : |((c₁ 0 : ℤ) : ℝ) - ((c₂ 0 : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    have hint_eq : (c₁ 0 : ℤ) = (c₂ 0 : ℤ) := by
      by_contra hne
      have : (1 : ℝ) ≤ |((c₁ 0 : ℤ) - (c₂ 0 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      push_cast at this hdiff_lt1
      linarith
    have hnat0 : c₁ 0 = c₂ 0 := Int.ofNat.inj hint_eq
    refine ⟨hnat0, ?_⟩
    rw [hnat0] at hsum_eq
    linarith
  have hall : ∀ n : ℕ,
      cfReal (cfShift b₁ n) = cfReal (cfShift b₂ n) ∧ b₁ n = b₂ n := by
    intro n
    induction n with
    | zero =>
      have h0 : cfShift b₁ 0 = b₁ := by funext j; simp [cfShift]
      have h0' : cfShift b₂ 0 = b₂ := by funext j; simp [cfShift]
      rw [h0, h0']
      exact ⟨heq, (hstep hb₁ hb₂ heq).1⟩
    | succ m ihm =>
      have hsm1 : cfShift (cfShift b₁ m) 1 = cfShift b₁ (m + 1) := by
        funext j; dsimp [cfShift]; congr 1; omega
      have hsm2 : cfShift (cfShift b₂ m) 1 = cfShift b₂ (m + 1) := by
        funext j; dsimp [cfShift]; congr 1; omega
      have h1 := hstep (c₁ := cfShift b₁ m) (c₂ := cfShift b₂ m)
        (fun k => hb₁ (m + k)) (fun k => hb₂ (m + k)) ihm.1
      rw [hsm1, hsm2] at h1
      have h2 := hstep (c₁ := cfShift b₁ (m + 1)) (c₂ := cfShift b₂ (m + 1))
        (fun k => hb₁ (m + 1 + k)) (fun k => hb₂ (m + 1 + k)) h1.2
      dsimp [cfShift] at h2
      rw [Nat.add_zero] at h2
      exact ⟨h1.2, h2.1⟩
  funext n
  exact (hall n).2

theorem cfNum_congr_prefix {b₁ b₂ : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ j < n, b₁ j = b₂ j) → cfNum b₁ n = cfNum b₂ n ∧ cfDen b₁ n = cfDen b₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpre
    rcases n with _ | _ | m
    · simp [cfNum, cfDen]
    · dsimp [cfNum, cfDen]; rw [hpre 0 (by omega)]; exact ⟨rfl, rfl⟩
    · have h1 := ih (m + 1) (by omega) (fun j hj => hpre j (by omega))
      have h0 := ih m (by omega) (fun j hj => hpre j (by omega))
      have hbm := hpre (m + 1) (by omega)
      dsimp [cfNum, cfDen]
      rw [hbm, h1.1, h0.1, h1.2, h0.2]
      exact ⟨rfl, rfl⟩

/-- Prefix closeness lemma: if `b₁` and `b₂` agree on their first `k + 1` partial quotients, then
`|cfReal b₁ - cfReal b₂| ≤ 1 / (q_k · q_{k+1})`. -/
theorem cfReal_prefix_close {b₁ b₂ : ℕ → ℕ}
    (hb₁ : ∀ n, 1 ≤ b₁ n) (hb₂ : ∀ n, 1 ≤ b₂ n) {k : ℕ}
    (hpre : ∀ j < k + 1, b₁ j = b₂ j) :
    |cfReal b₁ - cfReal b₂| ≤
      1 / ((cfDen b₁ k : ℝ) * (cfDen b₁ (k + 1) : ℝ)) := by
  have hc_k1 := cfNum_congr_prefix hpre
  have hc_k := cfNum_congr_prefix (n := k) (fun j hj => hpre j (by omega))
  have hm1 := cfReal_mobius hb₁ k
  have hm2 := cfReal_mobius hb₂ k
  rw [hc_k1.1, hc_k1.2, hc_k.1, hc_k.2] at hm1
  let θ₁ : ℝ := cfReal (cfShift b₁ (k + 1))
  let θ₂ : ℝ := cfReal (cfShift b₂ (k + 1))
  have hθ₁ : 0 < θ₁ ∧ θ₁ < 1 :=
    cfReal_pos_and_lt_one (b := cfShift b₁ (k + 1)) (fun n => hb₁ (k + 1 + n))
  have hθ₂ : 0 < θ₂ ∧ θ₂ < 1 :=
    cfReal_pos_and_lt_one (b := cfShift b₂ (k + 1)) (fun n => hb₂ (k + 1 + n))
  let p₁ : ℝ := (cfNum b₂ (k + 1) : ℝ)
  let p₀ : ℝ := (cfNum b₂ k : ℝ)
  let q₁ : ℝ := (cfDen b₂ (k + 1) : ℝ)
  let q₀ : ℝ := (cfDen b₂ k : ℝ)
  have hq₁_pos : 0 < q₁ := by
    dsimp [q₁]; exact_mod_cast (show 0 < cfDen b₂ (k + 1) by linarith [(cfDen_pos hb₂ (k + 1)).1])
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]; exact_mod_cast (show 0 < cfDen b₂ k by linarith [(cfDen_pos hb₂ k).1])
  have hd1_pos : 0 < q₁ + θ₁ * q₀ := add_pos hq₁_pos (mul_pos hθ₁.1 hq₀_pos)
  have hd2_pos : 0 < q₁ + θ₂ * q₀ := add_pos hq₁_pos (mul_pos hθ₂.1 hq₀_pos)
  have hdiff_id :
      (p₁ + θ₁ * p₀) / (q₁ + θ₁ * q₀) - (p₁ + θ₂ * p₀) / (q₁ + θ₂ * q₀) =
        ((p₀ * q₁ - p₁ * q₀) * (θ₁ - θ₂)) / ((q₁ + θ₁ * q₀) * (q₁ + θ₂ * q₀)) := by
    rw [div_sub_div _ _ (ne_of_gt hd1_pos) (ne_of_gt hd2_pos)]
    congr 1; ring
  have hdet_abs : |p₀ * q₁ - p₁ * q₀| = 1 := by
    have hdet := cf_det_alternating b₂ k
    have hreal : p₁ * q₀ - p₀ * q₁ = ((-1 : ℤ) ^ k : ℝ) := by
      dsimp [p₁, p₀, q₁, q₀]; exact_mod_cast hdet
    have hneg : p₀ * q₁ - p₁ * q₀ = -((-1 : ℤ) ^ k : ℝ) := by linarith
    rw [hneg, abs_neg]
    push_cast
    simp [abs_pow]
  have hθ_diff : |θ₁ - θ₂| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hden_ge : q₀ * q₁ ≤ (q₁ + θ₁ * q₀) * (q₁ + θ₂ * q₀) := by
    have hq₀_le_q₁ : q₀ ≤ q₁ := by
      dsimp [q₀, q₁]; exact_mod_cast cfDen_mono_succ hb₂ k
    have hl1 : q₀ ≤ q₁ + θ₁ * q₀ := by linarith [mul_pos hθ₁.1 hq₀_pos]
    have hl2 : q₁ ≤ q₁ + θ₂ * q₀ := by linarith [mul_pos hθ₂.1 hq₀_pos]
    exact mul_le_mul hl1 hl2 (le_of_lt hq₁_pos) (le_of_lt hd1_pos)
  rw [hm1, hm2, hc_k.2, hc_k1.2]
  change |(p₁ + θ₁ * p₀) / (q₁ + θ₁ * q₀) - (p₁ + θ₂ * p₀) / (q₁ + θ₂ * q₀)| ≤ 1 / (q₀ * q₁)
  rw [hdiff_id, abs_div, abs_mul, hdet_abs, one_mul, abs_of_pos (mul_pos hd1_pos hd2_pos)]
  calc |θ₁ - θ₂| / ((q₁ + θ₁ * q₀) * (q₁ + θ₂ * q₀))
      ≤ 1 / ((q₁ + θ₁ * q₀) * (q₁ + θ₂ * q₀)) :=
        div_le_div_of_nonneg_right hθ_diff (le_of_lt (mul_pos hd1_pos hd2_pos))
    _ ≤ 1 / (q₀ * q₁) :=
        one_div_le_one_div_of_le (mul_pos hq₀_pos hq₁_pos) hden_ge

/-- Exact periodic value `[0; 2 a, 2 a, 2 a, …] = √(a² + 1) - a` for every `a ≥ 1`. -/
theorem cfReal_const_two_mul {a : ℕ} (ha : 1 ≤ a) :
    cfReal (fun _ => 2 * a) = Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ) := by
  let b : ℕ → ℕ := fun _ => 2 * a
  have hb : ∀ n, 1 ≤ b n := fun _ => by dsimp [b]; omega
  let θ : ℝ := Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ)
  have hd_sq : (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) ^ 2 = (a : ℝ) ^ 2 + 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have hlt : (a : ℝ) < Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      rw [← Real.sqrt_sq ha_nn]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      push_cast; linarith
    linarith
  have hfp : θ = 1 / ((2 * a : ℝ) + θ) := by
    have hsum_pos : 0 < (2 * a : ℝ) + θ := by
      have : (0 : ℝ) < (2 * a : ℝ) := by positivity
      linarith
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    dsimp [θ]
    calc (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ)) *
          ((2 * a : ℝ) + (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) - (a : ℝ)))
        = (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) ^ 2 - (a : ℝ) ^ 2 := by ring
      _ = 1 := by rw [hd_sq]; ring
  have hmob : ∀ k : ℕ,
      θ = ((cfNum b (k + 1) : ℝ) + θ * (cfNum b k : ℝ)) /
          ((cfDen b (k + 1) : ℝ) + θ * (cfDen b k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      dsimp [cfNum, cfDen, b]
      push_cast
      simpa [add_comm] using hfp
    | succ m ih =>
      have hsum_pos : 0 < (2 * a : ℝ) + θ := by
        have : (0 : ℝ) < (2 * a : ℝ) := by positivity
        linarith
      have hqm1_pos : (0 : ℝ) < (cfDen b (m + 1) : ℝ) := by
        exact_mod_cast (show 0 < cfDen b (m + 1) by linarith [(cfDen_pos hb (m + 1)).1])
      have hqm_pos : (0 : ℝ) < (cfDen b m : ℝ) := by
        exact_mod_cast (show 0 < cfDen b m by linarith [(cfDen_pos hb m).1])
      have hqm2_pos : (0 : ℝ) < (cfDen b (m + 2) : ℝ) := by
        exact_mod_cast (show 0 < cfDen b (m + 2) by linarith [(cfDen_pos hb (m + 2)).1])
      have hd1_ne :
          (cfDen b (m + 1) : ℝ) + (1 / ((2 * a : ℝ) + θ)) * (cfDen b m : ℝ) ≠ 0 :=
        ne_of_gt (add_pos hqm1_pos (mul_pos (div_pos one_pos hsum_pos) hqm_pos))
      have hd2_ne : (cfDen b (m + 2) : ℝ) + θ * (cfDen b (m + 1) : ℝ) ≠ 0 :=
        ne_of_gt (add_pos hqm2_pos (mul_pos hθ_pos hqm1_pos))
      have hnum_rec : (cfNum b (m + 2) : ℝ) =
          (2 * a : ℝ) * (cfNum b (m + 1) : ℝ) + (cfNum b m : ℝ) := by
        dsimp [cfNum, b]; push_cast; ring
      have hden_rec : (cfDen b (m + 2) : ℝ) =
          (2 * a : ℝ) * (cfDen b (m + 1) : ℝ) + (cfDen b m : ℝ) := by
        dsimp [cfDen, b]; push_cast; ring
      calc θ = ((cfNum b (m + 1) : ℝ) + θ * (cfNum b m : ℝ)) /
              ((cfDen b (m + 1) : ℝ) + θ * (cfDen b m : ℝ)) := ih
        _ = ((cfNum b (m + 1) : ℝ) + (1 / ((2 * a : ℝ) + θ)) * (cfNum b m : ℝ)) /
              ((cfDen b (m + 1) : ℝ) + (1 / ((2 * a : ℝ) + θ)) * (cfDen b m : ℝ)) := by
            nth_rw 1 [hfp]; nth_rw 2 [hfp]
        _ = ((cfNum b (m + 2) : ℝ) + θ * (cfNum b (m + 1) : ℝ)) /
              ((cfDen b (m + 2) : ℝ) + θ * (cfDen b (m + 1) : ℝ)) := by
            rw [div_eq_div_iff hd1_ne hd2_ne, hnum_rec, hden_rec]
            field_simp [ne_of_gt hsum_pos]
            ring
  symm
  apply cfReal_eq_of_forall_bounds hb
  intro k
  constructor
  · have hm := hmob (2 * k)
    have hq1_pos : (0 : ℝ) < (cfDen b (2 * k + 1) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (2 * k + 1) by linarith [(cfDen_pos hb (2 * k + 1)).1])
    have hq0_pos : (0 : ℝ) < (cfDen b (2 * k) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (2 * k) by linarith [(cfDen_pos hb (2 * k)).1])
    have hd_pos : 0 < (cfDen b (2 * k + 1) : ℝ) + θ * (cfDen b (2 * k) : ℝ) :=
      add_pos hq1_pos (mul_pos hθ_pos hq0_pos)
    change (cfNum b (2 * k) : ℝ) / (cfDen b (2 * k) : ℝ) ≤ θ
    rw [hm, div_le_div_iff₀ hq0_pos hd_pos]
    have hdet := cf_det_alternating b (2 * k)
    have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow] at hdet
    have hreal : (cfNum b (2 * k + 1) : ℝ) * (cfDen b (2 * k) : ℝ) -
        (cfNum b (2 * k) : ℝ) * (cfDen b (2 * k + 1) : ℝ) = 1 := by
      exact_mod_cast hdet
    linarith
  · have hm : θ = ((cfNum b (2 * k + 2) : ℝ) + θ * (cfNum b (2 * k + 1) : ℝ)) /
        ((cfDen b (2 * k + 2) : ℝ) + θ * (cfDen b (2 * k + 1) : ℝ)) := hmob (2 * k + 1)
    have hq2_pos : (0 : ℝ) < (cfDen b (2 * k + 2) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (2 * k + 2) by linarith [(cfDen_pos hb (2 * k + 2)).1])
    have hq1_pos : (0 : ℝ) < (cfDen b (2 * k + 1) : ℝ) := by
      exact_mod_cast (show 0 < cfDen b (2 * k + 1) by linarith [(cfDen_pos hb (2 * k + 1)).1])
    have hd_pos : 0 < (cfDen b (2 * k + 2) : ℝ) + θ * (cfDen b (2 * k + 1) : ℝ) :=
      add_pos hq2_pos (mul_pos hθ_pos hq1_pos)
    change θ ≤ (cfNum b (2 * k + 1) : ℝ) / (cfDen b (2 * k + 1) : ℝ)
    rw [hm, div_le_div_iff₀ hd_pos hq1_pos]
    have hdet := cf_det_alternating b (2 * k + 1)
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow] at hdet
    have hreal : (cfNum b (2 * k + 2) : ℝ) * (cfDen b (2 * k + 1) : ℝ) -
        (cfNum b (2 * k + 1) : ℝ) * (cfDen b (2 * k + 2) : ℝ) = -1 := by
      exact_mod_cast hdet
    linarith

/-- **Universal Badly-Approximable Theorem for Bounded Continued Fractions**:
whenever `1 ≤ b n ≤ M` for all `n ∈ ℕ`, `cfReal b ∈ Bad(ℝ)` with explicit constant
`1 / ((M + 1)(M + 2))`. -/
theorem isBadlyApproxReal_cfReal {b : ℕ → ℕ} {M : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hM : ∀ n, b n ≤ M) :
    (∀ q : ℕ, 1 ≤ q →
      1 / (((M + 1) * (M + 2) : ℕ) : ℝ) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * cfReal b)) ∧
    IsBadlyApproxReal (cfReal b) := by
  have hmain : ∀ q : ℕ, 1 ≤ q →
      1 / (((M + 1) * (M + 2) : ℕ) : ℝ) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * cfReal b) := by
    intro q hq1
    have hex : ∃ m : ℕ, q < cfDen b m :=
      ⟨q + 1, lt_of_lt_of_le (Nat.lt_succ_self q) (cfDen_pos hb (q + 1)).2⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_gt : q < cfDen b n₀ := Nat.find_spec hex
    have hn₀_ne : n₀ ≠ 0 := by
      intro h0
      rw [h0] at hn₀_gt
      dsimp [cfDen] at hn₀_gt
      omega
    let n : ℕ := n₀ - 1
    have hn_succ : n + 1 = n₀ := by omega
    have hq_hi : q < cfDen b (n + 1) := by rwa [hn_succ]
    have hq_lo : cfDen b n ≤ q := by
      by_contra hlt
      exact Nat.find_min hex (show n < n₀ by omega) (lt_of_not_ge hlt)
    let p : ℤ := round ((q : ℝ) * cfReal b)
    have hdet_nz : p * (cfDen b (n + 1) : ℤ) - (q : ℤ) * (cfNum b (n + 1) : ℤ) ≠ 0 := by
      intro hzero
      have hpeq : (q : ℤ) * (cfNum b (n + 1) : ℤ) = p * (cfDen b (n + 1) : ℤ) := by linarith
      have hcf_det := cf_det_alternating b n
      have hmul_q :
          (q : ℤ) * (-1 : ℤ) ^ n =
            (cfDen b (n + 1) : ℤ) * (p * (cfDen b n : ℤ) - (q : ℤ) * (cfNum b n : ℤ)) := by
        calc (q : ℤ) * (-1 : ℤ) ^ n
            = (q : ℤ) * ((cfNum b (n + 1) : ℤ) * (cfDen b n : ℤ) -
                (cfNum b n : ℤ) * (cfDen b (n + 1) : ℤ)) := by rw [hcf_det]
          _ = ((q : ℤ) * (cfNum b (n + 1) : ℤ)) * (cfDen b n : ℤ) -
                (q : ℤ) * (cfNum b n : ℤ) * (cfDen b (n + 1) : ℤ) := by ring
          _ = (p * (cfDen b (n + 1) : ℤ)) * (cfDen b n : ℤ) -
                (q : ℤ) * (cfNum b n : ℤ) * (cfDen b (n + 1) : ℤ) := by rw [hpeq]
          _ = (cfDen b (n + 1) : ℤ) * (p * (cfDen b n : ℤ) - (q : ℤ) * (cfNum b n : ℤ)) := by ring
      have hnat_abs := congrArg Int.natAbs hmul_q
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
        show (-1 : ℤ).natAbs = 1 from rfl, one_pow, mul_one] at hnat_abs
      let k : ℕ := (p * (cfDen b n : ℤ) - (q : ℤ) * (cfNum b n : ℤ)).natAbs
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        change q = cfDen b (n + 1) * k at hnat_abs
        rw [this, mul_zero] at hnat_abs
        omega
      have hge : cfDen b (n + 1) ≤ q := by
        change q = cfDen b (n + 1) * k at hnat_abs
        rw [hnat_abs]
        exact Nat.le_mul_of_pos_right _ hk_pos
      omega
    have hone_int : (1 : ℝ) ≤
        |(p : ℝ) * (cfDen b (n + 1) : ℝ) - (q : ℝ) * (cfNum b (n + 1) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hdet_nz
    have hqn1_le_mul : cfDen b (n + 1) ≤ (M + 1) * cfDen b n := by
      rcases n with _ | m
      · dsimp [cfDen]; have := hM 0; omega
      · dsimp [cfDen]
        have hbm : b (m + 1) ≤ M := hM (m + 1)
        have hmono : cfDen b m ≤ cfDen b (m + 1) := cfDen_mono_succ hb m
        calc b (m + 1) * cfDen b (m + 1) + cfDen b m
            ≤ M * cfDen b (m + 1) + cfDen b (m + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hbm) hmono
          _ = (M + 1) * cfDen b (m + 1) := by ring
    have hqn2_ratio :
        (M + 2) * q < (M + 1) * cfDen b (n + 2) := by
      have hqn2_ge : cfDen b (n + 1) + cfDen b n ≤ cfDen b (n + 2) := by
        dsimp [cfDen]
        have hbm : 1 ≤ b (n + 1) := hb (n + 1)
        have hmul : cfDen b (n + 1) ≤ b (n + 1) * cfDen b (n + 1) :=
          Nat.le_mul_of_pos_left _ hbm
        omega
      calc (M + 2) * q < (M + 2) * cfDen b (n + 1) :=
            Nat.mul_lt_mul_of_pos_left hq_hi (by omega)
        _ = (M + 1) * cfDen b (n + 1) + cfDen b (n + 1) := by ring
        _ ≤ (M + 1) * cfDen b (n + 1) + (M + 1) * cfDen b n :=
            Nat.add_le_add_left hqn1_le_mul _
        _ = (M + 1) * (cfDen b (n + 1) + cfDen b n) := by ring
        _ ≤ (M + 1) * cfDen b (n + 2) := Nat.mul_le_mul_left _ hqn2_ge
    have hconv_err :
        |(cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)| <
          1 / (cfDen b (n + 2) : ℝ) := by
      have hmob := cfReal_mobius hb (n + 1)
      let θ₂ : ℝ := cfReal (cfShift b (n + 2))
      have hθ₂_pos : 0 < θ₂ := (cfReal_pos_and_lt_one (fun k => hb (n + 2 + k))).1
      have hqn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := by
        exact_mod_cast (show 0 < cfDen b (n + 2) by linarith [(cfDen_pos hb (n + 2)).1])
      have hqn1_pos : (0 : ℝ) < (cfDen b (n + 1) : ℝ) := by
        exact_mod_cast (show 0 < cfDen b (n + 1) by linarith [(cfDen_pos hb (n + 1)).1])
      have hd_pos : 0 < (cfDen b (n + 2) : ℝ) + θ₂ * (cfDen b (n + 1) : ℝ) :=
        add_pos hqn2_pos (mul_pos hθ₂_pos hqn1_pos)
      have hid :
          (cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ) =
            (((cfNum b (n + 2) : ℝ) * (cfDen b (n + 1) : ℝ) -
              (cfNum b (n + 1) : ℝ) * (cfDen b (n + 2) : ℝ)) /
              ((cfDen b (n + 2) : ℝ) + θ₂ * (cfDen b (n + 1) : ℝ))) := by
        rw [hmob]
        change (cfDen b (n + 1) : ℝ) *
            (((cfNum b (n + 2) : ℝ) + θ₂ * (cfNum b (n + 1) : ℝ)) /
              ((cfDen b (n + 2) : ℝ) + θ₂ * (cfDen b (n + 1) : ℝ))) - (cfNum b (n + 1) : ℝ) = _
        field_simp [ne_of_gt hd_pos]
        ring
      have hdet_abs :
          |(cfNum b (n + 2) : ℝ) * (cfDen b (n + 1) : ℝ) -
            (cfNum b (n + 1) : ℝ) * (cfDen b (n + 2) : ℝ)| = 1 := by
        have hdet := cf_det_alternating b (n + 1)
        have hreal : (cfNum b (n + 2) : ℝ) * (cfDen b (n + 1) : ℝ) -
            (cfNum b (n + 1) : ℝ) * (cfDen b (n + 2) : ℝ) = ((-1 : ℤ) ^ (n + 1) : ℝ) := by
          exact_mod_cast hdet
        rw [hreal]
        push_cast
        simp [abs_pow]
      rw [hid, abs_div, hdet_abs, abs_of_pos hd_pos]
      exact one_div_lt_one_div_of_lt hqn2_pos (by linarith [mul_pos hθ₂_pos hqn1_pos])
    have htri :
        (1 : ℝ) ≤ (cfDen b (n + 1) : ℝ) * nearestIntDist ((q : ℝ) * cfReal b) +
          (q : ℝ) * |(cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)| := by
      have hsplit :
          (p : ℝ) * (cfDen b (n + 1) : ℝ) - (q : ℝ) * (cfNum b (n + 1) : ℝ) =
            -((cfDen b (n + 1) : ℝ) * ((q : ℝ) * cfReal b - (p : ℝ))) +
              (q : ℝ) * ((cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)) := by ring
      calc (1 : ℝ)
          ≤ |(p : ℝ) * (cfDen b (n + 1) : ℝ) - (q : ℝ) * (cfNum b (n + 1) : ℝ)| := hone_int
        _ ≤ |-((cfDen b (n + 1) : ℝ) * ((q : ℝ) * cfReal b - (p : ℝ)))| +
              |(q : ℝ) * ((cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ))| := by
            rw [hsplit]; exact abs_add_le _ _
        _ = (cfDen b (n + 1) : ℝ) * nearestIntDist ((q : ℝ) * cfReal b) +
              (q : ℝ) * |(cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)| := by
            have ha1 :
                |-((cfDen b (n + 1) : ℝ) * ((q : ℝ) * cfReal b - (p : ℝ)))| =
                  (cfDen b (n + 1) : ℝ) * nearestIntDist ((q : ℝ) * cfReal b) := by
              rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (cfDen b (n + 1)))]
              rfl
            have ha2 :
                |(q : ℝ) * ((cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ))| =
                  (q : ℝ) * |(cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
            rw [ha1, ha2]
    have hq_err_lt :
        (q : ℝ) * |(cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)| <
          ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqn2_pos : (0 : ℝ) < (cfDen b (n + 2) : ℝ) := by
        exact_mod_cast (show 0 < cfDen b (n + 2) by linarith [(cfDen_pos hb (n + 2)).1])
      have hm2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
      calc (q : ℝ) * |(cfDen b (n + 1) : ℝ) * cfReal b - (cfNum b (n + 1) : ℝ)|
          < (q : ℝ) * (1 / (cfDen b (n + 2) : ℝ)) :=
            mul_lt_mul_of_pos_left hconv_err hq_pos
        _ = (q : ℝ) / (cfDen b (n + 2) : ℝ) := mul_one_div _ _
        _ < ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) := by
            rw [div_lt_div_iff₀ hqn2_pos hm2_pos]
            have hreal : (((M + 2) * q : ℕ) : ℝ) < (((M + 1) * cfDen b (n + 2) : ℕ) : ℝ) := by
              exact_mod_cast hqn2_ratio
            push_cast at hreal ⊢
            linarith
    have hqn1_le_Mq : (cfDen b (n + 1) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (q : ℝ) := by
      have : cfDen b (n + 1) ≤ (M + 1) * q :=
        le_trans hqn1_le_mul (Nat.mul_le_mul_left (M + 1) hq_lo)
      exact_mod_cast this
    have hrem_ge :
        1 / ((M + 2 : ℕ) : ℝ) ≤
          (cfDen b (n + 1) : ℝ) * nearestIntDist ((q : ℝ) * cfReal b) := by
      have hm2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
      have hsub_eq : 1 - ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) = 1 / ((M + 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hm2_pos]; push_cast; ring
      linarith
    have hmul_ge :
        1 / ((M + 2 : ℕ) : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * cfReal b)) := by
      calc 1 / ((M + 2 : ℕ) : ℝ)
          ≤ (cfDen b (n + 1) : ℝ) * nearestIntDist ((q : ℝ) * cfReal b) := hrem_ge
        _ ≤ (((M + 1 : ℕ) : ℝ) * (q : ℝ)) * nearestIntDist ((q : ℝ) * cfReal b) :=
            mul_le_mul_of_nonneg_right hqn1_le_Mq (nearestIntDist_nonneg _)
        _ = ((M + 1 : ℕ) : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * cfReal b)) := by ring
    have hm1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hm2_pos] at hmul_ge
    push_cast at hmul_ge ⊢
    nlinarith
  exact ⟨hmain, ⟨1 / (((M + 1) * (M + 2) : ℕ) : ℝ), div_pos one_pos (by positivity), hmain⟩⟩

/-! ## Section 2: Uncountable Hard-Core `Bad(ℝ)²` Cantor Family Satisfying Littlewood's Conjecture -/

theorem not_isSquare_sq_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ IsSquare (a ^ 2 + 1) := by
  rintro ⟨r, hr⟩
  by_cases hle : r ≤ a
  · have : r * r ≤ a * a := Nat.mul_le_mul hle hle
    nlinarith
  · have hge : a + 1 ≤ r := by omega
    have : (a + 1) * (a + 1) ≤ r * r := Nat.mul_le_mul hge hge
    nlinarith

/-- Super-linearly separated index positions `k_r ≥ 1` for the Cantor separator bits. -/
def cantorSepPos (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => cantorSepPos a r + 1 + ((a + 1) * (4 * cantorSepPos a r + 4) + r + 3)

theorem cantorSepPos_strictMono (a : ℕ) : StrictMono (cantorSepPos a) :=
  strictMono_nat_of_lt_succ (fun r => by dsimp [cantorSepPos]; omega)

theorem cantorSepPos_ge (a r : ℕ) : 1 ≤ cantorSepPos a r ∧ r + 1 ≤ cantorSepPos a r := by
  induction r with
  | zero => simp [cantorSepPos]
  | succ m ih => dsimp [cantorSepPos]; omega

/-- Continued-fraction partial-quotient sequence for the Cantor family:
at `n = cantorSepPos a r`, emits `2 a + 1` (`ω r = true`) or `2 a - 1` (`ω r = false`);
at all intermediate positions, emits `2 a`. -/
noncomputable def cantorPQSeq (a : ℕ) (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ r : ℕ, cantorSepPos a r = n then
    if ω (Classical.choose h) then 2 * a + 1 else 2 * a - 1
  else
    2 * a

/-- Explicit Cantor embedding `(ℕ → Bool) → ℝ` into `Bad(ℝ)` paired with `√(a² + 1)`. -/
noncomputable def hardCoreBadCantor (a : ℕ) (ω : ℕ → Bool) : ℝ :=
  cfReal (cantorPQSeq a ω)

theorem cantorPQSeq_at_sepPos (a : ℕ) (ω : ℕ → Bool) (r : ℕ) :
    cantorPQSeq a ω (cantorSepPos a r) = if ω r then 2 * a + 1 else 2 * a - 1 := by
  classical
  have hex : ∃ s : ℕ, cantorSepPos a s = cantorSepPos a r := ⟨r, rfl⟩
  dsimp [cantorPQSeq]
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = r :=
    (cantorSepPos_strictMono a).injective (Classical.choose_spec hex)
  rw [heq]

theorem cantorPQSeq_zero (a : ℕ) (ω : ℕ → Bool) :
    cantorPQSeq a ω 0 = 2 * a := by
  classical
  have hnot : ¬ ∃ r : ℕ, cantorSepPos a r = 0 := by
    rintro ⟨r, hr⟩
    have := (cantorSepPos_ge a r).1
    omega
  dsimp [cantorPQSeq]
  simp only [hnot, ↓reduceDIte]

theorem cantorPQSeq_between (a : ℕ) (ω : ℕ → Bool) (r : ℕ) {j : ℕ}
    (hj : j < (a + 1) * (4 * cantorSepPos a r + 4) + r + 3) :
    cantorPQSeq a ω (cantorSepPos a r + 1 + j) = 2 * a := by
  classical
  have hnot : ¬ ∃ s : ℕ, cantorSepPos a s = cantorSepPos a r + 1 + j := by
    rintro ⟨s, hs⟩
    rcases le_or_gt s r with hle | hgt
    · have : cantorSepPos a s ≤ cantorSepPos a r :=
        (cantorSepPos_strictMono a).monotone hle
      omega
    · have : cantorSepPos a (r + 1) ≤ cantorSepPos a s :=
        (cantorSepPos_strictMono a).monotone hgt
      dsimp [cantorSepPos] at this
      omega
  dsimp [cantorPQSeq]
  simp only [hnot, ↓reduceDIte]

theorem cantorPQSeq_bounds {a : ℕ} (ha : 1 ≤ a) (ω : ℕ → Bool) (n : ℕ) :
    1 ≤ cantorPQSeq a ω n ∧ cantorPQSeq a ω n ≤ 2 * a + 1 := by
  classical
  dsimp [cantorPQSeq]
  split_ifs <;> omega

/-- **Injectivity of the Hard-Core Cantor Map `(ℕ → Bool) ↪ ℝ`**. -/
theorem hardCoreBadCantor_injective {a : ℕ} (ha : 1 ≤ a) :
    Function.Injective (hardCoreBadCantor a) := by
  intro ω₁ ω₂ heq
  have hseq : cantorPQSeq a ω₁ = cantorPQSeq a ω₂ :=
    cfReal_injective
      (fun n => (cantorPQSeq_bounds ha ω₁ n).1)
      (fun n => (cantorPQSeq_bounds ha ω₂ n).1) heq
  funext r
  have hr := congrFun hseq (cantorSepPos a r)
  rw [cantorPQSeq_at_sepPos, cantorPQSeq_at_sepPos] at hr
  cases h1 : ω₁ r <;> cases h2 : ω₂ r
  · rfl
  · rw [h1, h2] at hr; dsimp at hr; omega
  · rw [h1, h2] at hr; dsimp at hr; omega
  · rfl

/-- **Uniform `Bad(ℝ)` Membership of the Cantor Continuum `hardCoreBadCantor a ω`**. -/
theorem isBadlyApproxReal_hardCoreBadCantor {a : ℕ} (ha : 1 ≤ a) (ω : ℕ → Bool) :
    (∀ q : ℕ, 1 ≤ q →
      1 / (((2 * a + 2) * (2 * a + 3) : ℕ) : ℝ) ≤
        (q : ℝ) * nearestIntDist ((q : ℝ) * hardCoreBadCantor a ω)) ∧
    IsBadlyApproxReal (hardCoreBadCantor a ω) := by
  have h := isBadlyApproxReal_cfReal (b := cantorPQSeq a ω) (M := 2 * a + 1)
    (fun n => (cantorPQSeq_bounds ha ω n).1)
    (fun n => (cantorPQSeq_bounds ha ω n).2)
  have hm : (2 * a + 1 + 1) * (2 * a + 1 + 2) = (2 * a + 2) * (2 * a + 3) := by ring
  rw [hm] at h
  exact h

private lemma two_mul_add_two_le_four_pow (a : ℕ) : 2 * a + 2 ≤ 4 ^ (a + 1) := by
  induction a with
  | zero => norm_num
  | succ m ih =>
    have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

private lemma two_pow_le_cfDen_const {a : ℕ} (ha : 1 ≤ a) :
    ∀ m : ℕ, 2 ^ m ≤ cfDen (fun _ => 2 * a) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | k
    · simp [cfDen]
    · dsimp [cfDen]; omega
    · have h1 := ih (k + 1) (by omega)
      dsimp [cfDen]
      have hmul : 2 * 2 ^ (k + 1) ≤ (2 * a) * cfDen (fun _ => 2 * a) (k + 1) :=
        Nat.mul_le_mul (by omega) h1
      rw [pow_succ, mul_comm (2 ^ (k + 1)) 2]
      omega

/-- Core stage-`r` rationalized-Möbius dual approximation witness for `(√(a² + 1), hardCoreBadCantor a ω)`. -/
private lemma exists_cantor_stage_witness {a : ℕ} (ha : 1 ≤ a) (ω : ℕ → Bool) (r : ℕ) :
    ∃ u v m : ℤ,
      |u| = 1 ∧
      (r + 1 : ℤ) ≤ |v| ∧
      |(v : ℝ)| * |(u : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
          (v : ℝ) * hardCoreBadCantor a ω - (m : ℝ)| ≤
        1 / (4 : ℝ) ^ (r + 2) := by
  let b : ℕ → ℕ := cantorPQSeq a ω
  have hb1 : ∀ n, 1 ≤ b n := fun n => (cantorPQSeq_bounds ha ω n).1
  have hbM : ∀ n, b n ≤ 2 * a + 1 := fun n => (cantorPQSeq_bounds ha ω n).2
  let k : ℕ := cantorSepPos a r
  have hk_ge1 : 1 ≤ k := (cantorSepPos_ge a r).1
  have hk_ge_r : r + 1 ≤ k := (cantorSepPos_ge a r).2
  let L : ℕ := (a + 1) * (4 * k + 4) + r + 3
  let d : ℕ := a ^ 2 + 1
  let p₁ : ℤ := (cfNum b (k + 1) : ℤ)
  let p₀ : ℤ := (cfNum b k : ℤ)
  let q₁ : ℤ := (cfDen b (k + 1) : ℤ)
  let q₀ : ℤ := (cfDen b k : ℤ)
  let u : ℤ := p₁ * q₀ - p₀ * q₁
  let v : ℤ := (q₁ - (a : ℤ) * q₀) ^ 2 - (d : ℤ) * q₀ ^ 2
  let m : ℤ := (p₁ - (a : ℤ) * p₀) * (q₁ - (a : ℤ) * q₀) - (d : ℤ) * p₀ * q₀
  have hu_abs : |u| = 1 := by
    have hdet : u = (-1 : ℤ) ^ k := cf_det_alternating b k
    rw [hdet, abs_pow, abs_neg, abs_one, one_pow]
  have hv_id : v = q₁ * (q₁ - 2 * (a : ℤ) * q₀) - q₀ ^ 2 := by
    dsimp [v, d]; ring
  have hk_pred : (k - 1) + 1 = k := by omega
  let q_prev : ℤ := (cfDen b (k - 1) : ℤ)
  have hq_prev_pos : 1 ≤ q_prev := by
    dsimp [q_prev]; exact_mod_cast (cfDen_pos hb1 (k - 1)).1
  have hq₀_gt_prev : q_prev < q₀ := by
    dsimp [q_prev, q₀]
    by_cases hk1 : k = 1
    · rw [hk1]
      dsimp [cfDen, b]
      rw [cantorPQSeq_zero]
      omega
    · obtain ⟨t, hkt⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
      rw [hkt, show t + 2 - 1 = t + 1 by omega]
      dsimp [cfDen]
      have hbt : 1 ≤ b (t + 1) := hb1 (t + 1)
      have hqt_pos : 1 ≤ cfDen b t := (cfDen_pos hb1 t).1
      have hmul : cfDen b (t + 1) ≤ b (t + 1) * cfDen b (t + 1) :=
        Nat.le_mul_of_pos_left _ hbt
      exact_mod_cast (show cfDen b (t + 1) < b (t + 1) * cfDen b (t + 1) + cfDen b t by omega)
  have hq₁_rec : q₁ = (b k : ℤ) * q₀ + q_prev := by
    have hk2 : k + 1 = (k - 1) + 2 := by omega
    dsimp [q₁, q₀, q_prev]
    rw [hk2]
    dsimp [cfDen]
    rw [hk_pred]
  have hq₀_ge_k : (k : ℤ) ≤ q₀ := by
    dsimp [q₀]; exact_mod_cast (cfDen_pos hb1 k).2
  have hq₀_ge1 : (1 : ℤ) ≤ q₀ := le_trans (by omega) hq₀_ge_k
  have hq₁_ge_q₀ : q₀ ≤ q₁ := by
    dsimp [q₀, q₁]; exact_mod_cast cfDen_mono_succ hb1 k
  have hv_lo : q₀ ^ 2 ≤ |v| := by
    have hbk : b k = if ω r then 2 * a + 1 else 2 * a - 1 := by
      dsimp [b, k]; exact cantorPQSeq_at_sepPos a ω r
    rw [hv_id]
    cases hω : ω r
    · rw [hω] at hbk
      have hbk_int : (b k : ℤ) = 2 * (a : ℤ) - 1 := by
        simp at hbk; rw [hbk]; omega
      have hsub_neg : q₁ - 2 * (a : ℤ) * q₀ ≤ -1 := by
        rw [hq₁_rec, hbk_int]; linarith
      have hv_neg : q₁ * (q₁ - 2 * (a : ℤ) * q₀) - q₀ ^ 2 ≤ -(q₀ ^ 2) := by
        have hq₁_nn : 0 ≤ q₁ := le_trans (by omega) hq₁_ge_q₀
        nlinarith
      rw [abs_of_neg (by nlinarith)]
      linarith
    · rw [hω] at hbk
      have hbk_int : (b k : ℤ) = 2 * (a : ℤ) + 1 := by
        simp at hbk; rw [hbk]; push_cast; ring
      have hsub_pos : q₀ + q_prev = q₁ - 2 * (a : ℤ) * q₀ := by
        rw [hq₁_rec, hbk_int]; ring
      have hv_pos : q₀ ^ 2 ≤ q₁ * (q₁ - 2 * (a : ℤ) * q₀) - q₀ ^ 2 := by
        rw [← hsub_pos]
        have ha_int : (1 : ℤ) ≤ (a : ℤ) := by omega
        have hq₁_ge2 : 2 * q₀ ≤ q₁ := by rw [hq₁_rec, hbk_int]; nlinarith
        nlinarith
      exact le_trans hv_pos (le_abs_self _)
  have hv_ge_r1 : (r + 1 : ℤ) ≤ |v| := by
    have hk_le_sq : (k : ℤ) ≤ q₀ ^ 2 := by nlinarith
    exact le_trans (by omega) (le_trans hk_le_sq hv_lo)
  have hv_hi : |v| ≤ (2 * (a : ℤ) + 1) * q₁ ^ 2 := by
    rw [hv_id, abs_le]
    have ha_int : (1 : ℤ) ≤ (a : ℤ) := by omega
    have hq₀_nn : (0 : ℤ) ≤ q₀ := by omega
    have hq₁_nn : (0 : ℤ) ≤ q₁ := le_trans hq₀_nn hq₁_ge_q₀
    have hmul_le : 2 * (a : ℤ) * q₁ * q₀ ≤ 2 * (a : ℤ) * q₁ ^ 2 := by
      have h1 : 2 * (a : ℤ) * q₁ * q₀ ≤ 2 * (a : ℤ) * q₁ * q₁ :=
        mul_le_mul_of_nonneg_left hq₁_ge_q₀ (by positivity)
      linarith [show 2 * (a : ℤ) * q₁ * q₁ = 2 * (a : ℤ) * q₁ ^ 2 by ring]
    have hsq_le : q₀ ^ 2 ≤ q₁ ^ 2 := pow_le_pow_left₀ hq₀_nn hq₁_ge_q₀ 2
    have hmul_nn : (0 : ℤ) ≤ 2 * (a : ℤ) * q₁ * q₀ := by positivity
    have hsq_nn : (0 : ℤ) ≤ q₀ ^ 2 := sq_nonneg q₀
    have hq₁_le_big : q₁ ^ 2 ≤ (2 * (a : ℤ) + 1) * q₁ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg q₁) (by omega)
    constructor <;> linarith
  let θ_r : ℝ := cfReal (cfShift b (k + 1))
  let θ_star : ℝ := Real.sqrt (d : ℝ) - (a : ℝ)
  have hθ_star_eq : cfReal (fun _ => 2 * a) = θ_star := cfReal_const_two_mul ha
  have hθ_close : |θ_r - θ_star| ≤ 1 / (4 : ℝ) ^ (L - 1) := by
    have hpre : ∀ j < (L - 1) + 1, (fun _ => 2 * a) j = cfShift b (k + 1) j := by
      intro j hj
      have hjL : j < L := by dsimp [L] at hj ⊢; omega
      dsimp [cfShift, b, k]
      exact (cantorPQSeq_between a ω r hjL).symm
    have hclose := cfReal_prefix_close
      (hb₁ := fun _ => (by omega : 1 ≤ 2 * a))
      (hb₂ := fun n => hb1 (k + 1 + n)) hpre
    rw [hθ_star_eq, abs_sub_comm] at hclose
    have hden_ge1 : (2 : ℝ) ^ (L - 1) ≤ (cfDen (fun _ => 2 * a) (L - 1) : ℝ) := by
      exact_mod_cast two_pow_le_cfDen_const ha (L - 1)
    have hden_ge2 : (2 : ℝ) ^ (L - 1) ≤ (cfDen (fun _ => 2 * a) L : ℝ) := by
      have hL_ge : L - 1 ≤ L := Nat.sub_le L 1
      have hpow_le : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL_ge
      exact_mod_cast le_trans hpow_le (two_pow_le_cfDen_const ha L)
    have h4_eq : (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (L - 1) = (4 : ℝ) ^ (L - 1) := by
      rw [← mul_pow]; norm_num
    have hprod_ge : (4 : ℝ) ^ (L - 1) ≤
        (cfDen (fun _ => 2 * a) (L - 1) : ℝ) * (cfDen (fun _ => 2 * a) L : ℝ) := by
      rw [← h4_eq]
      exact mul_le_mul hden_ge1 hden_ge2 (by positivity) (by positivity)
    exact le_trans hclose (one_div_le_one_div_of_le (by positivity) hprod_ge)
  let β : ℝ := hardCoreBadCantor a ω
  let β_star : ℝ := ((p₁ : ℝ) + θ_star * (p₀ : ℝ)) / ((q₁ : ℝ) + θ_star * (q₀ : ℝ))
  have hθ_r_pos : 0 < θ_r := (cfReal_pos_and_lt_one (fun n => hb1 (k + 1 + n))).1
  have hθ_star_pos : 0 < θ_star := by
    rw [← hθ_star_eq]
    exact (cfReal_pos_and_lt_one (fun _ => (by omega : 1 ≤ 2 * a))).1
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (le_trans hq₀_ge1 hq₁_ge_q₀)
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_ge1
  have hd_r_pos : 0 < (q₁ : ℝ) + θ_r * (q₀ : ℝ) := add_pos hq₁_pos (mul_pos hθ_r_pos hq₀_pos)
  have hd_s_pos : 0 < (q₁ : ℝ) + θ_star * (q₀ : ℝ) := add_pos hq₁_pos (mul_pos hθ_star_pos hq₀_pos)
  have hβ_eq : β = ((p₁ : ℝ) + θ_r * (p₀ : ℝ)) / ((q₁ : ℝ) + θ_r * (q₀ : ℝ)) := by
    simpa [β, hardCoreBadCantor, b, p₁, p₀, q₁, q₀, θ_r] using cfReal_mobius hb1 k
  have hβ_diff : |β - β_star| ≤ 1 / ((q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1)) := by
    have hid : β - β_star = (-((u : ℝ) * (θ_r - θ_star))) /
        (((q₁ : ℝ) + θ_r * (q₀ : ℝ)) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ))) := by
      rw [hβ_eq]; dsimp [β_star, u]; push_cast
      rw [div_sub_div _ _ (ne_of_gt hd_r_pos) (ne_of_gt hd_s_pos)]
      congr 1; ring
    have hu_real_abs : |(u : ℝ)| = 1 := by exact_mod_cast hu_abs
    have hden_ge_sq : (q₁ : ℝ) ^ 2 ≤
        ((q₁ : ℝ) + θ_r * (q₀ : ℝ)) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) := by
      rw [sq]
      exact mul_le_mul (by linarith [mul_pos hθ_r_pos hq₀_pos])
        (by linarith [mul_pos hθ_star_pos hq₀_pos]) (le_of_lt hq₁_pos) (le_of_lt hd_r_pos)
    rw [hid, abs_div, abs_neg, abs_mul, hu_real_abs, one_mul,
      abs_of_pos (mul_pos hd_r_pos hd_s_pos)]
    calc |θ_r - θ_star| / (((q₁ : ℝ) + θ_r * (q₀ : ℝ)) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)))
        ≤ |θ_r - θ_star| / (q₁ : ℝ) ^ 2 := by
          by_cases h0 : |θ_r - θ_star| = 0
          · rw [h0, zero_div, zero_div]
          · have hpos : 0 < |θ_r - θ_star| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
            exact (div_le_div_iff_of_pos_left hpos
              (mul_pos hd_r_pos hd_s_pos) (sq_pos_of_pos hq₁_pos)).mpr hden_ge_sq
      _ ≤ (1 / (4 : ℝ) ^ (L - 1)) / (q₁ : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hθ_close (sq_nonneg _)
      _ = 1 / ((q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1)) := by
          rw [div_div, mul_comm ((4 : ℝ) ^ (L - 1))]
  have hrat_exact :
      (u : ℝ) * Real.sqrt (d : ℝ) + (v : ℝ) * β_star - (m : ℝ) = 0 := by
    have hd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hd_s_ne : (q₁ : ℝ) + θ_star * (q₀ : ℝ) ≠ 0 := ne_of_gt hd_s_pos
    apply mul_right_cancel₀ hd_s_ne
    rw [zero_mul]
    have hmul_β : (v : ℝ) * β_star * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) =
        (v : ℝ) * ((p₁ : ℝ) + θ_star * (p₀ : ℝ)) := by
      dsimp [β_star]
      rw [mul_div_assoc', div_mul_cancel₀ _ hd_s_ne]
    calc ((u : ℝ) * Real.sqrt (d : ℝ) + (v : ℝ) * β_star - (m : ℝ)) *
            ((q₁ : ℝ) + θ_star * (q₀ : ℝ))
        = (u : ℝ) * Real.sqrt (d : ℝ) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) +
            (v : ℝ) * β_star * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) -
            (m : ℝ) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) := by ring
      _ = (u : ℝ) * Real.sqrt (d : ℝ) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) +
            (v : ℝ) * ((p₁ : ℝ) + θ_star * (p₀ : ℝ)) -
            (m : ℝ) * ((q₁ : ℝ) + θ_star * (q₀ : ℝ)) := by rw [hmul_β]
      _ = ((Real.sqrt (d : ℝ)) ^ 2 - (d : ℝ)) * (q₀ : ℝ) *
            ((p₁ : ℝ) * (q₀ : ℝ) - (p₀ : ℝ) * (q₁ : ℝ)) := by
          dsimp [θ_star, u, v, m]; push_cast; ring
      _ = 0 := by rw [hd_sq, sub_self, zero_mul, zero_mul]
  have hlin_eq :
      (u : ℝ) * Real.sqrt (d : ℝ) + (v : ℝ) * β - (m : ℝ) = (v : ℝ) * (β - β_star) := by
    linarith
  have hv_hi_real : |(v : ℝ)| ≤ (2 * (a : ℝ) + 1) * (q₁ : ℝ) ^ 2 := by
    have : |(v : ℝ)| ≤ (((2 * (a : ℤ) + 1) * q₁ ^ 2 : ℤ) : ℝ) := by exact_mod_cast hv_hi
    push_cast at this; exact this
  have hq₁_pow : cfDen b (k + 1) ≤ 4 ^ ((a + 1) * (k + 1)) := by
    calc cfDen b (k + 1)
        ≤ (2 * a + 2) ^ (k + 1) := cfDen_le_pow hbM (k + 1)
      _ ≤ (4 ^ (a + 1)) ^ (k + 1) :=
          Nat.pow_le_pow_left (two_mul_add_two_le_four_pow a) (k + 1)
      _ = 4 ^ ((a + 1) * (k + 1)) := (Nat.pow_mul 4 (a + 1) (k + 1)).symm
  have hq₁_real_le : (q₁ : ℝ) ≤ (4 : ℝ) ^ ((a + 1) * (k + 1)) := by
    dsimp [q₁]; exact_mod_cast hq₁_pow
  have h2a1_le : (2 * (a : ℝ) + 1) ≤ (4 : ℝ) ^ (a + 1) := by
    have : 2 * a + 1 ≤ 4 ^ (a + 1) := le_trans (by omega) (two_mul_add_two_le_four_pow a)
    exact_mod_cast this
  have hnum_pow :
      (2 * (a : ℝ) + 1) ^ 2 * (q₁ : ℝ) ^ 2 ≤ (4 : ℝ) ^ ((a + 1) * (4 * k + 4)) := by
    have h1 : (2 * (a : ℝ) + 1) ^ 2 ≤ ((4 : ℝ) ^ (a + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2a1_le 2
    have h2 : (q₁ : ℝ) ^ 2 ≤ ((4 : ℝ) ^ ((a + 1) * (k + 1))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hq₁_pos) hq₁_real_le 2
    have hexp_le : 2 * (a + 1) + 2 * ((a + 1) * (k + 1)) ≤ (a + 1) * (4 * k + 4) := by
      nlinarith
    calc (2 * (a : ℝ) + 1) ^ 2 * (q₁ : ℝ) ^ 2
        ≤ ((4 : ℝ) ^ (a + 1)) ^ 2 * ((4 : ℝ) ^ ((a + 1) * (k + 1))) ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ (2 * (a + 1) + 2 * ((a + 1) * (k + 1))) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ (4 : ℝ) ^ ((a + 1) * (4 * k + 4)) :=
          pow_le_pow_right₀ (by norm_num) hexp_le
  refine ⟨u, v, m, hu_abs, hv_ge_r1, ?_⟩
  rw [hlin_eq, abs_mul]
  calc |(v : ℝ)| * (|(v : ℝ)| * |β - β_star|)
      = |(v : ℝ)| ^ 2 * |β - β_star| := by ring
    _ ≤ ((2 * (a : ℝ) + 1) * (q₁ : ℝ) ^ 2) ^ 2 *
          (1 / ((q₁ : ℝ) ^ 2 * (4 : ℝ) ^ (L - 1))) := by
        have hv_sq : |(v : ℝ)| ^ 2 ≤ ((2 * (a : ℝ) + 1) * (q₁ : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hv_hi_real 2
        exact mul_le_mul hv_sq hβ_diff (abs_nonneg _) (sq_nonneg _)
    _ = ((2 * (a : ℝ) + 1) ^ 2 * (q₁ : ℝ) ^ 2) / (4 : ℝ) ^ (L - 1) := by
        have hq₁_sq_ne : (q₁ : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hq₁_pos)
        field_simp [hq₁_sq_ne]
    _ ≤ (4 : ℝ) ^ ((a + 1) * (4 * k + 4)) / (4 : ℝ) ^ (L - 1) :=
        div_le_div_of_nonneg_right hnum_pow (by positivity)
    _ = 1 / (4 : ℝ) ^ (r + 2) := by
        have hL_split : L - 1 = (a + 1) * (4 * k + 4) + (r + 2) := by dsimp [L]; omega
        rw [hL_split, pow_add]
        have hpow_ne : (4 : ℝ) ^ ((a + 1) * (4 * k + 4)) ≠ 0 := by positivity
        field_simp [hpow_ne]

/-- **`ℚ`-Linear Independence of `{1, √(a² + 1), hardCoreBadCantor a ω}`**:
every Cantor point `hardCoreBadCantor a ω` lies strictly outside `ℚ(√(a² + 1))`. -/
theorem hardCoreBadCantor_rat_linear_independent {a : ℕ} (ha : 1 ≤ a) (ω : ℕ → Bool)
    (c₁ c₂ c₃ : ℚ)
    (hrel : (c₁ : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
      (c₂ : ℝ) * hardCoreBadCantor a ω + (c₃ : ℝ) = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let d : ℕ := a ^ 2 + 1
  change (c₁ : ℝ) * Real.sqrt (d : ℝ) + (c₂ : ℝ) * hardCoreBadCantor a ω + (c₃ : ℝ) = 0 at hrel
  have hd_nsq : ¬ IsSquare d := not_isSquare_sq_add_one ha
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    by_cases hc₁ : c₁ = 0
    · subst hc₁
      have hc₃0 : (c₃ : ℝ) = 0 := by simpa using hrel
      exact ⟨rfl, rfl, by exact_mod_cast hc₃0⟩
    · exfalso
      have hc₁_ne : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁
      have hrat : ((-c₃ / c₁ : ℚ) : ℝ) = Real.sqrt (d : ℝ) := by
        rw [Rat.cast_zero, zero_mul, add_zero] at hrel
        push_cast
        rw [div_eq_iff hc₁_ne]
        linarith
      exact irrational_of_isBadlyApproxReal (isBadlyApproxReal_sqrt hd_nsq).2 (-c₃ / c₁) hrat
  · exfalso
    let D : ℕ := c₁.den * c₂.den * c₃.den
    have hD_ne_rat : (D : ℚ) ≠ 0 := by
      dsimp [D]; push_cast
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast c₁.den_nz) (by exact_mod_cast c₂.den_nz))
        (by exact_mod_cast c₃.den_nz)
    let A₀ : ℤ := c₁.num * (c₂.den : ℤ) * (c₃.den : ℤ)
    let B₀ : ℤ := c₂.num * (c₁.den : ℤ) * (c₃.den : ℤ)
    let C₀ : ℤ := c₃.num * (c₁.den : ℤ) * (c₂.den : ℤ)
    have hA₀_rat : (A₀ : ℚ) = c₁ * (D : ℚ) := by
      rw [← Rat.num_div_den c₁]; dsimp [A₀, D]; push_cast
      field_simp [show (c₁.den : ℚ) ≠ 0 by exact_mod_cast c₁.den_nz]
    have hB₀_rat : (B₀ : ℚ) = c₂ * (D : ℚ) := by
      rw [← Rat.num_div_den c₂]; dsimp [B₀, D]; push_cast
      field_simp [show (c₂.den : ℚ) ≠ 0 by exact_mod_cast c₂.den_nz]
    have hC₀_rat : (C₀ : ℚ) = c₃ * (D : ℚ) := by
      rw [← Rat.num_div_den c₃]; dsimp [C₀, D]; push_cast
      field_simp [show (c₃.den : ℚ) ≠ 0 by exact_mod_cast c₃.den_nz]
    have hB₀_ne : B₀ ≠ 0 := by
      intro h0
      have : c₂ * (D : ℚ) = 0 := by rw [← hB₀_rat]; exact_mod_cast h0
      exact hc₂ ((mul_eq_zero.mp this).resolve_right hD_ne_rat)
    have hrel_int : (A₀ : ℝ) * Real.sqrt (d : ℝ) +
        (B₀ : ℝ) * hardCoreBadCantor a ω + (C₀ : ℝ) = 0 := by
      have hA_real : (A₀ : ℝ) = (c₁ : ℝ) * (D : ℝ) := by exact_mod_cast hA₀_rat
      have hB_real : (B₀ : ℝ) = (c₂ : ℝ) * (D : ℝ) := by exact_mod_cast hB₀_rat
      have hC_real : (C₀ : ℝ) = (c₃ : ℝ) * (D : ℝ) := by exact_mod_cast hC₀_rat
      rw [hA_real, hB_real, hC_real]
      calc (c₁ : ℝ) * (D : ℝ) * Real.sqrt (d : ℝ) +
            (c₂ : ℝ) * (D : ℝ) * hardCoreBadCantor a ω + (c₃ : ℝ) * (D : ℝ)
          = (D : ℝ) * ((c₁ : ℝ) * Real.sqrt (d : ℝ) +
              (c₂ : ℝ) * hardCoreBadCantor a ω + (c₃ : ℝ)) := by ring
        _ = 0 := by rw [hrel, mul_zero]
    let C_bound : ℝ := ((|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(B₀ : ℝ)|) * (2 * Real.sqrt (d : ℝ) + 1)
    obtain ⟨R, hR_gt⟩ := exists_nat_gt C_bound
    let r : ℕ := max R B₀.natAbs
    rcases exists_cantor_stage_witness ha ω r with ⟨u, v, m, hu_abs, hv_ge, hstage⟩
    let Q : ℤ := B₀ * u - A₀ * v
    let P : ℤ := B₀ * m + C₀ * v
    have hBu_abs : |B₀ * u| = (B₀.natAbs : ℤ) := by
      rw [abs_mul, hu_abs, mul_one, Int.abs_eq_natAbs]
    have hv_gt_B₀ : (B₀.natAbs : ℤ) < |v| := by
      have hr_ge : B₀.natAbs ≤ r := le_max_right R B₀.natAbs
      omega
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hBu_eq : B₀ * u = A₀ * v := sub_eq_zero.mp hQ0
      by_cases hA0 : A₀ = 0
      · rw [hA0, zero_mul] at hBu_eq
        have : |B₀ * u| = 0 := by rw [hBu_eq, abs_zero]
        rw [hBu_abs] at this
        exact hB₀_ne (Int.natAbs_eq_zero.mp (by omega))
      · have hA1 : 1 ≤ |A₀| := Int.one_le_abs hA0
        have hAv_ge : |v| ≤ |A₀ * v| := by
          rw [abs_mul]
          exact le_mul_of_one_le_left (abs_nonneg v) hA1
        have heq_abs : |B₀ * u| = |A₀ * v| := congrArg abs hBu_eq
        rw [hBu_abs] at heq_abs
        omega
    have hQ_nat1 : 1 ≤ Q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hQ_ne)
    have hQ_le : |(Q : ℝ)| ≤ (|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(v : ℝ)| := by
      have hv_ge1 : (1 : ℝ) ≤ |(v : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |v| by omega)
      have hu_real : |(u : ℝ)| = 1 := by exact_mod_cast hu_abs
      dsimp [Q]
      push_cast
      calc |(B₀ : ℝ) * (u : ℝ) - (A₀ : ℝ) * (v : ℝ)|
          ≤ |(B₀ : ℝ) * (u : ℝ)| + |(A₀ : ℝ) * (v : ℝ)| := abs_sub _ _
        _ = |(B₀ : ℝ)| + |(A₀ : ℝ)| * |(v : ℝ)| := by
            rw [abs_mul, hu_real, mul_one, abs_mul]
        _ ≤ |(B₀ : ℝ)| * |(v : ℝ)| + |(A₀ : ℝ)| * |(v : ℝ)| := by
            nlinarith [abs_nonneg (B₀ : ℝ)]
        _ = (|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(v : ℝ)| := by ring
    let δ : ℝ := (u : ℝ) * Real.sqrt (d : ℝ) + (v : ℝ) * hardCoreBadCantor a ω - (m : ℝ)
    have hQ_err_eq : (Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ) = (B₀ : ℝ) * δ := by
      have hv_rel : (v : ℝ) * ((A₀ : ℝ) * Real.sqrt (d : ℝ) +
          (B₀ : ℝ) * hardCoreBadCantor a ω + (C₀ : ℝ)) = 0 := by
        rw [hrel_int, mul_zero]
      dsimp [Q, P, δ]
      push_cast
      linarith
    have hbad_d := (isBadlyApproxReal_sqrt hd_nsq).1 Q.natAbs hQ_nat1
    have hQ_dist_le :
        (Q.natAbs : ℝ) * nearestIntDist ((Q.natAbs : ℝ) * Real.sqrt (d : ℝ)) ≤
          (|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(B₀ : ℝ)| * (|(v : ℝ)| * |δ|) := by
      have hQ_abs_eq : (Q.natAbs : ℝ) = |(Q : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [nearestIntDist_natAbs_mul, hQ_abs_eq]
      have hle_P : nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ)) ≤
          |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| :=
        nearestIntDist_le_abs_sub_int _ P
      calc |(Q : ℝ)| * nearestIntDist ((Q : ℝ) * Real.sqrt (d : ℝ))
          ≤ |(Q : ℝ)| * |(Q : ℝ) * Real.sqrt (d : ℝ) - (P : ℝ)| :=
            mul_le_mul_of_nonneg_left hle_P (abs_nonneg _)
        _ = |(Q : ℝ)| * (|(B₀ : ℝ)| * |δ|) := by rw [hQ_err_eq, abs_mul]
        _ ≤ ((|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(v : ℝ)|) * (|(B₀ : ℝ)| * |δ|) :=
            mul_le_mul_of_nonneg_right hQ_le (by positivity)
        _ = (|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(B₀ : ℝ)| * (|(v : ℝ)| * |δ|) := by ring
    have hdenom_pos : 0 < 2 * Real.sqrt (d : ℝ) + 1 := by positivity
    have h1_le : (1 : ℝ) ≤ C_bound / (4 : ℝ) ^ (r + 2) := by
      have hmul_d :
          (1 : ℝ) ≤ (2 * Real.sqrt (d : ℝ) + 1) *
            ((|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(B₀ : ℝ)| * (|(v : ℝ)| * |δ|)) := by
        have hle := le_trans hbad_d hQ_dist_le
        rwa [div_le_iff₀ hdenom_pos, mul_comm] at hle
      calc (1 : ℝ)
          ≤ (2 * Real.sqrt (d : ℝ) + 1) *
              ((|(A₀ : ℝ)| + |(B₀ : ℝ)|) * |(B₀ : ℝ)| * (1 / (4 : ℝ) ^ (r + 2))) :=
            le_trans hmul_d (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstage (by positivity)) (le_of_lt hdenom_pos))
        _ = C_bound / (4 : ℝ) ^ (r + 2) := by dsimp [C_bound]; ring
    have hpow_gt_r : (R : ℝ) < (4 : ℝ) ^ (r + 2) := by
      have hrR : R ≤ r := le_max_left R B₀.natAbs
      have hnat_lt : R < 4 ^ (r + 2) := by
        have hstep : ∀ t : ℕ, t < 4 ^ (t + 2) := by
          intro t; induction t with
          | zero => norm_num
          | succ s ih => rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]; omega
        exact lt_of_le_of_lt hrR (hstep r)
      exact_mod_cast hnat_lt
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (r + 2) := by positivity
    have hpow_le_C : (4 : ℝ) ^ (r + 2) ≤ C_bound := (one_le_div hpow_pos).mp h1_le
    linarith

/-- **Unconditional Resolution of `LittlewoodPair √(a² + 1) (hardCoreBadCantor a ω)`**:
for every `a ≥ 1` and every `ω : ℕ → Bool`, `(√(a² + 1), hardCoreBadCantor a ω)` lies strictly
inside the `ℚ`-independent `Bad(ℝ)²` hard core and satisfies `LittlewoodPair`. -/
theorem hardCoreBadCantor_in_hard_core {a : ℕ} (ha : 1 ≤ a) :
    Function.Injective (hardCoreBadCantor a) ∧
    (∀ ω : ℕ → Bool,
      IsBadlyApproxReal (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) ∧
      IsBadlyApproxReal (hardCoreBadCantor a ω) ∧
      (∀ c₁ c₂ c₃ : ℚ,
        (c₁ : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
          (c₂ : ℝ) * hardCoreBadCantor a ω + (c₃ : ℝ) = 0 →
          c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∧
      LittlewoodPair (Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ)) (hardCoreBadCantor a ω)) := by
  refine ⟨hardCoreBadCantor_injective ha, fun ω => ?_⟩
  refine ⟨(isBadlyApproxReal_sqrt (not_isSquare_sq_add_one ha)).2,
    (isBadlyApproxReal_hardCoreBadCantor ha ω).2,
    hardCoreBadCantor_rat_linear_independent ha ω, ?_⟩
  rw [littlewoodPair_iff_dualLittlewoodPair]
  intro ε hε N
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / ε)
  let r : ℕ := max N R
  rcases exists_cantor_stage_witness ha ω r with ⟨u, v, m, hu_abs, hv_ge, hstage⟩
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, abs_zero] at hu_abs; omega
  have hv_abs_ge_N : N ≤ max u.natAbs v.natAbs := by
    have hNr : N ≤ r := le_max_left N R
    have hv_nat : r + 1 ≤ v.natAbs := by
      have : (r + 1 : ℤ) ≤ (v.natAbs : ℤ) := by rwa [← Int.abs_eq_natAbs]
      exact_mod_cast this
    exact le_trans (by omega) (le_max_right u.natAbs v.natAbs)
  have hu_real : |(u : ℝ)| = 1 := by exact_mod_cast hu_abs
  have hv_ge1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |v| by omega)
  refine ⟨u, v, hv_abs_ge_N, Or.inl hu_ne, ?_⟩
  rw [hu_real, max_self, one_mul, max_eq_left hv_ge1]
  have hdist :
      nearestIntDist ((u : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
        (v : ℝ) * hardCoreBadCantor a ω) ≤
        |(u : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
          (v : ℝ) * hardCoreBadCantor a ω - (m : ℝ)| :=
    nearestIntDist_le_abs_sub_int _ m
  have hpow_gt_R : (R : ℝ) < (4 : ℝ) ^ (r + 2) := by
    have hRr : R ≤ r := le_max_right N R
    have hnat_lt : R < 4 ^ (r + 2) := by
      have hstep : ∀ t : ℕ, t < 4 ^ (t + 2) := by
        intro t; induction t with
        | zero => norm_num
        | succ s ih => rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]; omega
      exact lt_of_le_of_lt hRr (hstep r)
    exact_mod_cast hnat_lt
  have h1_div_lt : 1 / (4 : ℝ) ^ (r + 2) < ε := by
    have hR_pos : 0 < (R : ℝ) := lt_trans (div_pos one_pos hε) hR
    calc 1 / (4 : ℝ) ^ (r + 2) < 1 / (R : ℝ) := one_div_lt_one_div_of_lt hR_pos hpow_gt_R
      _ < ε := (one_div_lt hR_pos hε).mpr hR
  calc |(v : ℝ)| * nearestIntDist ((u : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
        (v : ℝ) * hardCoreBadCantor a ω)
      ≤ |(v : ℝ)| * |(u : ℝ) * Real.sqrt ((a ^ 2 + 1 : ℕ) : ℝ) +
          (v : ℝ) * hardCoreBadCantor a ω - (m : ℝ)| :=
        mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    _ ≤ 1 / (4 : ℝ) ^ (r + 2) := hstage
    _ < ε := h1_div_lt

/-- **Specialization to `√2`**: injective Cantor continuum `hardCoreBadCantor 1 : (ℕ → Bool) ↪ ℝ`
of badly approximable numbers (`q ‖q β_ω‖ ≥ 1 / 20`) linearly independent of `{1, √2}` over `ℚ`
such that `LittlewoodPair (Real.sqrt 2) (hardCoreBadCantor 1 ω)` holds unconditionally for all `ω`. -/
theorem littlewoodPair_sqrt2_hardCoreBadCantor :
    Function.Injective (hardCoreBadCantor 1) ∧
    (∀ ω : ℕ → Bool,
      IsBadlyApproxReal (Real.sqrt 2) ∧
      IsBadlyApproxReal (hardCoreBadCantor 1 ω) ∧
      (∀ c₁ c₂ c₃ : ℚ,
        (c₁ : ℝ) * Real.sqrt 2 + (c₂ : ℝ) * hardCoreBadCantor 1 ω + (c₃ : ℝ) = 0 →
          c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∧
      LittlewoodPair (Real.sqrt 2) (hardCoreBadCantor 1 ω)) := by
  simpa using hardCoreBadCantor_in_hard_core (a := 1) le_rfl

/-! ## Section 3: Schmidt Norm-Form Subspace Non-Degeneracy & Coordinate-Plane Dichotomy -/

/-- **Non-Degeneracy of the 3D Littlewood Dual Subspace `W = {x₃ = 0}` in `ℤ[√a, √b, √(a b)]`**:
an element `ε = (A, B, C, D)` maps `W = {(m₀, -u₀, -v₀, 0)}` into `W` if and only if
`B = 0 ∧ C = 0 ∧ D = 0` (`ε ∈ ℤ`). -/
theorem biquadratic_subspace_stabilizer_iff (a b : ℕ) (ε : ℤ × ℤ × ℤ × ℤ) :
    (∀ u₀ v₀ m₀ : ℤ, (biquadraticMul a b ε (m₀, -u₀, -v₀, 0)).2.2.2 = 0) ↔
      ε.2.1 = 0 ∧ ε.2.2.1 = 0 ∧ ε.2.2.2 = 0 := by
  constructor
  · intro hall
    have hm : ε.2.2.2 = 0 := by
      have h := (biquadraticMul_sqrt_ab_zero_iff a b ε 0 0 1).mp (hall 0 0 1)
      linarith
    have hu : ε.2.2.1 = 0 := by
      have h := (biquadraticMul_sqrt_ab_zero_iff a b ε 1 0 0).mp (hall 1 0 0)
      linarith
    have hv : ε.2.1 = 0 := by
      have h := (biquadraticMul_sqrt_ab_zero_iff a b ε 0 1 0).mp (hall 0 1 0)
      linarith
    exact ⟨hv, hu, hm⟩
  · rintro ⟨hB, hC, hD⟩ u₀ v₀ m₀
    rw [biquadraticMul_sqrt_ab_zero_iff, hB, hC, hD]
    ring

/-- **Triviality of the Unit Stabilizer of `W = {x₃ = 0}` in `ℤ[√a, √b, √(a b)]×`**:
every unit `ε` (`(biquadraticNormFull a b ε)² = 1`) stabilizing `W` is `(±1, 0, 0, 0)`. -/
theorem biquadratic_unit_stabilizer_eq_pm_one (a b : ℕ) {ε : ℤ × ℤ × ℤ × ℤ}
    (hunit : (biquadraticNormFull a b ε) ^ 2 = 1)
    (hstab : ∀ u₀ v₀ m₀ : ℤ, (biquadraticMul a b ε (m₀, -u₀, -v₀, 0)).2.2.2 = 0) :
    ε = (1, 0, 0, 0) ∨ ε = (-1, 0, 0, 0) := by
  rcases ε with ⟨A, B, C, D⟩
  rcases (biquadratic_subspace_stabilizer_iff a b (A, B, C, D)).mp hstab with ⟨rfl, rfl, rfl⟩
  have hA8 : (A ^ 4) ^ 2 = 1 := by
    dsimp [biquadraticNormFull] at hunit
    convert hunit using 2
    ring
  have hA2 : A ^ 2 = 1 := by
    by_cases h0 : A = 0
    · subst h0; norm_num at hA8
    · have hge1 : 1 ≤ A ^ 2 := by
        have : 1 ≤ |A| := Int.one_le_abs h0
        nlinarith [sq_abs A]
      by_contra hne1
      have hge2 : 2 ≤ A ^ 2 := by omega
      have hA4 : 4 ≤ A ^ 4 := by
        calc (4 : ℤ) = 2 * 2 := by norm_num
          _ ≤ A ^ 2 * A ^ 2 := mul_le_mul hge2 hge2 (by omega) (by omega)
          _ = A ^ 4 := by ring
      have hA8_ge : 16 ≤ (A ^ 4) ^ 2 := by
        calc (16 : ℤ) = 4 * 4 := by norm_num
          _ ≤ A ^ 4 * A ^ 4 := mul_le_mul hA4 hA4 (by omega) (by omega)
          _ = (A ^ 4) ^ 2 := by ring
      omega
  rcases sq_eq_one_iff.mp hA2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **2D Coordinate-Plane Pell Stabilizer Dichotomy Inside `W = {x₃ = 0}`**:
while no irrational unit stabilizes `W`, each of the three 2D coordinate planes `{v₀ = 0}`,
`{u₀ = 0}`, and `{m₀ = 0}` inside `W` is stabilized by `ℤ[√a]`, `ℤ[√b]`, and `ℤ[√(a b)]`
respectively. -/
theorem biquadratic_coord_planes_stabilized (a b : ℕ) (r s u₀ v₀ m₀ : ℤ) :
    (biquadraticMul a b (r, s, 0, 0) (m₀, -u₀, 0, 0)).2.2.1 = 0 ∧
    (biquadraticMul a b (r, s, 0, 0) (m₀, -u₀, 0, 0)).2.2.2 = 0 ∧
    (biquadraticMul a b (r, 0, s, 0) (m₀, 0, -v₀, 0)).2.1 = 0 ∧
    (biquadraticMul a b (r, 0, s, 0) (m₀, 0, -v₀, 0)).2.2.2 = 0 ∧
    (biquadraticMul a b (r, 0, 0, s) (0, -u₀, -v₀, 0)).1 = 0 ∧
    (biquadraticMul a b (r, 0, 0, s) (0, -u₀, -v₀, 0)).2.2.2 = 0 := by
  dsimp [biquadraticMul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end TruthMines.LittlewoodConjecture
