import TruthMines.LonelyRunnerQuasirandomSidon.FourierBias
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option autoImplicit false

/-!
# Paley Quadratic-Residue Speed Sets: Quasirandom Decay vs. Classical Lonely Runner Threshold

In Section 6 (p. 81) of Chung and Graham (`[CG1992]`, *Quasi-random subsets of `ℤ_n`*,
*J. Combin. Theory Ser. A* 61, 1992, 64–86), the primary canonical explicit construction of a
quasirandom family is the set of quadratic residues modulo a prime `p`. Passing to nonzero integer
speeds in `{1, …, p - 1}`, define

  `paleyResidues p = {v ∈ {1, …, p - 1} : IsSquare (v : ZMod p)}`.

For every odd prime `p ≥ 3`, this module proves a sharp two-sided localization
(`paleyResidues_quasirandom_and_lonely_runner`):

1. **Cardinality and Quadratic Gauss-Sum Quasirandomness**:
   `(paleyResidues p).card = (p - 1) / 2` and
   `fourierBiasMod (paleyResidues p) p ≤ (√p + 1) / 2`, confirming Chung–Graham `(EXP)`
   quasirandomness at asymptotic density `1 / 2`.
2. **Quasirandom Maximum-Loneliness Collapse (`O(p^{-1/4}) → 0`)**:
   By `maxLoneliness_le_six_sqrt_fourierBiasMod`, for every real time `t : ℝ`,
   `∃ v ∈ paleyResidues p, distInt (t * v) ≤ 6 * √((√p + 1) / (p - 1))`, providing an explicit
   density-`1/2` Chung–Graham witness whose maximum loneliness tends to `0` as `p → ∞` (refuting
   Czerwiński's `1/2 - ε` bound in Perarnau–Serra Open Problem 10).
3. **Unconditional Classical Lonely Runner Lower Bound for All Odd Primes `p ≥ 3`**:
   Conversely, for every odd prime `p ≥ 3`, there exists an explicit rational time `t ∈ [0, 1)`
   such that every `v ∈ paleyResidues p` satisfies
   `distInt (t * v) ≥ 1 / (|paleyResidues p| + 1) = 2 / (p + 1)` (attained with equality at `p = 3`
   and at Wills's sporadic 5-runner tight set `paleyResidues 11 = {1, 3, 4, 5, 9}`).
-/

namespace TruthMines.LonelyRunnerQuasirandomSidon

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-! ### Definition, cardinality, and quadratic Gauss-sum Fourier bias of `paleyResidues p` -/

/-- Nonzero quadratic residues modulo `p` represented as positive integer speeds in `{1, …, p - 1}`. -/
noncomputable def paleyResidues (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 p).filter (fun v ↦ IsSquare (v : ZMod p))

lemma mem_paleyResidues {p v : ℕ} :
    v ∈ paleyResidues p ↔ v ∈ Finset.Ico 1 p ∧ IsSquare (v : ZMod p) := by
  classical
  unfold paleyResidues
  simp

lemma paleyResidues_subset_Ico (p : ℕ) : paleyResidues p ⊆ Finset.Ico 1 p :=
  fun _ hv ↦ (mem_paleyResidues.mp hv).1

lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n p]
  omega

lemma quadraticChar_eq_one_of_isSquare {p : ℕ} [Fact p.Prime]
    {x : ZMod p} (hx0 : x ≠ 0) (hsq : IsSquare x) :
    quadraticChar (ZMod p) x = 1 := by
  rcases quadraticChar_dichotomy hx0 with h1 | hm1
  · exact h1
  · exfalso
    exact (quadraticChar_neg_one_iff_not_isSquare.mp hm1) hsq

lemma card_paleyResidues {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (paleyResidues p).card = (p - 1) / 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨by omega⟩
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp3
  have hsum0 : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 :=
    quadraticChar_sum_zero hchar
  -- Reindex `∑ a : ZMod p` via `Finset.range p` using `ZMod.val`
  have hbij_all : (∑ a : ZMod p, quadraticChar (ZMod p) a) =
      ∑ v ∈ Finset.range p, quadraticChar (ZMod p) (v : ZMod p) := by
    refine Finset.sum_bij (fun (a : ZMod p) _ ↦ a.val) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a₁ _ a₂ _ h; exact ZMod.val_injective p h
    · intro v hv
      exact ⟨(v : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)⟩
    · intro a _; simp
  rw [hbij_all] at hsum0
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum0
  have hq0 : quadraticChar (ZMod p) (0 : ZMod p) = 0 := by simp
  have hsum_Ico : ∑ v ∈ Finset.Ico 1 p, quadraticChar (ZMod p) (v : ZMod p) = 0 := by
    simpa [hq0] using hsum0
  have hind : ∀ v ∈ Finset.Ico 1 p,
      (1 : ℤ) + quadraticChar (ZMod p) (v : ZMod p) =
        if IsSquare (v : ZMod p) then 2 else 0 := by
    intro v hv
    have hv_Ico := Finset.mem_Ico.mp hv
    have hv_ne0 : (v : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hv_Ico.2, ZMod.val_zero] at hval
      omega
    split_ifs with hsq
    · rw [quadraticChar_eq_one_of_isSquare hv_ne0 hsq]; norm_num
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num
  have htwo_card : (2 : ℤ) * ((paleyResidues p).card : ℤ) = ((p - 1 : ℕ) : ℤ) := by
    calc
      (2 : ℤ) * ((paleyResidues p).card : ℤ)
        = ∑ _v ∈ paleyResidues p, (2 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ v ∈ Finset.Ico 1 p, (if IsSquare (v : ZMod p) then (2 : ℤ) else 0) := by
            have hp_eq : paleyResidues p =
                (Finset.Ico 1 p).filter (fun (v : ℕ) ↦ IsSquare (v : ZMod p)) := by
              ext v; simp [mem_paleyResidues]
            rw [hp_eq, Finset.sum_filter]
      _ = ∑ v ∈ Finset.Ico 1 p, ((1 : ℤ) + quadraticChar (ZMod p) (v : ZMod p)) :=
            Finset.sum_congr rfl fun v hv ↦ (hind v hv).symm
      _ = (∑ _v ∈ Finset.Ico 1 p, (1 : ℤ)) +
            ∑ v ∈ Finset.Ico 1 p, quadraticChar (ZMod p) (v : ZMod p) := Finset.sum_add_distrib
      _ = ((p - 1 : ℕ) : ℤ) := by
            rw [hsum_Ico, add_zero, Finset.sum_const, Nat.card_Ico, nsmul_one]
  omega

lemma expChar_zmod_val_eq {p : ℕ} [NeZero p] (j : ℕ) (x : ZMod p) :
    expChar (((j * x.val : ℕ) : ℝ) / (p : ℝ)) =
      expChar ((j : ℝ) * (x.val : ℝ) / (p : ℝ)) := by
  push_cast; rfl

lemma expChar_zmod_sub_val {p : ℕ} (hp : 1 ≤ p) (j : ℕ) (x y : ZMod p) :
    expChar ((j : ℝ) * (x.val : ℝ) / (p : ℝ)) *
        expChar (-((j : ℝ) * (y.val : ℝ) / (p : ℝ))) =
      expChar ((j : ℝ) * ((x - y).val : ℝ) / (p : ℝ)) := by
  have : NeZero p := ⟨by omega⟩
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← expChar_add]
  -- `(x.val : ℤ) - (y.val : ℤ)` and `((x - y).val : ℤ)` are congruent mod `p`
  have hmod : (((x.val : ℤ) - (y.val : ℤ)) - (((x - y).val : ℕ) : ℤ)) % (p : ℤ) = 0 := by
    have hcast : ((((x.val : ℤ) - (y.val : ℤ)) - (((x - y).val : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      simp
    have hdvd : (p : ℤ) ∣ (((x.val : ℤ) - (y.val : ℤ)) - (((x - y).val : ℕ) : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
    exact Int.emod_eq_zero_of_dvd hdvd
  have hdvd : (p : ℤ) ∣ (((x.val : ℤ) - (y.val : ℤ)) - (((x - y).val : ℕ) : ℤ)) :=
    Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨k, hk⟩
  have hreal : (j : ℝ) * (x.val : ℝ) / (p : ℝ) + -((j : ℝ) * (y.val : ℝ) / (p : ℝ)) =
      (j : ℝ) * ((x - y).val : ℝ) / (p : ℝ) + (((j : ℤ) * k : ℤ) : ℝ) := by
    have hk_r : (x.val : ℝ) - (y.val : ℝ) = ((x - y).val : ℝ) + (p : ℝ) * (k : ℝ) := by
      have : ((x.val : ℤ) - (y.val : ℤ) : ℝ) =
          ((((x - y).val : ℕ) : ℤ) + (p : ℤ) * k : ℤ) := by
        exact_mod_cast (sub_eq_iff_eq_add'.mp hk)
      simpa using this
    push_cast
    calc
      (j : ℝ) * (x.val : ℝ) / (p : ℝ) + -((j : ℝ) * (y.val : ℝ) / (p : ℝ))
        = (j : ℝ) * ((x.val : ℝ) - (y.val : ℝ)) / (p : ℝ) := by ring
      _ = (j : ℝ) * (((x - y).val : ℝ) + (p : ℝ) * (k : ℝ)) / (p : ℝ) := by rw [hk_r]
      _ = (j : ℝ) * ((x - y).val : ℝ) / (p : ℝ) + (j : ℝ) * (k : ℝ) := by
            field_simp [hp_ne]
  rw [hreal, expChar_add_int]

lemma sum_zmod_expChar_mul_eq {p j : ℕ} [NeZero p] (hp : p.Prime) (hj : j ∈ Finset.Ico 1 p)
    (c : ZMod p) :
    ∑ y : ZMod p, expChar ((j : ℝ) * (((c * y).val : ℕ) : ℝ) / (p : ℝ)) =
      if c = 0 then (p : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hc : c = 0
  · subst hc
    simp [expChar_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    -- Multiplication by `c ≠ 0` is a bijection on `ZMod p`
    have hbij : (∑ y : ZMod p, expChar ((j : ℝ) * ((c * y).val : ℝ) / (p : ℝ))) =
        ∑ z : ZMod p, expChar ((j : ℝ) * (z.val : ℝ) / (p : ℝ)) := by
      refine Finset.sum_bij (fun (y : ZMod p) _ ↦ c * y) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ _ y₂ _ h; exact mul_left_cancel₀ hc h
      · intro z _; exact ⟨c⁻¹ * z, Finset.mem_univ _, mul_inv_cancel_left₀ hc z⟩
      · intro _ _; rfl
    have hbij_range : (∑ z : ZMod p, expChar ((j : ℝ) * (z.val : ℝ) / (p : ℝ))) =
        ∑ v ∈ Finset.range p, expChar ((v : ℝ) * ((j : ℤ) : ℝ) / (p : ℝ)) := by
      refine Finset.sum_bij (fun (z : ZMod p) _ ↦ z.val) ?_ ?_ ?_ ?_
      · intro z _; exact Finset.mem_range.mpr (ZMod.val_lt z)
      · intro z₁ _ z₂ _ h; exact ZMod.val_injective p h
      · intro v hv
        exact ⟨(v : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)⟩
      · intro z _; congr 1; push_cast; ring
    rw [hbij, hbij_range, sum_range_expChar_div hp.pos (j : ℤ)]
    have hj_Ico := Finset.mem_Ico.mp hj
    split_ifs with hdvd
    · exfalso
      rcases hdvd with ⟨k, hk⟩
      have hkne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
      have hge : (p : ℤ) ≤ |(p : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ p)]
        nlinarith [Int.one_le_abs hkne]
      rw [← hk, abs_of_nonneg (by omega)] at hge
      omega
    · rfl

lemma fourierBiasMod_paleyResidues_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    fourierBiasMod (paleyResidues p) p ≤ (Real.sqrt (p : ℝ) + 1) / 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := by omega
  unfold fourierBiasMod
  split_ifs
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  let G : ℂ := ∑ x : ZMod p,
    ((quadraticChar (ZMod p) x : ℤ) : ℂ) * expChar ((j : ℝ) * (x.val : ℝ) / (p : ℝ))
  -- Step 1: `2 * fourierSumMod (paleyResidues p) p j = -1 + G`
  have hrel : 2 * fourierSumMod (paleyResidues p) p j = -1 + G := by
    have hbij_G : G = ∑ v ∈ Finset.Ico 1 p,
        ((quadraticChar (ZMod p) (v : ZMod p) : ℤ) : ℂ) *
          expChar (((j * v : ℕ) : ℝ) / (p : ℝ)) := by
      have hall : G = ∑ v ∈ Finset.range p,
          ((quadraticChar (ZMod p) (v : ZMod p) : ℤ) : ℂ) *
            expChar ((j : ℝ) * (v : ℝ) / (p : ℝ)) := by
        refine Finset.sum_bij (fun (x : ZMod p) _ ↦ x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
        · intro x₁ _ x₂ _ h; exact ZMod.val_injective p h
        · intro v hv
          exact ⟨(v : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)⟩
        · intro x _; simp
      rw [hall]
      have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : quadraticChar (ZMod p) (0 : ZMod p) = 0 := by simp
      rw [Nat.cast_zero, h0, Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast; rfl
    have hones : ∑ v ∈ Finset.Ico 1 p, expChar (((j * v : ℕ) : ℝ) / (p : ℝ)) = -1 := by
      have htot := sum_range_expChar_div hp.pos (j : ℤ)
      have hj_Ico := Finset.mem_Ico.mp hj
      have hndvd : ¬ ((p : ℤ) ∣ (j : ℤ)) := by
        rintro ⟨k, hk⟩
        have hkne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
        have hge : (p : ℤ) ≤ |(p : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ p)]
          nlinarith [Int.one_le_abs hkne]
        rw [← hk, abs_of_nonneg (by omega)] at hge
        omega
      simp only [hndvd, ↓reduceIte] at htot
      have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at htot
      have h0 : expChar ((0 : ℕ) * ((j : ℤ) : ℝ) / (p : ℝ)) = 1 := by simp [expChar_zero]
      rw [h0] at htot
      have hmatch : ∑ v ∈ Finset.Ico 1 p, expChar (((j * v : ℕ) : ℝ) / (p : ℝ)) =
          ∑ v ∈ Finset.Ico 1 p, expChar ((v : ℝ) * ((j : ℤ) : ℝ) / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1; push_cast; ring
      rw [hmatch]
      linear_combination htot
    calc
      2 * fourierSumMod (paleyResidues p) p j
        = ∑ v ∈ paleyResidues p, (2 : ℂ) * expChar (((j * v : ℕ) : ℝ) / (p : ℝ)) := by
            unfold fourierSumMod; rw [Finset.mul_sum]
      _ = ∑ v ∈ Finset.Ico 1 p,
            (if IsSquare (v : ZMod p) then (2 : ℂ) else 0) *
              expChar (((j * v : ℕ) : ℝ) / (p : ℝ)) := by
            have hp_eq : paleyResidues p =
                (Finset.Ico 1 p).filter (fun (v : ℕ) ↦ IsSquare (v : ZMod p)) := by
              ext v; simp [mem_paleyResidues]
            rw [hp_eq, Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ v ∈ Finset.Ico 1 p,
            ((1 : ℂ) + ((quadraticChar (ZMod p) (v : ZMod p) : ℤ) : ℂ)) *
              expChar (((j * v : ℕ) : ℝ) / (p : ℝ)) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            congr 1
            have hv_Ico := Finset.mem_Ico.mp hv
            have hv_ne0 : (v : ZMod p) ≠ 0 := by
              intro h0
              have hval := congrArg ZMod.val h0
              rw [ZMod.val_natCast_of_lt hv_Ico.2, ZMod.val_zero] at hval
              omega
            split_ifs with hsq
            · rw [quadraticChar_eq_one_of_isSquare hv_ne0 hsq]; norm_num
            · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num
      _ = (∑ v ∈ Finset.Ico 1 p, expChar (((j * v : ℕ) : ℝ) / (p : ℝ))) + G := by
            rw [hbij_G, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = -1 + G := by rw [hones]
  -- Step 2: `‖G‖ ^ 2 = p`
  have hG_sq : ‖G‖ ^ 2 = (p : ℝ) := by
    rw [norm_sq_eq_re_mul_star]
    have hprod : G * (starRingEnd ℂ) G =
        ∑ y : ZMod p, ∑ x : ZMod p,
          ((quadraticChar (ZMod p) x * quadraticChar (ZMod p) y : ℤ) : ℂ) *
            expChar ((j : ℝ) * ((x - y).val : ℝ) / (p : ℝ)) := by
      dsimp [G]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, map_intCast, star_expChar]
      have hexp := expChar_zmod_sub_val hp.pos j x y
      push_cast
      calc
        ((quadraticChar (ZMod p) x : ℂ) * expChar ((j : ℝ) * (x.val : ℝ) / (p : ℝ))) *
            ((quadraticChar (ZMod p) y : ℂ) * expChar (-((j : ℝ) * (y.val : ℝ) / (p : ℝ))))
          = ((quadraticChar (ZMod p) x : ℂ) * (quadraticChar (ZMod p) y : ℂ)) *
              (expChar ((j : ℝ) * (x.val : ℝ) / (p : ℝ)) *
                expChar (-((j : ℝ) * (y.val : ℝ) / (p : ℝ)))) := by ring
        _ = ((quadraticChar (ZMod p) x : ℂ) * (quadraticChar (ZMod p) y : ℂ)) *
              expChar ((j : ℝ) * ((x - y).val : ℝ) / (p : ℝ)) := by rw [hexp]
    rw [hprod]
    -- Drop `y = 0` (where `quadraticChar 0 = 0`) and reindex `x = u * y` for `y ≠ 0`
    have hinner_y : ∀ y : ZMod p,
        (∑ x : ZMod p,
          ((quadraticChar (ZMod p) x * quadraticChar (ZMod p) y : ℤ) : ℂ) *
            expChar ((j : ℝ) * ((x - y).val : ℝ) / (p : ℝ))) =
        if y = 0 then 0 else
          ∑ u : ZMod p,
            ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
              expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ)) := by
      intro y
      by_cases hy : y = 0
      · subst hy
        simp
      · simp only [hy, ↓reduceIte]
        refine Finset.sum_bij (fun (x : ZMod p) _ ↦ x * y⁻¹) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h
          have := congrArg (· * y) h
          simpa [inv_mul_cancel_right₀ hy] using this
        · intro u _
          exact ⟨u * y, Finset.mem_univ _, by simp [mul_inv_cancel_right₀ hy]⟩
        · intro x _
          have hsub : (x * y⁻¹ - 1) * y = x - y := by
            rw [sub_mul, one_mul, inv_mul_cancel_right₀ hy]
          have hchi : quadraticChar (ZMod p) x * quadraticChar (ZMod p) y =
              quadraticChar (ZMod p) (x * y⁻¹) := by
            have h1 : x = (x * y⁻¹) * y := by rw [inv_mul_cancel_right₀ hy]
            conv_lhs => rw [h1, map_mul]
            have hy_sq : quadraticChar (ZMod p) y * quadraticChar (ZMod p) y = 1 := by
              rcases quadraticChar_dichotomy hy with h | h <;> rw [h] <;> norm_num
            rw [mul_assoc, hy_sq, mul_one]
          rw [hsub, hchi]
    have hsum_y : (∑ y : ZMod p, ∑ x : ZMod p,
          ((quadraticChar (ZMod p) x * quadraticChar (ZMod p) y : ℤ) : ℂ) *
            expChar ((j : ℝ) * ((x - y).val : ℝ) / (p : ℝ))) =
        ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
          ((∑ y : ZMod p, expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ))) - 1) := by
      calc
        _ = ∑ y ∈ Finset.univ.erase (0 : ZMod p),
              ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
                expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ)) := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
            have h0 := hinner_y 0
            simp only [↓reduceIte] at h0
            rw [h0, add_zero]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hy_ne0 : y ≠ 0 := Finset.ne_of_mem_erase hy
            rw [hinner_y y]
            simp only [hy_ne0, ↓reduceIte]
        _ = ∑ u : ZMod p, ∑ y ∈ Finset.univ.erase (0 : ZMod p),
              ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
                expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ)) := Finset.sum_comm
        _ = ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
              ((∑ y : ZMod p, expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ))) - 1) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            have hadd := Finset.sum_erase_add Finset.univ
              (fun y : ZMod p ↦ expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ)))
              (Finset.mem_univ (0 : ZMod p))
            simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div, expChar_zero] at hadd
            linear_combination hadd
    rw [hsum_y]
    have hsum_u : (∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
          ((∑ y : ZMod p, expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ))) - 1)) =
        (p : ℂ) := by
      have hterm : ∀ u : ZMod p,
          ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
            ((∑ y : ZMod p, expChar ((j : ℝ) * (((u - 1) * y).val : ℝ) / (p : ℝ))) - 1) =
          (if u = 1 then (p : ℂ) else 0) - ((quadraticChar (ZMod p) u : ℤ) : ℂ) := by
        intro u
        rw [sum_zmod_expChar_mul_eq hp hj (u - 1)]
        by_cases hu : u = 1
        · subst hu
          have hchi1 : quadraticChar (ZMod p) (1 : ZMod p) = 1 := map_one _
          simp [hchi1]
        · have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
          simp [hu, hne]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hchi_sum : ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℂ) = 0 := by
        rw [← Int.cast_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hp3), Int.cast_zero]
      rw [hchi_sum, sub_zero]
      simp
    rw [hsum_u]
    simp
  have hG_norm : ‖G‖ = Real.sqrt (p : ℝ) := by
    rw [← hG_sq, Real.sqrt_sq (norm_nonneg G)]
  have htwo_norm : 2 * ‖fourierSumMod (paleyResidues p) p j‖ ≤ 1 + Real.sqrt (p : ℝ) := by
    have h1 : ‖(2 : ℂ) * fourierSumMod (paleyResidues p) p j‖ =
        2 * ‖fourierSumMod (paleyResidues p) p j‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [← h1, hrel]
    calc
      ‖(-1 : ℂ) + G‖ ≤ ‖(-1 : ℂ)‖ + ‖G‖ := norm_add_le _ _
      _ = 1 + Real.sqrt (p : ℝ) := by rw [norm_neg, norm_one, hG_norm]
  linarith

/-! ### Unconditional classical Lonely Runner bound and two-sided theorem for `paleyResidues p` -/

lemma le_distInt_of_mod_bounds {m D c : ℕ} (hD : 1 ≤ D)
    (hc1 : c ≤ m % D) (hc2 : c + m % D ≤ D) :
    (c : ℝ) / (D : ℝ) ≤ distInt ((m : ℝ) / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [le_distInt_iff_forall_int]
  intro z
  rw [div_le_iff₀ hD_pos]
  have hsub : ((m : ℝ) / (D : ℝ) - (z : ℝ)) * (D : ℝ) =
      (m : ℝ) - (z : ℝ) * (D : ℝ) := by
    field_simp [ne_of_gt hD_pos]
  have habs_mul : |(m : ℝ) / (D : ℝ) - (z : ℝ)| * (D : ℝ) =
      |(m : ℝ) - (z : ℝ) * (D : ℝ)| := by
    calc
      |(m : ℝ) / (D : ℝ) - (z : ℝ)| * (D : ℝ)
        = |(m : ℝ) / (D : ℝ) - (z : ℝ)| * |(D : ℝ)| := by rw [abs_of_pos hD_pos]
      _ = |((m : ℝ) / (D : ℝ) - (z : ℝ)) * (D : ℝ)| := (abs_mul _ _).symm
      _ = |(m : ℝ) - (z : ℝ) * (D : ℝ)| := by rw [hsub]
  rw [habs_mul]
  have hdiv_mod : (m : ℤ) = ((m / D : ℕ) : ℤ) * (D : ℤ) + ((m % D : ℕ) : ℤ) := by
    have := (Nat.div_add_mod m D).symm
    have hmul : D * (m / D) = (m / D) * D := mul_comm _ _
    rw [hmul] at this
    exact_mod_cast this
  have hc1_z : (c : ℤ) ≤ ((m % D : ℕ) : ℤ) := by exact_mod_cast hc1
  have hc2_z : (c : ℤ) + ((m % D : ℕ) : ℤ) ≤ (D : ℤ) := by exact_mod_cast hc2
  have hint : (c : ℤ) ≤ |(m : ℤ) - z * (D : ℤ)| := by
    by_cases hz : z ≤ ((m / D : ℕ) : ℤ)
    · have hnn : (c : ℤ) ≤ (m : ℤ) - z * (D : ℤ) := by
        have hprod_nn : (0 : ℤ) ≤ (((m / D : ℕ) : ℤ) - z) * (D : ℤ) :=
          mul_nonneg (by omega) (by omega)
        have hrel : (m : ℤ) - z * (D : ℤ) =
            (((m / D : ℕ) : ℤ) - z) * (D : ℤ) + ((m % D : ℕ) : ℤ) := by linarith
        linarith
      exact le_trans hnn (le_abs_self _)
    · have hge : ((m / D : ℕ) : ℤ) + 1 ≤ z := by omega
      have hnn : (c : ℤ) ≤ z * (D : ℤ) - (m : ℤ) := by
        have hprod_nn : (0 : ℤ) ≤ (z - (((m / D : ℕ) : ℤ) + 1)) * (D : ℤ) :=
          mul_nonneg (by omega) (by omega)
        have hrel : z * (D : ℤ) - (m : ℤ) =
            (z - (((m / D : ℕ) : ℤ) + 1)) * (D : ℤ) + ((D : ℤ) - ((m % D : ℕ) : ℤ)) := by
          linarith
        linarith
      have habs_neg : z * (D : ℤ) - (m : ℤ) ≤ |(m : ℤ) - z * (D : ℤ)| := by
        rw [← abs_neg, neg_sub]
        exact le_abs_self _
      exact le_trans hnn habs_neg
  have hcast : (|(m : ℤ) - z * (D : ℤ)| : ℝ) = |(m : ℝ) - (z : ℝ) * (D : ℝ)| := by
    push_cast; rfl
  rw [← hcast]
  exact_mod_cast hint

/-- Every Paley quadratic-residue speed set `paleyResidues p` (`p ≥ 3` prime) satisfies the
classical Wills–Goddyn Lonely Runner Conjecture `ML(Q_p) ≥ 1 / (|Q_p| + 1) = 2 / (p + 1)` via an
explicit rational witness `t ∈ [0, 1)`. -/
theorem paleyResidues_lonely_runner {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ paleyResidues p,
      (1 / (((paleyResidues p).card + 1 : ℕ) : ℝ)) ≤ distInt (t * (v : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hcard := card_paleyResidues hp hp3
  have hthresh : (1 / (((paleyResidues p).card + 1 : ℕ) : ℝ)) = 2 / ((p + 1 : ℕ) : ℝ) := by
    rw [hcard]
    have h1 : 2 * ((p - 1) / 2 + 1) = p + 1 := by omega
    have h1r : (2 : ℝ) * ((((p - 1) / 2 + 1 : ℕ) : ℝ)) = ((p + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hpos1 : (0 : ℝ) < (((p - 1) / 2 + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2)]
    linarith
  rw [hthresh]
  by_cases hmod4 : p % 4 = 1
  · -- Case 1: `p ≡ 1 (mod 4)` -> pick any quadratic non-residue `a ∈ {1, …, p - 1}` and `t = a / p`
    have hnot_sub : ¬ (Finset.Ico 1 p ⊆ paleyResidues p) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico, hcard] at hle
      omega
    rcases Finset.not_subset.mp hnot_sub with ⟨a, ha_Ico, ha_not⟩
    have ha_bounds := Finset.mem_Ico.mp ha_Ico
    have ha_nsq : ¬ IsSquare (a : ZMod p) := by
      intro hsq
      exact ha_not (mem_paleyResidues.mpr ⟨ha_Ico, hsq⟩)
    refine ⟨(a : ℝ) / (p : ℝ), ?_, ?_⟩
    · refine ⟨by positivity, ?_⟩
      rw [div_lt_one (Nat.cast_pos.mpr hp.pos)]
      exact_mod_cast ha_bounds.2
    · intro v hv
      rcases mem_paleyResidues.mp hv with ⟨hv_Ico, hv_sq⟩
      have hv_bounds := Finset.mem_Ico.mp hv_Ico
      let r : ℕ := (a * v) % p
      have hr_lt : r < p := Nat.mod_lt _ hp.pos
      have hr_zmod : (r : ZMod p) = (a : ZMod p) * (v : ZMod p) := by
        dsimp [r]; simp
      have ha_ne0 : (a : ZMod p) ≠ 0 := by
        intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt ha_bounds.2, ZMod.val_zero] at this; omega
      have hv_ne0 : (v : ZMod p) ≠ 0 := by
        intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hv_bounds.2, ZMod.val_zero] at this; omega
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        have : (r : ZMod p) = 0 := by rw [hr0]; simp
        rw [hr_zmod] at this
        exact mul_ne_zero ha_ne0 hv_ne0 this
      have hr_chi : quadraticChar (ZMod p) (r : ZMod p) = -1 := by
        rw [hr_zmod, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr ha_nsq,
          quadraticChar_eq_one_of_isSquare hv_ne0 hv_sq]
        norm_num
      have hr_nsq : ¬ IsSquare (r : ZMod p) :=
        quadraticChar_neg_one_iff_not_isSquare.mp hr_chi
      have hr_ne1 : r ≠ 1 := by
        intro hr1
        rw [hr1] at hr_nsq
        exact hr_nsq ⟨1, by norm_num⟩
      have hr_ne_pm1 : r ≠ p - 1 := by
        intro hrp
        have hneg1_sq : IsSquare (-1 : ZMod p) :=
          (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
        have hcast_pm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
          have hnat : p - 1 + 1 = p := by omega
          have h1 := congrArg (Nat.cast : ℕ → ZMod p) hnat
          push_cast at h1
          rw [ZMod.natCast_self] at h1
          linear_combination h1
        rw [hrp, hcast_pm1] at hr_nsq
        exact hr_nsq hneg1_sq
      have hr_ge2 : 2 ≤ r := by omega
      have hr_le : 2 + r ≤ p := by omega
      have hmul_eq : ((a : ℝ) / (p : ℝ)) * (v : ℝ) = ((a * v : ℕ) : ℝ) / (p : ℝ) := by
        push_cast; ring
      rw [hmul_eq]
      have hdist := le_distInt_of_mod_bounds hp.pos hr_ge2 hr_le
      have hmono : (2 : ℝ) / ((p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) / (p : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hp.pos)
        exact_mod_cast (Nat.le_succ p)
      exact le_trans hmono (by simpa using hdist)
  · -- `p ≡ 3 (mod 4)`: either `p ≡ 3 (mod 8)` or `p ≡ 7 (mod 8)`
    have hmod4_3 : p % 4 = 3 := by omega
    by_cases hmod8 : p % 8 = 3
    · -- Case 2: `p ≡ 3 (mod 8)` -> `t = 2 / (p + 1)`
      refine ⟨(2 : ℝ) / ((p + 1 : ℕ) : ℝ), ?_, ?_⟩
      · refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        have : (4 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ p + 1 by omega)
        linarith
      · intro v hv
        rcases mem_paleyResidues.mp hv with ⟨hv_Ico, hv_sq⟩
        have hv_bounds := Finset.mem_Ico.mp hv_Ico
        have hv_ne_half : v ≠ (p + 1) / 2 := by
          intro hveq
          have htwo_mul : (2 : ZMod p) * (v : ZMod p) = 1 := by
            have hnat : 2 * v = p + 1 := by omega
            have hcast : ((2 * v : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hnat]
            push_cast at hcast
            rw [ZMod.natCast_self, zero_add] at hcast
            exact hcast
          have hv_ne0 : (v : ZMod p) ≠ 0 := by
            intro h0; have := congrArg ZMod.val h0
            rw [ZMod.val_natCast_of_lt hv_bounds.2, ZMod.val_zero] at this; omega
          have h2_chi : quadraticChar (ZMod p) (2 : ZMod p) = 1 := by
            have h1 := congrArg (quadraticChar (ZMod p)) htwo_mul
            rw [map_mul, quadraticChar_eq_one_of_isSquare hv_ne0 hv_sq, mul_one, map_one] at h1
            exact h1
          have h2_nsq : ¬ IsSquare (2 : ZMod p) := by
            rw [ZMod.exists_sq_eq_two_iff (by omega)]
            omega
          exact (quadraticChar_neg_one_iff_not_isSquare.mpr h2_nsq) |> fun h ↦ by omega
        have hmod_bounds : 2 ≤ (2 * v) % (p + 1) ∧ 2 + (2 * v) % (p + 1) ≤ p + 1 := by
          rcases lt_or_gt_of_ne hv_ne_half with hlt | hgt
          · have hlt_mod : 2 * v < p + 1 := by omega
            rw [Nat.mod_eq_of_lt hlt_mod]
            omega
          · have hdiv1 : 2 * v = (p + 1) + (2 * v - (p + 1)) := by omega
            have hrem_lt : 2 * v - (p + 1) < p + 1 := by omega
            have hmod_eq : (2 * v) % (p + 1) = 2 * v - (p + 1) := by
              conv_lhs => rw [hdiv1]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt]
            rw [hmod_eq]
            omega
        have hmul_eq : ((2 : ℝ) / ((p + 1 : ℕ) : ℝ)) * (v : ℝ) =
            ((2 * v : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hmul_eq]
        simpa using le_distInt_of_mod_bounds (by omega) hmod_bounds.1 hmod_bounds.2
    · -- Case 3: `p ≡ 7 (mod 8)` (`p ≥ 7`) -> `t = 2 (p + 2) / (p (p + 1))`
      have hmod8_7 : p % 8 = 7 := by omega
      have hp7 : 7 ≤ p := by omega
      let num : ℕ := 2 * (p + 2)
      let den : ℕ := p * (p + 1)
      refine ⟨(num : ℝ) / (den : ℝ), ?_, ?_⟩
      · refine ⟨by positivity, ?_⟩
        rw [div_lt_one (Nat.cast_pos.mpr (by dsimp [den]; nlinarith))]
        have hlt_nat : num < den := by dsimp [num, den]; nlinarith
        exact_mod_cast hlt_nat
      · intro v hv
        rcases mem_paleyResidues.mp hv with ⟨hv_Ico, hv_sq⟩
        have hv_bounds := Finset.mem_Ico.mp hv_Ico
        let r0 : ℕ := (2 * v) % p
        have hr0_lt : r0 < p := Nat.mod_lt _ hp.pos
        have hr0_zmod : (r0 : ZMod p) = (2 : ZMod p) * (v : ZMod p) := by
          dsimp [r0]; simp
        have h2_sq : IsSquare (2 : ZMod p) :=
          (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hmod8_7)
        have h2_ne0 : (2 : ZMod p) ≠ 0 := by
          intro h0
          have h0' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
          have := congrArg ZMod.val h0'
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
          omega
        have hv_ne0 : (v : ZMod p) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hv_bounds.2, ZMod.val_zero] at this; omega
        have hr0_ne0 : r0 ≠ 0 := by
          intro h0
          have : (r0 : ZMod p) = 0 := by rw [h0]; simp
          rw [hr0_zmod] at this
          exact mul_ne_zero h2_ne0 hv_ne0 this
        have hr0_sq : IsSquare (r0 : ZMod p) := by
          rw [hr0_zmod]
          exact IsSquare.mul h2_sq hv_sq
        have hneg1_nsq : ¬ IsSquare (-1 : ZMod p) := by
          rw [ZMod.exists_sq_eq_neg_one_iff]
          omega
        -- Exclude `r0 ∈ {p - 1, p - 2, p - 4}` because `-1, -2, -4` are non-squares mod `p`
        have hr0_not_bad : r0 ≠ p - 1 ∧ r0 ≠ p - 2 ∧ r0 ≠ p - 4 := by
          have hsub_cast : ∀ k : ℕ, k ≤ p → ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
            intro k hk
            have h1 := congrArg (Nat.cast : ℕ → ZMod p) (Nat.sub_add_cancel hk)
            push_cast at h1
            rw [ZMod.natCast_self] at h1
            linear_combination h1
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            rw [heq, hsub_cast 1 (by omega), Nat.cast_one] at hr0_sq
            exact hneg1_nsq hr0_sq
          · intro heq
            rw [heq, hsub_cast 2 (by omega)] at hr0_sq
            have hchi : quadraticChar (ZMod p) (-(2 : ZMod p)) = -1 := by
              have : (-(2 : ZMod p)) = (-1 : ZMod p) * (2 : ZMod p) := by ring
              rw [this, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hneg1_nsq,
                quadraticChar_eq_one_of_isSquare h2_ne0 h2_sq]
              norm_num
            exact (quadraticChar_neg_one_iff_not_isSquare.mp hchi) hr0_sq
          · intro heq
            rw [heq, hsub_cast 4 (by omega)] at hr0_sq
            have h4_sq : IsSquare ((4 : ℕ) : ZMod p) := ⟨2, by push_cast; ring⟩
            have h4_ne0 : ((4 : ℕ) : ZMod p) ≠ 0 := by
              intro h0; have := congrArg ZMod.val h0
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
            have hchi : quadraticChar (ZMod p) (-((4 : ℕ) : ZMod p)) = -1 := by
              have : (-((4 : ℕ) : ZMod p)) = (-1 : ZMod p) * ((4 : ℕ) : ZMod p) := by ring
              rw [this, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hneg1_nsq,
                quadraticChar_eq_one_of_isSquare h4_ne0 h4_sq]
              norm_num
            exact (quadraticChar_neg_one_iff_not_isSquare.mp hchi) hr0_sq
        have hr0_le_p3 : r0 ≤ p - 3 := by omega
        let s : ℕ := r0 * (p + 1) + 2 * v
        have hs_lt_den : s < den := by
          dsimp [s, den]
          have hp3_sub : p - 3 + 3 = p := by omega
          nlinarith
        have hmod_eq : (num * v) % den = s := by
          have hdiv_r0 : 2 * v = p * ((2 * v) / p) + r0 := (Nat.div_add_mod (2 * v) p).symm
          have hdecomp : num * v = den * ((2 * v) / p) + s := by
            dsimp [num, den, s]
            calc
              2 * (p + 2) * v = (2 * v) * (p + 1) + 2 * v := by ring
              _ = (p * ((2 * v) / p) + r0) * (p + 1) + 2 * v := by rw [← hdiv_r0]
              _ = p * (p + 1) * ((2 * v) / p) + (r0 * (p + 1) + 2 * v) := by ring
          rw [hdecomp, mul_comm den, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs_lt_den]
        let q0 : ℕ := (2 * v) / p
        have hq_dich : q0 = 0 ∨ q0 = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp
            (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : 2 * v < p * 2)))
        have hs_low : 2 * p ≤ s := by
          by_cases hr1 : r0 = 1
          · have h2v_eq : 2 * v = p + 1 := by
              have hdiv_r0 : 2 * v = p * q0 + r0 := (Nat.div_add_mod (2 * v) p).symm
              rw [hr1] at hdiv_r0
              rcases hq_dich with hq0 | hq1
              · rw [hq0] at hdiv_r0; omega
              · rw [hq1] at hdiv_r0; omega
            dsimp [s]; rw [hr1, h2v_eq]; omega
          · have hr2 : 2 ≤ r0 := by omega
            dsimp [s]; nlinarith
        have hs_high : 2 * p + s ≤ den := by
          by_cases hrp3 : r0 = p - 3
          · have h2v_eq : 2 * v = p - 3 := by
              have hdiv_r0 : 2 * v = p * q0 + r0 := (Nat.div_add_mod (2 * v) p).symm
              rw [hrp3] at hdiv_r0
              rcases hq_dich with hq0 | hq1
              · rw [hq0] at hdiv_r0; omega
              · rw [hq1] at hdiv_r0; omega
            dsimp [s, den]
            rw [hrp3, h2v_eq]
            have hp3_sub : p - 3 + 3 = p := by omega
            nlinarith
          · have hr_le_p5 : r0 ≤ p - 5 := by omega
            dsimp [s, den]
            have hp5_sub : p - 5 + 5 = p := by omega
            nlinarith
        have hmul_eq : ((num : ℝ) / (den : ℝ)) * (v : ℝ) =
            ((num * v : ℕ) : ℝ) / (den : ℝ) := by push_cast; ring
        rw [hmul_eq]
        have hden_ge : 1 ≤ den := by dsimp [den]; nlinarith
        have hdist := le_distInt_of_mod_bounds (c := 2 * p) hden_ge
          (by rw [hmod_eq]; exact hs_low) (by rw [hmod_eq]; exact hs_high)
        have hratio : (((2 * p : ℕ) : ℝ) / (den : ℝ)) = 2 / ((p + 1 : ℕ) : ℝ) := by
          dsimp [den]
          push_cast
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          rw [mul_comm (2 : ℝ) (p : ℝ), mul_div_mul_left _ _ hp_ne]
        rwa [hratio] at hdist

/-- **Two-Sided Quasirandom Decay and Classical Lonely Runner Theorem for Paley Speed Sets**:
for every odd prime `p ≥ 3`, Chung and Graham's (`[CG1992]`, §6) canonical quadratic-residue speed
set `paleyResidues p ⊆ {1, …, p - 1}` has size `(p - 1) / 2`, satisfies `ℤ/pℤ`-Fourier bias at most
`(√p + 1) / 2`, satisfies the classical Wills–Goddyn Lonely Runner Conjecture
`ML(Q_p) ≥ 1 / (|Q_p| + 1) = 2 / (p + 1)`, and yet has maximum loneliness at most
`6 * √((√p + 1) / (p - 1)) = O(p^{-1/4}) → 0` (refuting Czerwiński's `1/2 - ε` bound in
Perarnau–Serra Open Problem 10). -/
theorem paleyResidues_quasirandom_and_lonely_runner {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (paleyResidues p).card = (p - 1) / 2 ∧
    fourierBiasMod (paleyResidues p) p ≤ (Real.sqrt (p : ℝ) + 1) / 2 ∧
    (∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ paleyResidues p,
      (1 / (((paleyResidues p).card + 1 : ℕ) : ℝ)) ≤ distInt (t * (v : ℝ))) ∧
    (∀ t : ℝ, ∃ v ∈ paleyResidues p,
      distInt (t * (v : ℝ)) ≤
        6 * Real.sqrt ((Real.sqrt (p : ℝ) + 1) / ((p - 1 : ℕ) : ℝ))) := by
  have hcard := card_paleyResidues hp hp3
  have hbias := fourierBiasMod_paleyResidues_le hp hp3
  refine ⟨hcard, hbias, paleyResidues_lonely_runner hp hp3, fun t ↦ ?_⟩
  have hp2 : 2 ≤ p := by omega
  have hne : (paleyResidues p).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]; omega
  rcases maxLoneliness_le_six_sqrt_fourierBiasMod hp2 (paleyResidues_subset_Ico p) hne t with
    ⟨v, hv, hdist⟩
  refine ⟨v, hv, le_trans hdist ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  rw [hcard]
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2card : 2 * ((p - 1) / 2) = p - 1 := by omega
  have h2card_r : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast h2card
  have hcard_pos : (0 : ℝ) < (((p - 1) / 2 : ℕ) : ℝ) := by
    have : 0 < (p - 1) / 2 := by omega
    exact Nat.cast_pos.mpr this
  have hdiv_le : fourierBiasMod (paleyResidues p) p / (((p - 1) / 2 : ℕ) : ℝ) ≤
      ((Real.sqrt (p : ℝ) + 1) / 2) / (((p - 1) / 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hbias (le_of_lt hcard_pos)
  refine le_trans hdiv_le (le_of_eq ?_)
  rw [div_div, h2card_r]

end TruthMines.LonelyRunnerQuasirandomSidon
