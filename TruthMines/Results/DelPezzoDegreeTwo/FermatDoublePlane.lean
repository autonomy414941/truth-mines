module

public import TruthMines.Results.DelPezzoDegreeTwo.Balance
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Zero-excluded-subset Manin bound on `x₀⁴ + x₁⁴ + x₂⁴ = y²`

The Fermat double plane
`X : y² = x₀⁴ + x₁⁴ + x₂⁴ ⊂ ℙ(1, 1, 1, 2)`
is a smooth del Pezzo surface of degree `2` over `ℚ` with no `ℚ`-rational exceptional
`(-1)`-curves (and with Zariski-dense rational points including `[0 : 0 : 1 : 1]` and
`[12 : 15 : 20 : 481]`).

We prove by elementary rational elimination (`fermatQuartic_offExceptional`) that `X`
contains **zero** `ℚ`-rational exceptional `(-1)`-curves (none of the `28` geometric
bitangents of `X₀⁴ + X₁⁴ + X₂⁴ = 0` splits into rational quadratic squares over `ℚ`).
Specializing `manin_degree_two_upper` therefore yields:

1. **`fermat_double_plane_upper`**: For every `ε > 0`, **every** finite set of
   weighted-projectively distinct nonzero integral solutions to `x₀⁴ + x₁⁴ + x₂⁴ = y²`
   with `max(|x₀|, |x₁|, |x₂|) ≤ B` has cardinality `≤ C B^{1 + ε}` with **no** excluded
   curves or points.
2. **`card_sum_three_fourth_powers_eq_square_le`**: Separating `(0, 0, 0, 0)`, folding by the
   weighted involution `(x₀, x₁, x₂, y) ↦ (-x₀, -x₁, -x₂, y)`, and grouping by
   `g = gcd(|x₀|, |x₁|, |x₂|)` (where `g⁴ ∣ y²` implies `g² ∣ y`), the total number of
   unrestricted integer solutions `(x₀, x₁, x₂, y) ∈ ℤ⁴` with `|x₀|, |x₁|, |x₂| ≤ B` to
   `x₀⁴ + x₁⁴ + x₂⁴ = y²` satisfies `≤ C B^{1 + ε}` unconditionally, answering
   T. D. Browning (*Clay Math. Proc.* 7, 2007, p. 53, problem (v)). Axis solutions
   `(k, 0, 0, ±k²)` and positive multiples `(12 k, 15 k, 20 k, 481 k²)` of L. J. Lander's
   solution `12⁴ + 15⁴ + 20⁴ = 481²` (*Fibonacci Quart.* 28(2), 1990, §5) show that the
   exponent `1 + ε` is optimal up to `B^ε`.
-/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section

namespace TruthMines.Results.DelPezzoDegreeTwo

lemma fermatQuartic_homogeneous : fermatQuartic.IsHomogeneous 4 :=
  (((isHomogeneous_X ℤ (0 : Fin 3)).pow 4).add
    ((isHomogeneous_X ℤ (1 : Fin 3)).pow 4)).add
    ((isHomogeneous_X ℤ (2 : Fin 3)).pow 4)

lemma onDP2_fermatQuartic_iff (x : Point) :
    OnDP2 fermatQuartic x ↔ (x 2) ^ 2 = (x 0) ^ 4 + (x 1) ^ 4 + (x 3) ^ 4 := by
  simp [OnDP2, fermatQuartic, baseVec, baseIdx]

lemma fermatQuartic_smooth : SmoothQuartic fermatQuartic := by
  intro u hu
  ext j
  have hj := hu j
  have hpd : pderiv j fermatQuartic = 4 * X j ^ 3 := by
    rcases j with ⟨_ | _ | _ | j, hj'⟩
    · simp [fermatQuartic, map_add, Derivation.leibniz_pow, pderiv_X]
    · simp [fermatQuartic, map_add, Derivation.leibniz_pow, pderiv_X]
    · simp [fermatQuartic, map_add, Derivation.leibniz_pow, pderiv_X]
    · omega
  rw [hpd, qValue, map_mul, map_ofNat, map_pow, map_X, map_mul, map_ofNat,
    map_pow, eval_X] at hj
  have h4 : (4 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hpow : u j ^ 3 = 0 := (mul_eq_zero.mp hj).resolve_left h4
  by_contra hne
  exact pow_ne_zero 3 hne hpow

/-! ## Elementary proof that `X₀⁴ + X₁⁴ + X₂⁴` has no `ℚ`-split bitangent line -/

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hmul : ((q * (q.den : ℚ)) ^ 2 : ℚ) = ((2 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [mul_pow, hq]
  rw [Rat.mul_den_eq_num] at hmul
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hdvd_num2 : (2 : ℤ) ∣ q.num ^ 2 := ⟨(q.den : ℤ) ^ 2, hint⟩
  have hdvd_num : (2 : ℤ) ∣ q.num := Int.prime_two.dvd_of_dvd_pow hdvd_num2
  have ⟨k, hk⟩ := hdvd_num
  have hden2 : (q.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hint
    linarith
  have hdvd_den : (2 : ℤ) ∣ (q.den : ℤ) :=
    Int.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden2⟩
  have hnat_num : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp hdvd_num
  have hnat_den : 2 ∣ q.den := Int.ofNat_dvd.mp hdvd_den
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnat_num hnat_den
  rw [q.reduced] at hgcd
  omega

private lemma no_rat_quartic_square (a b q₀ q₁ q₂ : ℚ)
    (h : ∀ τ : ℚ, 1 + τ ^ 4 + (a + b * τ) ^ 4 = (q₀ + q₁ * τ + q₂ * τ ^ 2) ^ 2) :
    False := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  have e₀ : 1 + a ^ 4 = q₀ ^ 2 := by linear_combination h0
  have e₁ : 4 * a ^ 3 * b = 2 * q₀ * q₁ := by
    linear_combination (8 * (h1 - hm1) - (h2 - hm2)) / 12
  have e₃ : 4 * a * b ^ 3 = 2 * q₁ * q₂ := by
    linear_combination ((h2 - hm2) - 2 * (h1 - hm1)) / 12
  have e₂ : 6 * a ^ 2 * b ^ 2 = q₁ ^ 2 + 2 * q₀ * q₂ := by
    linear_combination (16 * (h1 + hm1 - 2 * h0) - (h2 + hm2 - 2 * h0)) / 24
  have e₄ : 1 + b ^ 4 = q₂ ^ 2 := by
    linear_combination ((h2 + hm2 - 2 * h0) - 4 * (h1 + hm1 - 2 * h0)) / 24
  have hq0_pos : 0 < q₀ ^ 2 := by
    rw [← e₀]
    have : 0 ≤ (a ^ 2) ^ 2 := sq_nonneg (a ^ 2)
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    linarith
  have hq2_pos : 0 < q₂ ^ 2 := by
    rw [← e₄]
    have : 0 ≤ (b ^ 2) ^ 2 := sq_nonneg (b ^ 2)
    have hb4 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    linarith
  have hq0_ne : q₀ ≠ 0 := fun hz => by rw [hz] at hq0_pos; norm_num at hq0_pos
  have hq2_ne : q₂ ≠ 0 := fun hz => by rw [hz] at hq2_pos; norm_num at hq2_pos
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at e₁ e₂
    have hq1_0 : q₁ = 0 := by
      have h201 : 2 * q₀ * q₁ = 0 := by linear_combination -e₁
      exact (mul_eq_zero.mp h201).resolve_left (mul_ne_zero two_ne_zero hq0_ne)
    rw [hq1_0] at e₂
    have h202 : 2 * q₀ * q₂ = 0 := by linear_combination -e₂
    exact mul_ne_zero (mul_ne_zero two_ne_zero hq0_ne) hq2_ne h202
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0] at e₃ e₂
    have hq1_0 : q₁ = 0 := by
      have h212 : 2 * q₁ * q₂ = 0 := by linear_combination -e₃
      have h21 : 2 * q₁ = 0 := (mul_eq_zero.mp h212).resolve_right hq2_ne
      exact (mul_eq_zero.mp h21).resolve_left two_ne_zero
    rw [hq1_0] at e₂
    have h202 : 2 * q₀ * q₂ = 0 := by linear_combination -e₂
    exact mul_ne_zero (mul_ne_zero two_ne_zero hq0_ne) hq2_ne h202
  have hcross : 4 * a * b * (a ^ 2 * q₂ - b ^ 2 * q₀) = 0 := by
    linear_combination q₂ * e₁ - q₀ * e₃
  have hab_rel : a ^ 2 * q₂ = b ^ 2 * q₀ := by
    have h4ab : 4 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hb_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left h4ab)
  have ha4_eq_b4 : a ^ 4 = b ^ 4 := by
    linear_combination a ^ 4 * e₄ - b ^ 4 * e₀ + (a ^ 2 * q₂ + b ^ 2 * q₀) * hab_rel
  have ha2_eq_b2 : a ^ 2 = b ^ 2 := by
    have hfac : (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) = 0 := by
      linear_combination ha4_eq_b4
    have hpos_sum : 0 < a ^ 2 + b ^ 2 := add_pos (sq_pos_of_ne_zero ha_ne) (sq_pos_of_ne_zero hb_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_sum.ne')
  have hq2_eq_q0 : q₂ = q₀ := by
    have hab' : b ^ 2 * q₂ = b ^ 2 * q₀ := by
      linear_combination hab_rel - q₂ * ha2_eq_b2
    exact mul_left_cancel₀ (sq_pos_of_ne_zero hb_ne).ne' hab'
  have hq1_sq : q₁ ^ 2 * q₂ ^ 2 = 4 * b ^ 8 := by
    linear_combination -((4 * a * b ^ 3 + 2 * q₁ * q₂) / 4) * e₃ + 4 * b ^ 6 * ha2_eq_b2
  have he2_b : 6 * b ^ 4 * q₂ ^ 2 = q₁ ^ 2 * q₂ ^ 2 + 2 * q₂ ^ 4 := by
    linear_combination q₂ ^ 2 * e₂ - 6 * b ^ 2 * q₂ ^ 2 * ha2_eq_b2 - 2 * q₂ ^ 3 * hq2_eq_q0
  have hb4_eq1 : b ^ 4 = 1 := by
    linear_combination (he2_b + hq1_sq + 2 * (2 * b ^ 4 - 1 - q₂ ^ 2) * e₄) / 2
  have hq2_two : q₂ ^ 2 = 2 := by linear_combination -e₄ + hb4_eq1
  exact rat_sq_ne_two q₂ hq2_two

theorem fermatQuartic_offExceptional_proof {x : Point} (hx : x ≠ 0)
    (hs : OnDP2 fermatQuartic x) :
    OffExceptional fermatQuartic x := by
  intro v ⟨Q, hQ⟩
  by_contra hnot
  let u : Fin 3 → ℚ := fun i => (x (baseIdx i) : ℚ)
  have hu_ne : ∃ i : Fin 3, u i ≠ 0 := by
    obtain ⟨i, hi⟩ := baseVec_ne_zero fermatQuartic_homogeneous hx hs
    exact ⟨i, Int.cast_ne_zero.mpr hi⟩
  have hu012 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    obtain ⟨⟨_ | _ | _ | i, hi⟩, hui⟩ := hu_ne
    · exact .inl hui
    · exact .inr (.inl hui)
    · exact .inr (.inr hui)
    · omega
  have hminor_ex : u 0 * v 1 - u 1 * v 0 ≠ 0 ∨
      u 0 * v 2 - u 2 * v 0 ≠ 0 ∨ u 1 * v 2 - u 2 * v 1 ≠ 0 := by
    by_contra! hall0
    have collin (i : Fin 3) (hui : u i ≠ 0) : False := by
      apply hnot
      refine ⟨v i / u i, fun j => ?_⟩
      change v j = v i / u i * u j
      rw [div_mul_eq_mul_div, eq_div_iff hui]
      rcases j with ⟨_ | _ | _ | j, hj⟩
      · change v 0 * u i = v i * u 0
        rcases i with ⟨_ | _ | _ | i, hi⟩
        · change v 0 * u 0 = v 0 * u 0; ring
        · change v 0 * u 1 = v 1 * u 0; linarith [hall0.1]
        · change v 0 * u 2 = v 2 * u 0; linarith [hall0.2.1]
        · omega
      · change v 1 * u i = v i * u 1
        rcases i with ⟨_ | _ | _ | i, hi⟩
        · change v 1 * u 0 = v 0 * u 1; linarith [hall0.1]
        · change v 1 * u 1 = v 1 * u 1; ring
        · change v 1 * u 2 = v 2 * u 1; linarith [hall0.2.2]
        · omega
      · change v 2 * u i = v i * u 2
        rcases i with ⟨_ | _ | _ | i, hi⟩
        · change v 2 * u 0 = v 0 * u 2; linarith [hall0.2.1]
        · change v 2 * u 1 = v 1 * u 2; linarith [hall0.2.2]
        · change v 2 * u 2 = v 2 * u 2; ring
        · omega
      · omega
    rcases hu012 with hu0 | hu1 | hu2
    · exact collin 0 hu0
    · exact collin 1 hu1
    · exact collin 2 hu2
  have hQ_eval_sum (t : ℚ) :
      (u 0 + t * v 0) ^ 4 + (u 1 + t * v 1) ^ 4 + (u 2 + t * v 2) ^ 4 = (Q.eval t) ^ 2 := by
    have h1 := hQ t
    simpa [fermatQuartic, qValue, u] using h1
  have hQ_ne : Q ≠ 0 := by
    intro hQz
    have h0 := hQ_eval_sum 0
    rw [hQz, Polynomial.eval_zero] at h0
    have h0' : u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4 = 0 := by linear_combination h0
    have hpos (j : Fin 3) (huj : u j ≠ 0) : 0 < (u j) ^ 4 := by
      have : (u j) ^ 4 = ((u j) ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero (pow_ne_zero 2 huj)
    have hnn (j : Fin 3) : 0 ≤ (u j) ^ 4 := by
      have : (u j) ^ 4 = ((u j) ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    rcases hu012 with hu0 | hu1 | hu2
    · linarith [h0', hpos 0 hu0, hnn 1, hnn 2]
    · linarith [h0', hnn 0, hpos 1 hu1, hnn 2]
    · linarith [h0', hnn 0, hnn 1, hpos 2 hu2]
  have hQ_deg : Q.natDegree ≤ 2 := by
    let Lpoly : Polynomial ℚ :=
      ∑ i : Fin 3, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) ^ 4
    have hL_eq : Lpoly = Q ^ 2 := by
      apply Polynomial.funext
      intro t
      simpa [Lpoly, Fin.sum_univ_three, mul_comm t] using hQ_eval_sum t
    have hL_deg : Lpoly.natDegree ≤ 4 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine Polynomial.natDegree_pow_le.trans ?_
      have hd1 : (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_mul_le.trans (by simp)))
      omega
    rw [hL_eq, Polynomial.natDegree_pow] at hL_deg
    omega
  have hQ_quad (t : ℚ) :
      Q.eval t = Q.coeff 0 + Q.coeff 1 * t + Q.coeff 2 * t ^ 2 := by
    rw [Polynomial.eval_eq_sum_range' (n := 3) (Nat.lt_succ_of_le hQ_deg)]
    simp [Finset.sum_range_succ]
  have perm_kill (σ : Perm3) (hδ : u (σ 0) * v (σ 1) - u (σ 1) * v (σ 0) ≠ 0) : False := by
    let u' : Fin 3 → ℚ := u ∘ σ
    let v' : Fin 3 → ℚ := v ∘ σ
    let δ : ℚ := u' 0 * v' 1 - u' 1 * v' 0
    have hδ' : δ ≠ 0 := hδ
    have hsum' (t : ℚ) :
        (u' 0 + t * v' 0) ^ 4 + (u' 1 + t * v' 1) ^ 4 + (u' 2 + t * v' 2) ^ 4 =
          (Q.eval t) ^ 2 := by
      have hperm_sum : ∑ i : Fin 3, (u' i + t * v' i) ^ 4 =
          ∑ i : Fin 3, (u i + t * v i) ^ 4 :=
        Fintype.sum_equiv σ (fun i => (u' i + t * v' i) ^ 4)
          (fun i => (u i + t * v i) ^ 4) (fun _ => rfl)
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hperm_sum
      exact hperm_sum.trans (hQ_eval_sum t)
    let s₀ : ℚ := v' 1 / δ
    let t₀ : ℚ := -u' 1 / δ
    let s₁ : ℚ := -v' 0 / δ
    let t₁ : ℚ := u' 0 / δ
    let a : ℚ := s₀ * u' 2 + t₀ * v' 2
    let b : ℚ := s₁ * u' 2 + t₁ * v' 2
    let c₀ := Q.coeff 0
    let c₁ := Q.coeff 1
    let c₂ := Q.coeff 2
    let Slin : Polynomial ℚ := Polynomial.C s₀ + Polynomial.C s₁ * Polynomial.X
    let Tlin : Polynomial ℚ := Polynomial.C t₀ + Polynomial.C t₁ * Polynomial.X
    let Rpoly : Polynomial ℚ :=
      Polynomial.C c₀ * Slin ^ 2 + Polynomial.C c₁ * Slin * Tlin + Polynomial.C c₂ * Tlin ^ 2
    have hS_deg : Slin.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp)))
    have hT_deg : Tlin.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp)))
    have hR_deg : Rpoly.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact Polynomial.natDegree_pow_le.trans (by omega)
        · refine Polynomial.natDegree_mul_le.trans ?_
          have h1 : (Polynomial.C c₁ * Slin).natDegree ≤ 1 :=
            Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add]; exact hS_deg)
          omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_pow_le.trans (by omega)
    have hS_ne : Slin ≠ 0 := by
      intro hSz
      have hs₀_0 : s₀ = 0 := by simpa [Slin] using congrArg (fun P => P.coeff 0) hSz
      have hs₁_0 : s₁ = 0 := by simpa [Slin] using congrArg (fun P => P.coeff 1) hSz
      have hv1_0 : v' 1 = 0 := by dsimp [s₀] at hs₀_0; exact (div_eq_zero_iff.mp hs₀_0).resolve_right hδ'
      have hv0_0 : v' 0 = 0 := by
        dsimp [s₁] at hs₁_0
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp hs₁_0).resolve_right hδ')
      apply hδ'
      dsimp [δ]
      rw [hv0_0, hv1_0]
      ring
    let Dpoly : Polynomial ℚ :=
      (1 + Polynomial.X ^ 4 + (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ 4) - Rpoly ^ 2
    have hD_deg : Dpoly.natDegree ≤ 4 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · simp
        · refine Polynomial.natDegree_pow_le.trans ?_
          have hab : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              (Polynomial.natDegree_mul_le.trans (by simp)))
          omega
      · exact Polynomial.natDegree_pow_le.trans (by omega)
    have hD_zero_away (τ : ℚ) (hSτ : Slin.eval τ ≠ 0) : Dpoly.eval τ = 0 := by
      let σv := s₀ + s₁ * τ
      have hσv : σv ≠ 0 := by simpa [Slin, σv] using hSτ
      let tv := (t₀ + t₁ * τ) / σv
      have htv : σv * tv = t₀ + t₁ * τ := mul_div_cancel₀ _ hσv
      have hlin (x₀ y₀ : ℚ) : σv * (x₀ + tv * y₀) = (s₀ + s₁ * τ) * x₀ + (t₀ + t₁ * τ) * y₀ := by
        calc
          σv * (x₀ + tv * y₀) = σv * x₀ + (σv * tv) * y₀ := by ring
          _ = (s₀ + s₁ * τ) * x₀ + (t₀ + t₁ * τ) * y₀ := by rw [htv]
      have he0 : σv * (u' 0 + tv * v' 0) = 1 := by
        rw [hlin]
        dsimp [s₀, t₀, s₁, t₁]
        simp only [div_eq_mul_inv]
        calc
          (v' 1 * δ⁻¹ + -v' 0 * δ⁻¹ * τ) * u' 0 +
              (-u' 1 * δ⁻¹ + u' 0 * δ⁻¹ * τ) * v' 0
              = (u' 0 * v' 1 - u' 1 * v' 0) * δ⁻¹ := by ring
          _ = δ * δ⁻¹ := rfl
          _ = 1 := mul_inv_cancel₀ hδ'
      have he1 : σv * (u' 1 + tv * v' 1) = τ := by
        rw [hlin]
        dsimp [s₀, t₀, s₁, t₁]
        simp only [div_eq_mul_inv]
        calc
          (v' 1 * δ⁻¹ + -v' 0 * δ⁻¹ * τ) * u' 1 +
              (-u' 1 * δ⁻¹ + u' 0 * δ⁻¹ * τ) * v' 1
              = τ * ((u' 0 * v' 1 - u' 1 * v' 0) * δ⁻¹) := by ring
          _ = τ * (δ * δ⁻¹) := rfl
          _ = τ := by rw [mul_inv_cancel₀ hδ', mul_one]
      have he2 : σv * (u' 2 + tv * v' 2) = a + b * τ := by
        rw [hlin]
        dsimp [a, b]
        ring
      have hRτ : Rpoly.eval τ = σv ^ 2 * Q.eval tv := by
        rw [hQ_quad tv]
        dsimp [Rpoly, Slin, Tlin, c₀, c₁, c₂]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        calc
          Q.coeff 0 * (s₀ + s₁ * τ) ^ 2 + Q.coeff 1 * (s₀ + s₁ * τ) * (t₀ + t₁ * τ) +
              Q.coeff 2 * (t₀ + t₁ * τ) ^ 2
              = Q.coeff 0 * σv ^ 2 + Q.coeff 1 * σv * (σv * tv) +
                  Q.coeff 2 * (σv * tv) ^ 2 := by rw [htv]
          _ = σv ^ 2 * (Q.coeff 0 + Q.coeff 1 * tv + Q.coeff 2 * tv ^ 2) := by ring
      have hmain : 1 + τ ^ 4 + (a + b * τ) ^ 4 = (Rpoly.eval τ) ^ 2 := by
        calc
          1 + τ ^ 4 + (a + b * τ) ^ 4
              = 1 ^ 4 + τ ^ 4 + (a + b * τ) ^ 4 := by ring
          _ = (σv * (u' 0 + tv * v' 0)) ^ 4 + (σv * (u' 1 + tv * v' 1)) ^ 4 +
                (σv * (u' 2 + tv * v' 2)) ^ 4 := by rw [he0, he1, he2]
          _ = σv ^ 4 * ((u' 0 + tv * v' 0) ^ 4 + (u' 1 + tv * v' 1) ^ 4 +
                (u' 2 + tv * v' 2) ^ 4) := by ring
          _ = σv ^ 4 * (Q.eval tv) ^ 2 := by rw [hsum' tv]
          _ = (σv ^ 2 * Q.eval tv) ^ 2 := by ring
          _ = (Rpoly.eval τ) ^ 2 := by rw [hRτ]
      simp only [Dpoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linarith
    have hD_zero : Dpoly = 0 := by
      by_contra hD_ne
      let grid6 : Finset ℚ := {0, 1, 2, 3, 4, 5}
      have hgrid6 : #grid6 = 6 := by decide
      let good6 := grid6.filter fun τ => Slin.eval τ ≠ 0
      let bad6 := grid6.filter fun τ => Slin.eval τ = 0
      have hsum6 : #good6 + #bad6 = 6 := by
        simpa [good6, bad6, hgrid6] using
          (card_filter_add_card_filter_not (s := grid6) (fun τ => Slin.eval τ ≠ 0))
      have hbad_le : #bad6 ≤ 1 := by
        refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hS_deg
        have hτ' : τ ∈ grid6.filter (fun τ => Slin.eval τ = 0) := hτ
        exact (Polynomial.mem_roots hS_ne).mpr (Finset.mem_filter.mp hτ').2
      have hgood_le : #good6 ≤ 4 := by
        refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hD_deg
        have hτ' : τ ∈ grid6.filter (fun τ => Slin.eval τ ≠ 0) := hτ
        exact (Polynomial.mem_roots hD_ne).mpr (hD_zero_away τ (Finset.mem_filter.mp hτ').2)
      omega
    have hR_quad (τ : ℚ) :
        Rpoly.eval τ = Rpoly.coeff 0 + Rpoly.coeff 1 * τ + Rpoly.coeff 2 * τ ^ 2 := by
      rw [Polynomial.eval_eq_sum_range' (n := 3) (Nat.lt_succ_of_le hR_deg)]
      simp [Finset.sum_range_succ]
    refine no_rat_quartic_square a b (Rpoly.coeff 0) (Rpoly.coeff 1) (Rpoly.coeff 2) fun τ => ?_
    have hτ := congrArg (Polynomial.eval τ) hD_zero
    simp only [Dpoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero, hR_quad τ] at hτ
    linarith
  rcases hminor_ex with h01 | h02 | h12
  · exact perm_kill (Equiv.refl (Fin 3)) h01
  · exact perm_kill (Equiv.swap 1 2) (by
      have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
      rw [h0, h1]
      exact h02)
  · exact perm_kill ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) (by
      have h0 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 1 := by decide
      have h1 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 := by decide
      rw [h0, h1]
      exact h12)

/-! ## Zero-excluded-subset weighted projective bound and unrestricted integer solutions -/

/-- **Unconditional zero-excluded-subset Manin upper bound on `x₀⁴ + x₁⁴ + x₂⁴ = y²`**.

Because the smooth degree-`2` del Pezzo surface `x₀⁴ + x₁⁴ + x₂⁴ = y²` has
**no** `ℚ`-rational `(-1)`-curves, **every** finite set of weighted-projectively
distinct nonzero integral solutions with `max(|x₀|, |x₁|, |x₂|) ≤ B` has cardinality
`≤ C B^{1 + ε}` without excluding any subset of the surface. -/
theorem fermat_double_plane_upper_proof {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
      (∀ x ∈ s, x ≠ 0 ∧ BaseSmall B x ∧ OnDP2 fermatQuartic x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hc⟩ :=
    manin_degree_two_upper_proof fermatQuartic_homogeneous fermatQuartic_smooth hε
  refine ⟨C, hC, fun B hB s hsep hpts => hc B hB s hsep fun x hx => ?_⟩
  obtain ⟨hne, hsm, hsurf⟩ := hpts x hx
  exact ⟨hne, hsm, hsurf, fermatQuartic_offExceptional_proof hne hsurf⟩

/-- Weighted greatest common divisor `gcd(|x₀|, |x₁|, |x₂|)` of the weight-`1` coordinates. -/
def baseContent (x : Point) : ℕ :=
  (univ : Finset (Fin 3)).gcd fun i => (x (baseIdx i)).natAbs

/-- Weighted reduction `(x₀ / g, x₁ / g, y / g², x₂ / g)` in `ℙ(1, 1, 1, 2)`. -/
def wReduce (g : ℕ) (x : Point) : Point :=
  ![x 0 / (g : ℤ), x 1 / (g : ℤ), x 2 / ((g : ℤ) ^ 2), x 3 / (g : ℤ)]

/-- Weighted `(-1)`-scaling `(x₀, x₁, y, x₂) ↦ (-x₀, -x₁, y, -x₂)` in `ℙ(1, 1, 1, 2)`. -/
private def wNeg (x : Point) : Point :=
  ![-x 0, -x 1, x 2, -x 3]

/-- Canonical sign orientation on nonzero base triples `(x₀, x₁, x₂)`: the first nonzero
weight-`1` coordinate is positive. -/
private def CanonicalBaseSign (x : Point) : Prop :=
  0 < x 0 ∨ (x 0 = 0 ∧ 0 < x 1) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ 0 < x 3)

private lemma exists_base_ne_zero {x : Point}
    (hne : x ≠ 0) (hsurf : OnDP2 fermatQuartic x) :
    ∃ i : Fin 3, x (baseIdx i) ≠ 0 := by
  by_contra! hzero
  apply hne
  have h0 : x 0 = 0 := hzero 0
  have h1 : x 1 = 0 := hzero 1
  have h3 : x 3 = 0 := hzero 2
  have hy := (onDP2_fermatQuartic_iff x).mp hsurf
  rw [h0, h1, h3] at hy
  have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  ext j
  fin_cases j <;> assumption

private lemma baseContent_bounds {x : Point} {B : ℕ}
    (hne : x ≠ 0) (hsurf : OnDP2 fermatQuartic x) (hb : BaseSmall B x) :
    0 < baseContent x ∧ baseContent x ≤ B := by
  obtain ⟨i, hi⟩ := exists_base_ne_zero hne hsurf
  have hp := Int.natAbs_pos.mpr hi
  have hd : baseContent x ∣ (x (baseIdx i)).natAbs := gcd_dvd (mem_univ i)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans (hb i)⟩

private lemma baseIdx_zero : baseIdx 0 = 0 := rfl
private lemma baseIdx_one : baseIdx 1 = 1 := rfl
private lemma baseIdx_two : baseIdx 2 = 3 := rfl

private lemma baseContent_sq_dvd_y {x : Point} {g : ℕ}
    (hsurf : OnDP2 fermatQuartic x) (hg : baseContent x = g) :
    ((g : ℤ) ^ 2) ∣ x 2 := by
  have hd_base (i : Fin 3) : (g : ℤ) ∣ x (baseIdx i) := by
    rw [Int.natCast_dvd, ← hg]
    exact gcd_dvd (mem_univ i)
  obtain ⟨a₀, ha₀⟩ := hd_base 0
  obtain ⟨a₁, ha₁⟩ := hd_base 1
  obtain ⟨a₂, ha₂⟩ := hd_base 2
  rw [baseIdx_zero] at ha₀
  rw [baseIdx_one] at ha₁
  rw [baseIdx_two] at ha₂
  have hy := (onDP2_fermatQuartic_iff x).mp hsurf
  have hd4 : ((g ^ 2) ^ 2 : ℕ) ∣ (x 2).natAbs ^ 2 := by
    have hint : ((g : ℤ) ^ 4) ∣ (x 2) ^ 2 := by
      refine ⟨a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4, ?_⟩
      rw [hy, ha₀, ha₁, ha₂]
      ring
    have hnat := Int.natAbs_dvd_natAbs.mpr hint
    simpa [Int.natAbs_pow, show (2 * 2 : ℕ) = 4 by decide, ← pow_mul] using hnat
  have hd2 : g ^ 2 ∣ (x 2).natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd4
  have hcast : ((g ^ 2 : ℕ) : ℤ) ∣ x 2 := Int.natCast_dvd.mpr hd2
  simpa using hcast

private lemma wUndo_base {x : Point} {g : ℕ} (hg : baseContent x = g) (i : Fin 3) :
    (g : ℤ) * wReduce g x (baseIdx i) = x (baseIdx i) := by
  have hd : (g : ℤ) ∣ x (baseIdx i) := by
    rw [Int.natCast_dvd, ← hg]
    exact gcd_dvd (mem_univ i)
  fin_cases i <;> exact Int.mul_ediv_cancel' hd

private lemma wUndo_zero {x : Point} {g : ℕ} (hg : baseContent x = g) :
    (g : ℤ) * wReduce g x 0 = x 0 :=
  wUndo_base hg 0

private lemma wUndo_one {x : Point} {g : ℕ} (hg : baseContent x = g) :
    (g : ℤ) * wReduce g x 1 = x 1 :=
  wUndo_base hg 1

private lemma wUndo_three {x : Point} {g : ℕ} (hg : baseContent x = g) :
    (g : ℤ) * wReduce g x 3 = x 3 :=
  wUndo_base hg 2

private lemma wUndo_two {x : Point} {g : ℕ}
    (hsurf : OnDP2 fermatQuartic x) (hg : baseContent x = g) :
    (g : ℤ) ^ 2 * wReduce g x 2 = x 2 :=
  Int.mul_ediv_cancel' (baseContent_sq_dvd_y hsurf hg)

private lemma wReduced_small {x : Point} {g B : ℕ}
    (hg : baseContent x = g) (hp : 0 < g) (hb : BaseSmall B x) :
    BaseSmall (B / g) (wReduce g x) := by
  intro i
  have hh := hb i
  rw [← wUndo_base hg i, Int.natAbs_mul, Int.natAbs_natCast] at hh
  exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])

private lemma wReduced_onDP2 {x : Point} {g : ℕ}
    (hsurf : OnDP2 fermatQuartic x) (hg : baseContent x = g) (hp : 0 < g) :
    OnDP2 fermatQuartic (wReduce g x) := by
  have hundo2 := wUndo_two hsurf hg
  rw [onDP2_fermatQuartic_iff] at hsurf ⊢
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  apply mul_left_cancel₀ (pow_ne_zero 4 hgz)
  calc
    (g : ℤ) ^ 4 * wReduce g x 2 ^ 2
        = ((g : ℤ) ^ 2 * wReduce g x 2) ^ 2 := by ring
    _ = x 2 ^ 2 := by rw [hundo2]
    _ = x 0 ^ 4 + x 1 ^ 4 + x 3 ^ 4 := hsurf
    _ = ((g : ℤ) * wReduce g x 0) ^ 4 +
          ((g : ℤ) * wReduce g x 1) ^ 4 +
          ((g : ℤ) * wReduce g x 3) ^ 4 := by
          rw [wUndo_zero hg, wUndo_one hg, wUndo_three hg]
    _ = (g : ℤ) ^ 4 * (wReduce g x 0 ^ 4 + wReduce g x 1 ^ 4 + wReduce g x 3 ^ 4) := by ring

private lemma wReduced_ne_zero {x : Point} {g : ℕ}
    (hne : x ≠ 0) (hsurf : OnDP2 fermatQuartic x) (hg : baseContent x = g) :
    wReduce g x ≠ 0 := by
  intro hr
  obtain ⟨i, hi⟩ := exists_base_ne_zero hne hsurf
  apply hi
  rw [← wUndo_base hg i, hr]
  simp

private lemma scale_eq_one_of_pos {a b : ℤ} {c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (habs : a.natAbs = b.natAbs)
    (hc : (a : ℚ) = c * b) : c = 1 := by
  have hab : a = b := by
    have hn := congrArg (Nat.cast : ℕ → ℤ) habs
    simpa [abs_of_pos ha, abs_of_pos hb] using hn
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hab] at hc
  exact (mul_right_cancel₀ hb0 (by linarith)).symm

private lemma same_weighted_ray {x y : Point}
    (hcx : CanonicalBaseSign x) (hcy : CanonicalBaseSign y)
    (hh : baseContent x = baseContent y) (hp : 0 < baseContent y)
    (hr : ∃ c : ℚ, c ≠ 0 ∧ (∀ i : Fin 3, (x (baseIdx i) : ℚ) = c * y (baseIdx i)) ∧
      (x 2 : ℚ) = c ^ 2 * y 2) :
    x = y := by
  obtain ⟨c, _, hbase, hy_eq⟩ := hr
  have hnat (k : Fin 3) : (x (baseIdx k)).natAbs = (y (baseIdx k)).natAbs := by
    have he (j : Fin 3) :
        x (baseIdx k) * y (baseIdx j) = y (baseIdx k) * x (baseIdx j) := by
      suffices ((x (baseIdx k) : ℚ) * y (baseIdx j)) =
          ((y (baseIdx k) : ℚ) * x (baseIdx j)) by
        exact_mod_cast this
      rw [hbase k, hbase j]
      ring
    have ha : (x (baseIdx k)).natAbs * baseContent y =
        (y (baseIdx k)).natAbs * baseContent x := by
      simpa only [baseContent, Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq] using
        gcd_congr (s₁ := univ) (s₂ := univ)
          (f := fun i : Fin 3 => (x (baseIdx k) * y (baseIdx i)).natAbs)
          (g := fun i : Fin 3 => (y (baseIdx k) * x (baseIdx i)).natAbs)
          rfl (fun i _ => congrArg Int.natAbs (he i))
    rw [hh] at ha
    exact mul_right_cancel₀ hp.ne' ha
  have hc1 : c = 1 := by
    rcases hcx with hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1, hx3⟩
    · have hy0_ne : y 0 ≠ 0 := by
        have h0 : (y 0).natAbs = (x 0).natAbs := (hnat 0).symm
        exact Int.natAbs_pos.mp (h0 ▸ Int.natAbs_pos.mpr hx0.ne')
      have hy0 : 0 < y 0 := by
        rcases hcy with hy0 | ⟨hy0, _⟩ | ⟨hy0, _, _⟩
        · exact hy0
        · exact False.elim (hy0_ne hy0)
        · exact False.elim (hy0_ne hy0)
      exact scale_eq_one_of_pos hx0 hy0 (hnat 0) (hbase 0)
    · have hy0 : y 0 = 0 := by
        have h0 : (y 0).natAbs = (x 0).natAbs := (hnat 0).symm
        exact Int.natAbs_eq_zero.mp (by rwa [hx0, Int.natAbs_zero] at h0)
      have hy1_ne : y 1 ≠ 0 := by
        have h1 : (y 1).natAbs = (x 1).natAbs := (hnat 1).symm
        exact Int.natAbs_pos.mp (h1 ▸ Int.natAbs_pos.mpr hx1.ne')
      have hy1 : 0 < y 1 := by
        rcases hcy with hy0' | ⟨_, hy1⟩ | ⟨_, hy1, _⟩
        · exact False.elim (hy0'.ne' hy0)
        · exact hy1
        · exact False.elim (hy1_ne hy1)
      exact scale_eq_one_of_pos hx1 hy1 (hnat 1) (hbase 1)
    · have hy0 : y 0 = 0 := by
        have h0 : (y 0).natAbs = (x 0).natAbs := (hnat 0).symm
        exact Int.natAbs_eq_zero.mp (by rwa [hx0, Int.natAbs_zero] at h0)
      have hy1 : y 1 = 0 := by
        have h1 : (y 1).natAbs = (x 1).natAbs := (hnat 1).symm
        exact Int.natAbs_eq_zero.mp (by rwa [hx1, Int.natAbs_zero] at h1)
      have hy3 : 0 < y 3 := by
        rcases hcy with hy0' | ⟨_, hy1'⟩ | ⟨_, _, hy3⟩
        · exact False.elim (hy0'.ne' hy0)
        · exact False.elim (hy1'.ne' hy1)
        · exact hy3
      exact scale_eq_one_of_pos hx3 hy3 (hnat 2) (hbase 2)
  ext j
  fin_cases j
  · have h0 := hbase 0; rw [hc1, one_mul] at h0; exact_mod_cast h0
  · have h1 := hbase 1; rw [hc1, one_mul] at h1; exact_mod_cast h1
  · rw [hc1, one_pow, one_mul] at hy_eq; exact_mod_cast hy_eq
  · have h2 := hbase 2; rw [hc1, one_mul] at h2; exact_mod_cast h2

private lemma weightedSeparated_wReduced {s : Finset Point} {g : ℕ}
    (hc : ∀ x ∈ s, CanonicalBaseSign x)
    (hs : ∀ x ∈ s, OnDP2 fermatQuartic x) (hg : 0 < g)
    (hd : ∀ x ∈ s, baseContent x = g) :
    WeightedSeparated (s.image (wReduce g)) := by
  intro u hu v hv ⟨c, hc0, hbase, hy⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hv
  apply congrArg (wReduce g)
  refine same_weighted_ray (hc x hx) (hc y hy') ((hd x hx).trans (hd y hy').symm)
    (by rwa [hd y hy']) ⟨c, hc0, fun i => ?_, ?_⟩
  · rw [← wUndo_base (hd x hx) i, ← wUndo_base (hd y hy') i,
      Int.cast_mul, Int.cast_mul, hbase i]
    ring
  · rw [← wUndo_two (hs x hx) (hd x hx), ← wUndo_two (hs y hy') (hd y hy'),
      Int.cast_mul, Int.cast_mul, hy]
    ring

private lemma wScale_card {s : Finset Point} {g : ℕ}
    (hs : ∀ x ∈ s, OnDP2 fermatQuartic x) (hd : ∀ x ∈ s, baseContent x = g) :
    #(s.image (wReduce g)) = #s := by
  apply card_image_iff.mpr
  intro x hx y hy he
  ext ⟨_ | _ | _ | _ | j, hj⟩
  · change x 0 = y 0; rw [← wUndo_zero (hd x hx), ← wUndo_zero (hd y hy), he]
  · change x 1 = y 1; rw [← wUndo_one (hd x hx), ← wUndo_one (hd y hy), he]
  · change x 2 = y 2; rw [← wUndo_two (hs x hx) (hd x hx), ← wUndo_two (hs y hy) (hd y hy), he]
  · change x 3 = y 3; rw [← wUndo_three (hd x hx), ← wUndo_three (hd y hy), he]
  · omega

private lemma card_canonical_fermat_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point,
      (∀ x ∈ s, x ≠ 0 ∧ CanonicalBaseSign x ∧ OnDP2 fermatQuartic x ∧ BaseSmall B x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨A, hA, h⟩ := fermat_double_plane_upper_proof hε
  let f (g : ℕ) : ℝ := ((g : ℝ) ^ (1 + ε))⁻¹
  have hf : Summable f := summable_nat_rpow_inv.mpr (by linarith)
  have hn (g : ℕ) : 0 ≤ f g := by unfold f; positivity
  have ht : 0 < ∑' g, f g := lt_of_lt_of_le (by simp [f] : 0 < f 1)
    (hf.le_tsum 1 fun i _ => hn i)
  refine ⟨A * ∑' g, f g, mul_pos hA ht, ?_⟩
  intro B _ s hs
  have hm : Set.MapsTo baseContent (↑s) (↑(Icc 1 B)) := fun x hx =>
    mem_Icc.mpr (baseContent_bounds (hs x hx).1 (hs x hx).2.2.1 (hs x hx).2.2.2)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (Icc 1 B) (fun g _ => hn g))
    (by positivity : 0 ≤ A * (B : ℝ) ^ (1 + ε)))
  rw [mul_sum]
  refine sum_le_sum fun g hg => ?_
  let t := s.filter fun x => baseContent x = g
  have hp : 0 < g := (mem_Icc.mp hg).1
  have hd (x : Point) (hx : x ∈ t) := (mem_filter.mp hx).2
  have hh (x : Point) (hx : x ∈ t) := hs x (mem_filter.mp hx).1
  have hi := weightedSeparated_wReduced (s := t)
    (fun x hx => (hh x hx).2.1) (fun x hx => (hh x hx).2.2.1) hp hd
  have hu : ∀ x ∈ t.image (wReduce g),
      x ≠ 0 ∧ BaseSmall (B / g) x ∧ OnDP2 fermatQuartic x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨wReduced_ne_zero (hh y hy).1 (hh y hy).2.2.1 (hd y hy),
      wReduced_small (hd y hy) hp (hh y hy).2.2.2,
      wReduced_onDP2 (hh y hy).2.2.1 (hd y hy) hp⟩
  have he := h (B / g) (Nat.div_pos (mem_Icc.mp hg).2 hp) _ hi hu
  rw [wScale_card (fun x hx => (hh x hx).2.2.1) hd] at he
  refine he.trans ?_
  unfold f
  rw [mul_assoc, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le (by positivity)) hA.le

private lemma wNeg_involutive : Function.Involutive wNeg := by
  intro x
  ext j
  fin_cases j <;> simp [wNeg]

private lemma wNeg_ne_zero {x : Point} (hx : x ≠ 0) : wNeg x ≠ 0 := by
  intro h
  apply hx
  rw [← wNeg_involutive x, h]
  ext j
  fin_cases j <;> rfl

private lemma wNeg_onDP2 {x : Point} (h : OnDP2 fermatQuartic x) :
    OnDP2 fermatQuartic (wNeg x) := by
  rw [onDP2_fermatQuartic_iff] at h ⊢
  dsimp [wNeg]
  linear_combination h

private lemma wNeg_small {B : ℕ} {x : Point} (h : BaseSmall B x) :
    BaseSmall B (wNeg x) := by
  intro i
  fin_cases i
  · simpa [wNeg, baseIdx_zero] using h 0
  · simpa [wNeg, baseIdx_one] using h 1
  · simpa [wNeg, baseIdx_two] using h 2

private lemma canonicalBaseSign_wNeg {x : Point}
    (hne : x ≠ 0) (hsurf : OnDP2 fermatQuartic x) (hnot : ¬ CanonicalBaseSign x) :
    CanonicalBaseSign (wNeg x) := by
  by_cases h0 : x 0 = 0
  · by_cases h1 : x 1 = 0
    · obtain ⟨i, hi⟩ := exists_base_ne_zero hne hsurf
      have h3 : x 3 ≠ 0 := by
        fin_cases i
        · exact False.elim (hi h0)
        · exact False.elim (hi h1)
        · exact hi
      have hx3 : x 3 < 0 := lt_of_le_of_ne (le_of_not_gt fun hp =>
        hnot (Or.inr (Or.inr ⟨h0, h1, hp⟩))) h3
      exact Or.inr (Or.inr ⟨by simp [wNeg, h0], by simp [wNeg, h1], by dsimp [wNeg]; linarith⟩)
    · have hx1 : x 1 < 0 := lt_of_le_of_ne (le_of_not_gt fun hp =>
        hnot (Or.inr (Or.inl ⟨h0, hp⟩))) h1
      exact Or.inr (Or.inl ⟨by simp [wNeg, h0], by dsimp [wNeg]; linarith⟩)
  · have hx0 : x 0 < 0 := lt_of_le_of_ne (le_of_not_gt fun hp =>
      hnot (Or.inl hp)) h0
    exact Or.inl (by dsimp [wNeg]; linarith)

/-- **Optimal upper exponent `1 + ε` for all integer solutions to `x₀⁴ + x₁⁴ + x₂⁴ = y²`**.

Every ordered integer quadruple `(x₀, x₁, x₂, y) ∈ ℤ⁴` (`x 0 = x₀, x 1 = x₁, x 3 = x₂,
x 2 = y`) satisfying `x₀⁴ + x₁⁴ + x₂⁴ = y²` and `max(|x₀|, |x₁|, |x₂|) ≤ B` is counted,
including zero coordinates, all sign choices, and arbitrary common factors. -/
theorem card_sum_three_fourth_powers_eq_square_le_proof {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point,
      (∀ x ∈ s, OnDP2 fermatQuartic x ∧ BaseSmall B x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hcanon⟩ := card_canonical_fermat_le hε
  refine ⟨2 * C₀ + 1, by positivity, fun B hB s hs => ?_⟩
  let s₀ := s.erase 0
  let spos := s₀.filter CanonicalBaseSign
  let sneg := s₀.filter fun x => ¬ CanonicalBaseSign x
  have hcard_s : #s ≤ #s₀ + 1 := by
    dsimp [s₀]
    by_cases h0 : (0 : Point) ∈ s
    · exact le_of_eq (card_erase_add_one h0).symm
    · rw [erase_eq_of_notMem h0]
      exact Nat.le_succ _
  have hcard_split : #s₀ ≤ #spos + #sneg := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le spos sneg)
    by_cases hcx : CanonicalBaseSign x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hcx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hcx⟩)
  have hpos_bound : (#spos : ℝ) ≤ C₀ * (B : ℝ) ^ (1 + ε) := by
    refine hcanon B hB spos fun x hx => ?_
    obtain ⟨hx0, hcx⟩ := mem_filter.mp hx
    obtain ⟨hne, hxs⟩ := mem_erase.mp hx0
    exact ⟨hne, hcx, (hs x hxs).1, (hs x hxs).2⟩
  have hneg_bound : (#sneg : ℝ) ≤ C₀ * (B : ℝ) ^ (1 + ε) := by
    rw [← card_image_of_injective sneg wNeg_involutive.injective]
    refine hcanon B hB (sneg.image wNeg) fun u hu => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hx0, hnot⟩ := mem_filter.mp hx
    obtain ⟨hne, hxs⟩ := mem_erase.mp hx0
    exact ⟨wNeg_ne_zero hne, canonicalBaseSign_wNeg hne (hs x hxs).1 hnot,
      wNeg_onDP2 (hs x hxs).1, wNeg_small (hs x hxs).2⟩
  have hone : (1 : ℝ) ≤ (B : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (by exact_mod_cast hB) (by positivity)
  have hnat_le : (#s : ℝ) ≤ (#spos : ℝ) + (#sneg : ℝ) + 1 := by
    exact_mod_cast (hcard_s.trans (Nat.add_le_add_right hcard_split 1))
  linarith

end TruthMines.Results.DelPezzoDegreeTwo
