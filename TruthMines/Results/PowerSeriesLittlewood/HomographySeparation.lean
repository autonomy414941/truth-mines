module

public import TruthMines.Results.PowerSeriesLittlewood.Foundations

/-!
# Characteristic-Free `PGL₂(k(X))` Homography Separation for Laurent Continued Fractions

Establishes characteristic-free `PGL₂(k(X))` non-homography (`homography_separation_of_periodic_blocks`)
between continued fractions in `k((X⁻¹))` that synchronize prefix denominator degrees `D` while
alternating long blocks of `[X, X, …]` (`Ξ₀^2 + X Ξ₀ - 1 = 0`) against `[X, X², X, X², …]`
(`Ξ₁^2 + X² Ξ₁ - X = 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PowerSeriesLittlewood

open scoped BigOperators Classical Matrix

section PrefixMobiusAndCloseness

variable {k : Type*} [Field k]

lemma prefixWord_add (b : ℕ → Polynomial k) (n m : ℕ) :
    prefixWord b (n + m) = prefixWord b n ++ prefixWord (fun i => b (n + i)) m := by
  induction m with
  | zero => simp [prefixWord]
  | succ m ih =>
    rw [Nat.add_succ, prefixWord_succ, ih, prefixWord_succ, List.append_assoc]

lemma prefixWord_congr {b₁ b₂ : ℕ → Polynomial k} {n : ℕ}
    (h : ∀ i < n, b₁ i = b₂ i) :
    prefixWord b₁ n = prefixWord b₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixWord_succ, prefixWord_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma wordNum_deg_lt_wordDen {W : List (Polynomial k)}
    (hW : ∀ a ∈ W, 1 ≤ a.natDegree) :
    wordNum W = 0 ∨ (wordNum W).natDegree < (wordDen W).natDegree := by
  have hrev : ∀ a ∈ W.reverse, 1 ≤ a.natDegree := by
    intro a ha; exact hW a (List.mem_reverse.mp ha)
  have hp := (polyWordMat_deg_props W.reverse hrev).2.2
  have h10 : polyWordMat W.reverse 0 1 = wordNum W := by
    rw [polyWordMat_reverse]; rfl
  have h00 : polyWordMat W.reverse 0 0 = wordDen W := wordDen_reverse W
  rw [h10, h00] at hp
  exact hp

lemma laurentNorm_evalPolyCF_lt_one {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) :
    laurentNorm (evalPolyCF b) < 1 := by
  have hdiff := laurentNorm_evalPolyCF_sub_convApprox hb 0
  rw [convApprox_zero, sub_zero] at hdiff
  have hden0 : wordDen (prefixWord b 0) = 1 := by simp [prefixWord, wordDen, polyWordMat]
  have hden1 : wordDen (prefixWord b 1) = b 0 := by
    simp [prefixWord, wordDen, polyWordMat, polyCFMat]
  have hb0_ne : b 0 ≠ 0 := by have := hb 0; intro h0; simp [h0] at this
  rw [hden0, hden1, map_one, laurentNorm_one, one_mul, laurentNorm_polyToLaurent hb0_ne] at hdiff
  rw [hdiff, div_lt_one (by positivity)]
  calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
    _ ≤ (2 : ℝ) ^ (b 0).natDegree := pow_le_pow_right₀ (by norm_num) (hb 0)

lemma laurentNorm_convApprox_lt_one {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (m : ℕ) :
    laurentNorm (convApprox b m) < 1 := by
  cases m with
  | zero => rw [convApprox_zero, laurentNorm_zero]; norm_num
  | succ m =>
    dsimp [convApprox]
    have hW := mem_prefixWord_deg hb (m + 1)
    have hq_ne : wordDen (prefixWord b (m + 1)) ≠ 0 := wordDen_ne_zero hW
    rw [laurentNorm_div, laurentNorm_polyToLaurent hq_ne]
    by_cases hp0 : wordNum (prefixWord b (m + 1)) = 0
    · rw [hp0, map_zero, laurentNorm_zero, zero_div]; positivity
    · rw [laurentNorm_polyToLaurent hp0, div_lt_one (by positivity)]
      have hlt := (wordNum_deg_lt_wordDen hW).resolve_left hp0
      exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt

private lemma laurentNorm_den_mobius_eq {W : List (Polynomial k)}
    (hW : ∀ a ∈ W, 1 ≤ a.natDegree) {z : LaurentSeries k} (hz : laurentNorm z < 1) :
    laurentNorm (polyToLaurent (polyWordMat W 0 0) + polyToLaurent (polyWordMat W 0 1) * z) =
      laurentNorm (polyToLaurent (wordDen W)) ∧
    polyToLaurent (polyWordMat W 0 0) + polyToLaurent (polyWordMat W 0 1) * z ≠ 0 := by
  have hQ_ne : wordDen W ≠ 0 := wordDen_ne_zero hW
  have hQ_pos : 0 < laurentNorm (polyToLaurent (wordDen W)) :=
    laurentNorm_pos_of_ne_zero ((polyToLaurent_eq_zero_iff _).not.mpr hQ_ne)
  have hlt :
      laurentNorm (polyToLaurent (polyWordMat W 0 1) * z) <
        laurentNorm (polyToLaurent (polyWordMat W 0 0)) := by
    change _ < laurentNorm (polyToLaurent (wordDen W))
    rw [laurentNorm_mul, laurentNorm_polyToLaurent hQ_ne]
    by_cases h01 : polyWordMat W 0 1 = 0
    · rw [h01, map_zero, laurentNorm_zero, zero_mul]; positivity
    · rw [laurentNorm_polyToLaurent h01]
      have hdeg_lt := ((polyWordMat_deg_props W hW).2.2).resolve_left h01
      calc (2 : ℝ) ^ (polyWordMat W 0 1).natDegree * laurentNorm z
          ≤ (2 : ℝ) ^ (polyWordMat W 0 1).natDegree * 1 :=
            mul_le_mul_of_nonneg_left hz.le (by positivity)
        _ = (2 : ℝ) ^ (polyWordMat W 0 1).natDegree := mul_one _
        _ < (2 : ℝ) ^ (wordDen W).natDegree :=
            pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hdeg_lt
  have heq : laurentNorm (polyToLaurent (polyWordMat W 0 0) +
      polyToLaurent (polyWordMat W 0 1) * z) = laurentNorm (polyToLaurent (wordDen W)) :=
    laurentNorm_add_eq_left hlt
  refine ⟨heq, ?_⟩
  intro h0
  rw [h0, laurentNorm_zero] at heq
  linarith

private lemma eq_zero_of_laurentNorm_le_two_zpow {x : LaurentSeries k}
    (h : ∀ m : ℕ, laurentNorm x ≤ 1 / (2 : ℝ) ^ m) : x = 0 := by
  by_contra hx
  have hnorm := laurentNorm_of_ne_zero hx
  let m : ℕ := x.order.natAbs + 1
  have hle := h m
  have hpow : 1 / (2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hnorm, hpow] at hle
  have hlt : (2 : ℝ) ^ (-(m : ℤ)) < (2 : ℝ) ^ (-x.order) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by dsimp [m]; omega)
  linarith

private lemma laurentNorm_evalPolyCF_sub_convApprox_le_inv_pow {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (r : ℕ) :
    laurentNorm (evalPolyCF b - convApprox b r) ≤ 1 / (2 : ℝ) ^ r := by
  rw [laurentNorm_evalPolyCF_sub_convApprox hb r]
  have h1 := wordDen_ne_zero (mem_prefixWord_deg hb r)
  have h2 := wordDen_ne_zero (mem_prefixWord_deg hb (r + 1))
  rw [laurentNorm_polyToLaurent h1, laurentNorm_polyToLaurent h2, ← pow_add]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hd1 := natDegree_wordDen_prefixWord_ge hb r
  have hd2 := natDegree_wordDen_prefixWord_ge hb (r + 1)
  omega

/-- Exact Möbius prefix-tail identity for `evalPolyCF`:
`evalPolyCF b = (P_n + P_n' τ_n) / (Q_n + Q_n' τ_n)` where `M_n = polyWordMat (prefixWord b n)`
and `τ_n = evalPolyCF (fun i => b (n + i))`. -/
theorem evalPolyCF_prefix_mobius {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    let M_n := polyWordMat (prefixWord b n)
    let τ := evalPolyCF (fun i => b (n + i))
    polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * τ ≠ 0 ∧
    evalPolyCF b =
      (polyToLaurent (M_n 1 0) + polyToLaurent (M_n 1 1) * τ) /
      (polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * τ) := by
  intro M_n τ
  let b' : ℕ → Polynomial k := fun i => b (n + i)
  have hb' : ∀ i, 1 ≤ (b' i).natDegree := fun i => hb (n + i)
  have hW : ∀ a ∈ prefixWord b n, 1 ≤ a.natDegree := mem_prefixWord_deg hb n
  have hτ_lt : laurentNorm τ < 1 := laurentNorm_evalPolyCF_lt_one hb'
  obtain ⟨hdenτ_norm, hdenτ_ne⟩ := laurentNorm_den_mobius_eq hW hτ_lt
  change polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * τ ≠ 0 at hdenτ_ne
  refine ⟨hdenτ_ne, ?_⟩
  let rhs := (polyToLaurent (M_n 1 0) + polyToLaurent (M_n 1 1) * τ) /
             (polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * τ)
  suffices hzero : evalPolyCF b - rhs = 0 from sub_eq_zero.mp hzero
  apply eq_zero_of_laurentNorm_le_two_zpow
  intro m
  have hcm_lt : laurentNorm (convApprox b' m) < 1 := laurentNorm_convApprox_lt_one hb' m
  obtain ⟨hdenc_norm, hdenc_ne⟩ := laurentNorm_den_mobius_eq hW hcm_lt
  change polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * convApprox b' m ≠ 0 at hdenc_ne
  have hconv_eq :
      convApprox b (n + m) =
        (polyToLaurent (M_n 1 0) + polyToLaurent (M_n 1 1) * convApprox b' m) /
        (polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * convApprox b' m) := by
    have hqm'_ne : polyToLaurent (wordDen (prefixWord b' m)) ≠ 0 :=
      (polyToLaurent_eq_zero_iff _).not.mpr (wordDen_ne_zero (mem_prefixWord_deg hb' m))
    have hmat : polyWordMat (prefixWord b (n + m)) = M_n * polyWordMat (prefixWord b' m) := by
      dsimp [M_n]; rw [prefixWord_add, polyWordMat_append]
    have h00 : polyToLaurent (wordDen (prefixWord b (n + m))) =
        polyToLaurent (M_n 0 0) * polyToLaurent (wordDen (prefixWord b' m)) +
        polyToLaurent (M_n 0 1) * polyToLaurent (wordNum (prefixWord b' m)) := by
      have hp : wordDen (prefixWord b (n + m)) =
          M_n 0 0 * wordDen (prefixWord b' m) + M_n 0 1 * wordNum (prefixWord b' m) := by
        change polyWordMat (prefixWord b (n + m)) 0 0 = _
        rw [hmat]; simp [wordDen, wordNum, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hp]
    have h10 : polyToLaurent (wordNum (prefixWord b (n + m))) =
        polyToLaurent (M_n 1 0) * polyToLaurent (wordDen (prefixWord b' m)) +
        polyToLaurent (M_n 1 1) * polyToLaurent (wordNum (prefixWord b' m)) := by
      have hp : wordNum (prefixWord b (n + m)) =
          M_n 1 0 * wordDen (prefixWord b' m) + M_n 1 1 * wordNum (prefixWord b' m) := by
        change polyWordMat (prefixWord b (n + m)) 1 0 = _
        rw [hmat]; simp [wordDen, wordNum, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hp]
    have hqn_m_ne : polyToLaurent (wordDen (prefixWord b (n + m))) ≠ 0 :=
      (polyToLaurent_eq_zero_iff _).not.mpr (wordDen_ne_zero (mem_prefixWord_deg hb (n + m)))
    rw [convApprox, div_eq_div_iff hqn_m_ne hdenc_ne, h00, h10]
    dsimp only [convApprox]
    have h1 : (polyToLaurent (M_n 1 0) +
        polyToLaurent (M_n 1 1) *
          (polyToLaurent (wordNum (prefixWord b' m)) /
            polyToLaurent (wordDen (prefixWord b' m)))) *
        polyToLaurent (wordDen (prefixWord b' m)) =
        polyToLaurent (M_n 1 0) * polyToLaurent (wordDen (prefixWord b' m)) +
        polyToLaurent (M_n 1 1) * polyToLaurent (wordNum (prefixWord b' m)) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hqm'_ne]
    have h2 : (polyToLaurent (M_n 0 0) +
        polyToLaurent (M_n 0 1) *
          (polyToLaurent (wordNum (prefixWord b' m)) /
            polyToLaurent (wordDen (prefixWord b' m)))) *
        polyToLaurent (wordDen (prefixWord b' m)) =
        polyToLaurent (M_n 0 0) * polyToLaurent (wordDen (prefixWord b' m)) +
        polyToLaurent (M_n 0 1) * polyToLaurent (wordNum (prefixWord b' m)) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hqm'_ne]
    linear_combination h2 * (polyToLaurent (M_n 1 0) +
      polyToLaurent (M_n 1 1) * (polyToLaurent (wordNum (prefixWord b' m)) /
        polyToLaurent (wordDen (prefixWord b' m)))) -
      h1 * (polyToLaurent (M_n 0 0) +
      polyToLaurent (M_n 0 1) * (polyToLaurent (wordNum (prefixWord b' m)) /
        polyToLaurent (wordDen (prefixWord b' m))))
  have h1_le : laurentNorm (evalPolyCF b - convApprox b (n + m)) ≤ 1 / (2 : ℝ) ^ m := by
    refine le_trans (laurentNorm_evalPolyCF_sub_convApprox_le_inv_pow hb (n + m)) ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2_le : laurentNorm (convApprox b (n + m) - rhs) ≤ 1 / (2 : ℝ) ^ m := by
    rw [hconv_eq]
    dsimp [rhs]
    rw [div_sub_div _ _ hdenc_ne hdenτ_ne]
    have hdetM := det_polyWordMat (prefixWord b n)
    rw [Matrix.det_fin_two, length_prefixWord] at hdetM
    have hmap_det := congr_arg (polyToLaurent (k := k)) hdetM
    simp only [map_sub, map_mul, map_pow, map_neg, map_one] at hmap_det
    have hnum_id :
        (polyToLaurent (M_n 1 0) + polyToLaurent (M_n 1 1) * convApprox b' m) *
          (polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * τ) -
        (polyToLaurent (M_n 0 0) + polyToLaurent (M_n 0 1) * convApprox b' m) *
          (polyToLaurent (M_n 1 0) + polyToLaurent (M_n 1 1) * τ) =
        (-1 : LaurentSeries k) ^ n * (convApprox b' m - τ) := by
      dsimp [M_n]; linear_combination hmap_det * (convApprox b' m - τ)
    rw [hnum_id, laurentNorm_div, laurentNorm_mul, laurentNorm_neg_one_pow, one_mul,
      laurentNorm_mul, hdenc_norm, hdenτ_norm]
    have hQ_ne : wordDen (prefixWord b n) ≠ 0 := wordDen_ne_zero hW
    have hQ_ge1 : (1 : ℝ) ≤ laurentNorm (polyToLaurent (wordDen (prefixWord b n))) :=
      laurentNorm_polyToLaurent_ge_one hQ_ne
    have hden_ge1 : (1 : ℝ) ≤
        laurentNorm (polyToLaurent (wordDen (prefixWord b n))) *
        laurentNorm (polyToLaurent (wordDen (prefixWord b n))) := by nlinarith
    have hdiff_τ : laurentNorm (convApprox b' m - τ) ≤ 1 / (2 : ℝ) ^ m := by
      rw [← laurentNorm_neg, neg_sub]
      exact laurentNorm_evalPolyCF_sub_convApprox_le_inv_pow hb' m
    calc laurentNorm (convApprox b' m - τ) /
          (laurentNorm (polyToLaurent (wordDen (prefixWord b n))) *
           laurentNorm (polyToLaurent (wordDen (prefixWord b n))))
        ≤ laurentNorm (convApprox b' m - τ) / 1 :=
          div_le_div_of_nonneg_left (laurentNorm_nonneg _) zero_lt_one hden_ge1
      _ = laurentNorm (convApprox b' m - τ) := div_one _
      _ ≤ 1 / (2 : ℝ) ^ m := hdiff_τ
  have hsp : evalPolyCF b - rhs =
      (evalPolyCF b - convApprox b (n + m)) + (convApprox b (n + m) - rhs) := by ring
  rw [hsp]
  exact le_trans (laurentNorm_add_le _ _) (max_le h1_le h2_le)

/-- Single-step continued-fraction unfolding `evalPolyCF b = 1 / (b₀ + evalPolyCF (b ∘ succ))`. -/
lemma evalPolyCF_cons {b : ℕ → Polynomial k} (hb : ∀ i, 1 ≤ (b i).natDegree) :
    polyToLaurent (b 0) + evalPolyCF (fun i => b (1 + i)) ≠ 0 ∧
    evalPolyCF b = 1 / (polyToLaurent (b 0) + evalPolyCF (fun i => b (1 + i))) := by
  obtain ⟨hden, heq⟩ := evalPolyCF_prefix_mobius hb 1
  have hW1 : prefixWord b 1 = [b 0] := by simp [prefixWord]
  have h00 : polyWordMat (prefixWord b 1) 0 0 = b 0 := by simp [hW1, polyWordMat, polyCFMat]
  have h01 : polyWordMat (prefixWord b 1) 0 1 = 1 := by simp [hW1, polyWordMat, polyCFMat]
  have h10 : polyWordMat (prefixWord b 1) 1 0 = 1 := by simp [hW1, polyWordMat, polyCFMat]
  have h11 : polyWordMat (prefixWord b 1) 1 1 = 0 := by simp [hW1, polyWordMat, polyCFMat]
  rw [h00, h01, map_one, one_mul] at hden
  rw [h00, h01, h10, h11, map_one, map_zero, one_mul, zero_mul, add_zero] at heq
  exact ⟨hden, heq⟩

/-- Two continued fractions sharing their first `R` partial quotients differ in ultrametric norm
by at most `2 ^ (-R)`. -/
lemma laurentNorm_evalPolyCF_sub_of_prefix_eq {b₁ b₂ : ℕ → Polynomial k}
    (hb₁ : ∀ i, 1 ≤ (b₁ i).natDegree) (hb₂ : ∀ i, 1 ≤ (b₂ i).natDegree)
    {R : ℕ} (hpre : ∀ i < R, b₁ i = b₂ i) :
    laurentNorm (evalPolyCF b₁ - evalPolyCF b₂) ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
  have hW : prefixWord b₁ R = prefixWord b₂ R := prefixWord_congr hpre
  have hc : convApprox b₁ R = convApprox b₂ R := by simp [convApprox, hW]
  have hpow : 1 / (2 : ℝ) ^ R = (2 : ℝ) ^ (-(R : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [← hpow]
  have hsp : evalPolyCF b₁ - evalPolyCF b₂ =
      (evalPolyCF b₁ - convApprox b₁ R) + -(evalPolyCF b₂ - convApprox b₂ R) := by
    rw [hc]; ring
  rw [hsp]
  refine le_trans (laurentNorm_add_le _ _)
    (max_le (laurentNorm_evalPolyCF_sub_convApprox_le_inv_pow hb₁ R) ?_)
  rw [laurentNorm_neg]
  exact laurentNorm_evalPolyCF_sub_convApprox_le_inv_pow hb₂ R

end PrefixMobiusAndCloseness

section PeriodicOrbitsAndSeparation

variable {k : Type*} [Field k]

/-- Constant-`X` periodic continued fraction `Ξ₀ = [0; X, X, X, …] ∈ k((X⁻¹))`. -/
noncomputable def xi0Seq : ℕ → Polynomial k := fun _ => Polynomial.X

/-- Period-2 continued fraction `Ξ₁ = [0; X, X², X, X², …] ∈ k((X⁻¹))`. -/
noncomputable def xi1Seq : ℕ → Polynomial k := fun i =>
  if i % 2 = 0 then Polynomial.X else Polynomial.X ^ 2

/-- Value `Ξ₀ = [0; X, X, …] ∈ k((X⁻¹))`. -/
noncomputable def xi0 (k : Type*) [Field k] : LaurentSeries k := evalPolyCF (xi0Seq (k := k))

/-- Value `Ξ₁ = [0; X, X², X, X², …] ∈ k((X⁻¹))`. -/
noncomputable def xi1 (k : Type*) [Field k] : LaurentSeries k := evalPolyCF (xi1Seq (k := k))

lemma xi0Seq_deg_pos (i : ℕ) : 1 ≤ (xi0Seq (k := k) i).natDegree := by
  simp [xi0Seq]

lemma xi1Seq_deg_pos (i : ℕ) : 1 ≤ (xi1Seq (k := k) i).natDegree := by
  dsimp [xi1Seq]
  split_ifs <;> simp

lemma xi0_quad_eq :
    (xi0 k) ^ 2 + polyToLaurent (Polynomial.X : Polynomial k) * xi0 k - 1 = 0 := by
  obtain ⟨hden, heq⟩ := evalPolyCF_cons (xi0Seq_deg_pos (k := k))
  change polyToLaurent Polynomial.X + xi0 k ≠ 0 at hden
  change xi0 k = 1 / (polyToLaurent Polynomial.X + xi0 k) at heq
  have hmul : xi0 k * (polyToLaurent Polynomial.X + xi0 k) = 1 := by
    have h1 := congr_arg (fun z => z * (polyToLaurent Polynomial.X + xi0 k)) heq
    rwa [one_div_mul_cancel hden] at h1
  linear_combination hmul

lemma xi1_quad_eq :
    (xi1 k) ^ 2 + polyToLaurent ((Polynomial.X : Polynomial k) ^ 2) * xi1 k -
      polyToLaurent (Polynomial.X : Polynomial k) = 0 := by
  have hb1 : ∀ i, 1 ≤ (xi1Seq (k := k) (1 + i)).natDegree := fun i => xi1Seq_deg_pos (1 + i)
  obtain ⟨hden1, heq1⟩ := evalPolyCF_cons (xi1Seq_deg_pos (k := k))
  obtain ⟨hden2, heq2⟩ := evalPolyCF_cons hb1
  have hshift2 : (fun i => xi1Seq (k := k) (1 + (1 + i))) = xi1Seq (k := k) := by
    ext i; dsimp [xi1Seq]
    have hmod : (1 + (1 + i)) % 2 = i % 2 := by omega
    rw [hmod]
  have hb0 : xi1Seq (k := k) 0 = Polynomial.X := by simp [xi1Seq]
  have hb01 : xi1Seq (k := k) (1 + 0) = Polynomial.X ^ 2 := by simp [xi1Seq]
  rw [hshift2, hb01] at hden2 heq2
  change polyToLaurent (Polynomial.X ^ 2) + xi1 k ≠ 0 at hden2
  rw [hb0, heq2] at hden1 heq1
  change polyToLaurent Polynomial.X + 1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k) ≠ 0 at hden1
  change xi1 k = 1 / (polyToLaurent Polynomial.X +
    1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) at heq1
  have hmul1 : xi1 k * (polyToLaurent Polynomial.X +
      1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) = 1 := by
    have h1 := congr_arg (fun z => z * (polyToLaurent Polynomial.X +
      1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k))) heq1
    rwa [one_div_mul_cancel hden1] at h1
  have hmul2 := congr_arg (fun z => z * (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) hmul1
  have hexp :
      xi1 k * (polyToLaurent Polynomial.X + 1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) *
        (polyToLaurent (Polynomial.X ^ 2) + xi1 k) =
      xi1 k * polyToLaurent Polynomial.X * (polyToLaurent (Polynomial.X ^ 2) + xi1 k) +
      xi1 k * ((1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) *
        (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) := by ring
  change xi1 k * (polyToLaurent Polynomial.X + 1 / (polyToLaurent (Polynomial.X ^ 2) + xi1 k)) *
      (polyToLaurent (Polynomial.X ^ 2) + xi1 k) =
    1 * (polyToLaurent (Polynomial.X ^ 2) + xi1 k) at hmul2
  rw [hexp, one_div_mul_cancel hden2, one_mul, mul_one] at hmul2
  simp only [map_pow] at hmul2 ⊢
  have hpoly :
      polyToLaurent (Polynomial.X : Polynomial k) *
        ((xi1 k) ^ 2 + polyToLaurent (Polynomial.X : Polynomial k) ^ 2 * xi1 k -
          polyToLaurent (Polynomial.X : Polynomial k)) = 0 := by
    linear_combination hmul2
  have hX_ne : polyToLaurent (Polynomial.X : Polynomial k) ≠ 0 :=
    (polyToLaurent_eq_zero_iff _).not.mpr Polynomial.X_ne_zero
  exact (mul_eq_zero.mp hpoly).resolve_left hX_ne

lemma xi0_isBadlyApprox : IsBadlyApproxSeries (xi0 k) :=
  (isBadlyApproxSeries_evalPolyCF (M := 1) (xi0Seq_deg_pos (k := k))
    (fun _ => by simp [xi0Seq])).2

lemma xi0_irrational : IsIrrationalSeries (xi0 k) :=
  isIrrationalSeries_of_isBadlyApprox xi0_isBadlyApprox

lemma xi0_linear_indep (P Q : Polynomial k)
    (h : polyToLaurent P * xi0 k + polyToLaurent Q = 0) : P = 0 ∧ Q = 0 := by
  have hirr := xi0_irrational (k := k)
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, zero_mul, zero_add] at h
    exact ⟨rfl, (polyToLaurent_eq_zero_iff Q).mp h⟩
  · exfalso
    have hPL : polyToLaurent P ≠ 0 := (polyToLaurent_eq_zero_iff P).not.mpr hP
    have hrat : xi0 k = polyToLaurent (-Q) / polyToLaurent P := by
      rw [eq_div_iff hPL, map_neg]
      linear_combination h
    exact hirr ⟨-Q, P, hP, hrat⟩

private lemma dvd_X_of_coeff_zero {P : Polynomial k} (h0 : P.coeff 0 = 0) :
    ∃ P₁ : Polynomial k, P = Polynomial.X * P₁ := by
  have hdvd : Polynomial.X ∣ P := by
    rw [Polynomial.X_dvd_iff]; exact h0
  exact hdvd

private lemma sq_eq_zero_imp {x : k} (h : x ^ 2 = 0) : x = 0 := by
  rw [sq] at h
  exact (mul_eq_zero.mp h).elim id id

private lemma xi0_xi1_homography_X_div {a b c d : Polynomial k}
    (hden : polyToLaurent c * xi0 k + polyToLaurent d ≠ 0)
    (heq : xi1 k = (polyToLaurent a * xi0 k + polyToLaurent b) /
                   (polyToLaurent c * xi0 k + polyToLaurent d)) :
    ∃ a₁ b₁ c₁ d₁ : Polynomial k,
      a = Polynomial.X * a₁ ∧ b = Polynomial.X * b₁ ∧
      c = Polynomial.X * c₁ ∧ d = Polynomial.X * d₁ := by
  have hmul_den : (polyToLaurent c * xi0 k + polyToLaurent d) * xi1 k =
      polyToLaurent a * xi0 k + polyToLaurent b := by
    rw [heq, mul_div_cancel₀ _ hden]
  have hq1 := xi1_quad_eq (k := k)
  have hq0 := xi0_quad_eq (k := k)
  have hrel :
      ((polyToLaurent a * xi0 k + polyToLaurent b) ^ 2 +
       polyToLaurent (Polynomial.X ^ 2) * (polyToLaurent a * xi0 k + polyToLaurent b) *
         (polyToLaurent c * xi0 k + polyToLaurent d) -
       polyToLaurent Polynomial.X * (polyToLaurent c * xi0 k + polyToLaurent d) ^ 2) = 0 := by
    calc (polyToLaurent a * xi0 k + polyToLaurent b) ^ 2 +
          polyToLaurent (Polynomial.X ^ 2) * (polyToLaurent a * xi0 k + polyToLaurent b) *
            (polyToLaurent c * xi0 k + polyToLaurent d) -
          polyToLaurent Polynomial.X * (polyToLaurent c * xi0 k + polyToLaurent d) ^ 2
        = (polyToLaurent c * xi0 k + polyToLaurent d) ^ 2 *
          ((xi1 k) ^ 2 + polyToLaurent (Polynomial.X ^ 2) * xi1 k -
            polyToLaurent Polynomial.X) := by
          linear_combination ((polyToLaurent a * xi0 k + polyToLaurent b) +
            (polyToLaurent c * xi0 k + polyToLaurent d) * xi1 k +
            polyToLaurent (Polynomial.X ^ 2) * (polyToLaurent c * xi0 k + polyToLaurent d)) *
            (hmul_den.symm)
      _ = 0 := by rw [hq1, mul_zero]
  let X_p : Polynomial k := Polynomial.X
  let P_poly : Polynomial k :=
    2 * a * b - X_p * a ^ 2 + X_p ^ 2 * (a * d + b * c) - X_p ^ 3 * a * c -
      2 * X_p * c * d + X_p ^ 2 * c ^ 2
  let Q_poly : Polynomial k :=
    a ^ 2 + b ^ 2 + X_p ^ 2 * (a * c + b * d) - X_p * (c ^ 2 + d ^ 2)
  have hPQ : polyToLaurent P_poly * xi0 k + polyToLaurent Q_poly = 0 := by
    have hmapP : polyToLaurent P_poly =
        2 * polyToLaurent a * polyToLaurent b - polyToLaurent X_p * polyToLaurent a ^ 2 +
        polyToLaurent X_p ^ 2 * (polyToLaurent a * polyToLaurent d +
          polyToLaurent b * polyToLaurent c) -
        polyToLaurent X_p ^ 3 * polyToLaurent a * polyToLaurent c -
        2 * polyToLaurent X_p * polyToLaurent c * polyToLaurent d +
        polyToLaurent X_p ^ 2 * polyToLaurent c ^ 2 := by
      dsimp [P_poly]; simp [map_ofNat]
    have hmapQ : polyToLaurent Q_poly =
        polyToLaurent a ^ 2 + polyToLaurent b ^ 2 +
        polyToLaurent X_p ^ 2 * (polyToLaurent a * polyToLaurent c +
          polyToLaurent b * polyToLaurent d) -
        polyToLaurent X_p * (polyToLaurent c ^ 2 + polyToLaurent d ^ 2) := by
      dsimp [Q_poly]; simp
    have hmapX2 : polyToLaurent (Polynomial.X ^ 2 : Polynomial k) = polyToLaurent X_p ^ 2 := by
      dsimp [X_p]; simp
    rw [hmapP, hmapQ]
    rw [hmapX2] at hrel
    change (xi0 k) ^ 2 + polyToLaurent X_p * xi0 k - 1 = 0 at hq0
    linear_combination hrel -
      (polyToLaurent a ^ 2 + polyToLaurent X_p ^ 2 * polyToLaurent a * polyToLaurent c -
        polyToLaurent X_p * polyToLaurent c ^ 2) * hq0
  obtain ⟨hP0, hQ0⟩ := xi0_linear_indep P_poly Q_poly hPQ
  have hev_coeff : ∀ g : Polynomial k, g.eval 0 = g.coeff 0 :=
    fun g => (Polynomial.coeff_zero_eq_eval_zero g).symm
  -- Step A: `a.coeff 0 = 0` and `b.coeff 0 = 0` in every characteristic
  have hQ_c0 : a.coeff 0 ^ 2 + b.coeff 0 ^ 2 = 0 := by
    have hc := congr_arg (fun p => p.eval 0) hQ0
    simp only [Q_poly, X_p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at hc
    simp only [hev_coeff] at hc
    linear_combination hc
  have hP_c0 : 2 * a.coeff 0 * b.coeff 0 = 0 := by
    have hc := congr_arg (fun p => p.eval 0) hP0
    simp only [P_poly, X_p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_zero] at hc
    simp only [hev_coeff] at hc
    linear_combination hc
  have hab_sum0 : a.coeff 0 + b.coeff 0 = 0 := by
    apply sq_eq_zero_imp
    linear_combination hQ_c0 + hP_c0
  have hb0_eq : b.coeff 0 = -a.coeff 0 := by linear_combination hab_sum0
  have ha0 : a.coeff 0 = 0 := by
    by_cases hchar2 : (2 : k) = 0
    · have h2P : (2 : Polynomial k) = 0 := by
        have hC2 : (2 : Polynomial k) = Polynomial.C (2 : k) := (map_ofNat Polynomial.C 2).symm
        rw [hC2, hchar2, map_zero]
      have hP_copy := hP0
      dsimp [P_poly, X_p] at hP_copy
      rw [h2P] at hP_copy
      have hP_divX :
          -a ^ 2 + Polynomial.X * (a * d + b * c) - Polynomial.X ^ 2 * a * c +
            Polynomial.X * c ^ 2 = 0 := by
        have hfac : Polynomial.X *
            (-a ^ 2 + Polynomial.X * (a * d + b * c) - Polynomial.X ^ 2 * a * c +
              Polynomial.X * c ^ 2) = 0 := by
          linear_combination hP_copy
        exact (mul_eq_zero.mp hfac).resolve_left Polynomial.X_ne_zero
      have hev := congr_arg (fun p => p.eval 0) hP_divX
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at hev
      simp only [hev_coeff] at hev
      apply sq_eq_zero_imp
      linear_combination -hev
    · rw [hb0_eq] at hP_c0
      have hsq : (2 : k) * -(a.coeff 0 ^ 2) = 0 := by linear_combination hP_c0
      have hneg := (mul_eq_zero.mp hsq).resolve_left hchar2
      exact sq_eq_zero_imp (neg_eq_zero.mp hneg)
  have hb0 : b.coeff 0 = 0 := by rw [hb0_eq, ha0, neg_zero]
  obtain ⟨a₁, rfl⟩ := dvd_X_of_coeff_zero ha0
  obtain ⟨b₁, rfl⟩ := dvd_X_of_coeff_zero hb0
  -- Step B: Cancel `X` from `Q_poly = 0` and `P_poly = 0` to prove `c.coeff 0 = 0` and `d.coeff 0 = 0`
  have hQ1 : Polynomial.X * (a₁ ^ 2 + b₁ ^ 2 + Polynomial.X * (a₁ * c + b₁ * d)) -
      (c ^ 2 + d ^ 2) = 0 := by
    have hfac : Polynomial.X *
        (Polynomial.X * (a₁ ^ 2 + b₁ ^ 2 + Polynomial.X * (a₁ * c + b₁ * d)) -
          (c ^ 2 + d ^ 2)) = 0 := by
      dsimp [Q_poly, X_p] at hQ0
      linear_combination hQ0
    exact (mul_eq_zero.mp hfac).resolve_left Polynomial.X_ne_zero
  have hP1 : Polynomial.X * (2 * a₁ * b₁ - Polynomial.X * a₁ ^ 2 +
      Polynomial.X * (a₁ * d + b₁ * c) - Polynomial.X ^ 2 * a₁ * c + c ^ 2) - 2 * c * d = 0 := by
    have hfac : Polynomial.X *
        (Polynomial.X * (2 * a₁ * b₁ - Polynomial.X * a₁ ^ 2 +
          Polynomial.X * (a₁ * d + b₁ * c) - Polynomial.X ^ 2 * a₁ * c + c ^ 2) -
          2 * c * d) = 0 := by
      dsimp [P_poly, X_p] at hP0
      linear_combination hP0
    exact (mul_eq_zero.mp hfac).resolve_left Polynomial.X_ne_zero
  have hcd_sq0 : c.coeff 0 ^ 2 + d.coeff 0 ^ 2 = 0 := by
    have hc := congr_arg (fun p => p.eval 0) hQ1
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at hc
    simp only [hev_coeff] at hc
    linear_combination -hc
  have hcd_prod0 : 2 * c.coeff 0 * d.coeff 0 = 0 := by
    have hc := congr_arg (fun p => p.eval 0) hP1
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_zero] at hc
    simp only [hev_coeff] at hc
    linear_combination -hc
  have hcd_sum0 : c.coeff 0 + d.coeff 0 = 0 := by
    apply sq_eq_zero_imp
    linear_combination hcd_sq0 + hcd_prod0
  have hd0_eq : d.coeff 0 = -c.coeff 0 := by linear_combination hcd_sum0
  have hc0 : c.coeff 0 = 0 := by
    by_cases hchar2 : (2 : k) = 0
    · have h2P : (2 : Polynomial k) = 0 := by
        have hC2 : (2 : Polynomial k) = Polynomial.C (2 : k) := (map_ofNat Polynomial.C 2).symm
        rw [hC2, hchar2, map_zero]
      have hP1_copy := hP1
      rw [h2P] at hP1_copy
      have hP2 :
          -Polynomial.X * a₁ ^ 2 + Polynomial.X * (a₁ * d + b₁ * c) -
            Polynomial.X ^ 2 * a₁ * c + c ^ 2 = 0 := by
        have hfac : Polynomial.X *
            (-Polynomial.X * a₁ ^ 2 + Polynomial.X * (a₁ * d + b₁ * c) -
              Polynomial.X ^ 2 * a₁ * c + c ^ 2) = 0 := by
          linear_combination hP1_copy
        exact (mul_eq_zero.mp hfac).resolve_left Polynomial.X_ne_zero
      have hev := congr_arg (fun p => p.eval 0) hP2
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at hev
      simp only [hev_coeff] at hev
      apply sq_eq_zero_imp
      linear_combination hev
    · rw [hd0_eq] at hcd_prod0
      have hsq : (2 : k) * -(c.coeff 0 ^ 2) = 0 := by linear_combination hcd_prod0
      have hneg := (mul_eq_zero.mp hsq).resolve_left hchar2
      exact sq_eq_zero_imp (neg_eq_zero.mp hneg)
  have hd0 : d.coeff 0 = 0 := by rw [hd0_eq, hc0, neg_zero]
  obtain ⟨c₁, rfl⟩ := dvd_X_of_coeff_zero hc0
  obtain ⟨d₁, rfl⟩ := dvd_X_of_coeff_zero hd0
  exact ⟨a₁, b₁, c₁, d₁, rfl, rfl, rfl, rfl⟩

/-- In every field `k` (arbitrary characteristic, including `char k = 2`),
`Ξ₀ = [0; X, X, …]` and `Ξ₁ = [0; X, X², X, X², …]` are not `PGL₂(k(X))`-homographic. -/
theorem not_arePolyHomographic_xi0_xi1 :
    ¬ ArePolyHomographic (xi0 k) (xi1 k) := by
  rintro ⟨A₀, B₀, C₀, D₀, hdet₀, hden₀, heq₀⟩
  have hdesc : ∀ (n : ℕ), ∀ (a b c d : Polynomial k),
      (a * d - b * c).natDegree = n →
      a * d - b * c ≠ 0 →
      polyToLaurent c * xi0 k + polyToLaurent d ≠ 0 →
      xi1 k = (polyToLaurent a * xi0 k + polyToLaurent b) /
              (polyToLaurent c * xi0 k + polyToLaurent d) →
      False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c d hdeg hdet hden heq
      obtain ⟨a₁, b₁, c₁, d₁, rfl, rfl, rfl, rfl⟩ := xi0_xi1_homography_X_div hden heq
      have hdet_fac :
          (Polynomial.X * a₁) * (Polynomial.X * d₁) - (Polynomial.X * b₁) * (Polynomial.X * c₁) =
            Polynomial.X ^ 2 * (a₁ * d₁ - b₁ * c₁) := by ring
      have hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0 := by
        intro h0; apply hdet; rw [hdet_fac, h0, mul_zero]
      have hX2_ne : (Polynomial.X : Polynomial k) ^ 2 ≠ 0 :=
        pow_ne_zero 2 Polynomial.X_ne_zero
      have hdeg_lt : (a₁ * d₁ - b₁ * c₁).natDegree < n := by
        rw [← hdeg, hdet_fac, Polynomial.natDegree_mul hX2_ne hdet₁,
          Polynomial.natDegree_X_pow]
        omega
      have hXL_ne : polyToLaurent (Polynomial.X : Polynomial k) ≠ 0 :=
        (polyToLaurent_eq_zero_iff _).not.mpr Polynomial.X_ne_zero
      have hden_fac :
          polyToLaurent (Polynomial.X * c₁) * xi0 k + polyToLaurent (Polynomial.X * d₁) =
            polyToLaurent Polynomial.X * (polyToLaurent c₁ * xi0 k + polyToLaurent d₁) := by
        simp only [map_mul]; ring
      have hden₁ : polyToLaurent c₁ * xi0 k + polyToLaurent d₁ ≠ 0 :=
        right_ne_zero_of_mul (hden_fac ▸ hden)
      have heq₁ : xi1 k = (polyToLaurent a₁ * xi0 k + polyToLaurent b₁) /
                          (polyToLaurent c₁ * xi0 k + polyToLaurent d₁) := by
        have hnum_fac :
            polyToLaurent (Polynomial.X * a₁) * xi0 k + polyToLaurent (Polynomial.X * b₁) =
              polyToLaurent Polynomial.X * (polyToLaurent a₁ * xi0 k + polyToLaurent b₁) := by
          simp only [map_mul]; ring
        rw [heq, hnum_fac, hden_fac, mul_div_mul_left _ _ hXL_ne]
      exact ih _ hdeg_lt a₁ b₁ c₁ d₁ rfl hdet₁ hden₁ heq₁
  exact hdesc _ A₀ B₀ C₀ D₀ rfl hdet₀ hden₀ heq₀

private noncomputable def xi0Bar (k : Type*) [Field k] : LaurentSeries k :=
  - xi0 k - polyToLaurent (Polynomial.X : Polynomial k)

private noncomputable def xi1Bar (k : Type*) [Field k] : LaurentSeries k :=
  - xi1 k - polyToLaurent ((Polynomial.X : Polynomial k) ^ 2)

private lemma arePolyHomographic_xi0_xi0Bar : ArePolyHomographic (xi0 k) (xi0Bar k) := by
  refine ⟨-1, -Polynomial.X, 0, 1, by norm_num, by simp, ?_⟩
  dsimp [xi0Bar]
  simp only [map_neg, map_one, map_zero, zero_mul, zero_add, div_one]
  ring

private lemma arePolyHomographic_xi1_xi1Bar : ArePolyHomographic (xi1 k) (xi1Bar k) := by
  refine ⟨-1, -Polynomial.X ^ 2, 0, 1, by norm_num, by simp, ?_⟩
  dsimp [xi1Bar]
  simp only [map_neg, map_one, map_zero, zero_mul, zero_add, div_one, map_pow]
  ring

private noncomputable def bilinFactor (A B C D : Polynomial k) (z₀ z₁ : LaurentSeries k) :
    LaurentSeries k :=
  z₁ * (polyToLaurent C * z₀ + polyToLaurent D) - (polyToLaurent A * z₀ + polyToLaurent B)

private lemma bilinFactor_ne_zero {A B C D : Polynomial k} (hdet : A * D - B * C ≠ 0)
    {z₀ z₁ : LaurentSeries k}
    (hz₀_irr : IsIrrationalSeries z₀)
    (hnot_hom : ¬ ArePolyHomographic z₀ z₁) :
    bilinFactor A B C D z₀ z₁ ≠ 0 := by
  intro h0
  have hden_ne : polyToLaurent C * z₀ + polyToLaurent D ≠ 0 := by
    intro hden0
    by_cases hC : C = 0
    · subst hC
      simp only [map_zero, zero_mul, zero_add] at hden0
      have hD0 : D = 0 := (polyToLaurent_eq_zero_iff D).mp hden0
      subst hD0
      exact hdet (by ring)
    · have hCL : polyToLaurent C ≠ 0 := (polyToLaurent_eq_zero_iff C).not.mpr hC
      have hrat : z₀ = polyToLaurent (-D) / polyToLaurent C := by
        rw [eq_div_iff hCL, map_neg]; linear_combination hden0
      exact hz₀_irr ⟨-D, C, hC, hrat⟩
  apply hnot_hom
  refine ⟨A, B, C, D, hdet, hden_ne, ?_⟩
  rw [eq_div_iff hden_ne]
  dsimp [bilinFactor] at h0
  linear_combination h0

private lemma four_conjugate_norm_poly (A B C D : Polynomial k) :
    ∃ N : Polynomial k,
      polyToLaurent N =
        bilinFactor A B C D (xi0 k) (xi1 k) *
        bilinFactor A B C D (xi0 k) (xi1Bar k) *
        bilinFactor A B C D (xi0Bar k) (xi1 k) *
        bilinFactor A B C D (xi0Bar k) (xi1Bar k) := by
  let X_p : Polynomial k := Polynomial.X
  let P₁ : Polynomial k :=
    -X_p * (2 * C * D - X_p * C ^ 2) + X_p ^ 2 * (C * B + D * A - X_p * C * A) +
      (2 * A * B - X_p * A ^ 2)
  let P₀ : Polynomial k :=
    -X_p * (C ^ 2 + D ^ 2) + X_p ^ 2 * (C * A + D * B) + (A ^ 2 + B ^ 2)
  have hpair : ∀ z₀ : LaurentSeries k,
      z₀ ^ 2 + polyToLaurent X_p * z₀ - 1 = 0 →
      bilinFactor A B C D z₀ (xi1 k) * bilinFactor A B C D z₀ (xi1Bar k) =
        polyToLaurent P₁ * z₀ + polyToLaurent P₀ := by
    intro z₀ hz₀
    have hq1 := xi1_quad_eq (k := k)
    have hmapX2 : polyToLaurent ((Polynomial.X : Polynomial k) ^ 2) = polyToLaurent X_p ^ 2 := by
      dsimp [X_p]; simp
    have hmapP1 : polyToLaurent P₁ =
        -polyToLaurent X_p * (2 * polyToLaurent C * polyToLaurent D -
          polyToLaurent X_p * polyToLaurent C ^ 2) +
        polyToLaurent X_p ^ 2 * (polyToLaurent C * polyToLaurent B +
          polyToLaurent D * polyToLaurent A -
          polyToLaurent X_p * polyToLaurent C * polyToLaurent A) +
        (2 * polyToLaurent A * polyToLaurent B - polyToLaurent X_p * polyToLaurent A ^ 2) := by
      dsimp [P₁]; simp [map_ofNat]
    have hmapP0 : polyToLaurent P₀ =
        -polyToLaurent X_p * (polyToLaurent C ^ 2 + polyToLaurent D ^ 2) +
        polyToLaurent X_p ^ 2 * (polyToLaurent C * polyToLaurent A +
          polyToLaurent D * polyToLaurent B) +
        (polyToLaurent A ^ 2 + polyToLaurent B ^ 2) := by
      dsimp [P₀]; simp
    dsimp [bilinFactor, xi1Bar]
    rw [hmapX2] at hq1 ⊢
    rw [hmapP1, hmapP0]
    change (xi1 k) ^ 2 + polyToLaurent X_p ^ 2 * xi1 k - polyToLaurent X_p = 0 at hq1
    linear_combination
      -(polyToLaurent C * z₀ + polyToLaurent D) ^ 2 * hq1 +
      (-polyToLaurent X_p * polyToLaurent C ^ 2 +
        polyToLaurent X_p ^ 2 * polyToLaurent C * polyToLaurent A +
        polyToLaurent A ^ 2) * hz₀
  have hxi0Bar_quad : (xi0Bar k) ^ 2 + polyToLaurent X_p * xi0Bar k - 1 = 0 := by
    dsimp [xi0Bar, X_p]
    linear_combination xi0_quad_eq (k := k)
  let N_poly : Polynomial k := -P₁ ^ 2 - X_p * P₁ * P₀ + P₀ ^ 2
  refine ⟨N_poly, ?_⟩
  have hrw :
      bilinFactor A B C D (xi0 k) (xi1 k) *
        bilinFactor A B C D (xi0 k) (xi1Bar k) *
        bilinFactor A B C D (xi0Bar k) (xi1 k) *
        bilinFactor A B C D (xi0Bar k) (xi1Bar k) =
      (bilinFactor A B C D (xi0 k) (xi1 k) * bilinFactor A B C D (xi0 k) (xi1Bar k)) *
      (bilinFactor A B C D (xi0Bar k) (xi1 k) * bilinFactor A B C D (xi0Bar k) (xi1Bar k)) := by
    ring
  rw [hrw, hpair (xi0 k) (xi0_quad_eq (k := k)), hpair (xi0Bar k) hxi0Bar_quad]
  have hmapN : polyToLaurent N_poly =
      -polyToLaurent P₁ ^ 2 - polyToLaurent X_p * polyToLaurent P₁ * polyToLaurent P₀ +
        polyToLaurent P₀ ^ 2 := by
    dsimp [N_poly]; simp
  rw [hmapN]
  dsimp [xi0Bar, X_p]
  linear_combination polyToLaurent P₁ ^ 2 * (xi0_quad_eq (k := k))

private lemma laurentNorm_polyToLaurent_le_pow {P : Polynomial k} {B : ℕ}
    (hP : P = 0 ∨ P.natDegree ≤ B) :
    laurentNorm (polyToLaurent P) ≤ (2 : ℝ) ^ B := by
  by_cases h0 : P = 0
  · rw [h0, map_zero, laurentNorm_zero]; positivity
  · rw [laurentNorm_polyToLaurent h0]
    exact pow_le_pow_right₀ (by norm_num) (hP.resolve_left h0)

private lemma poly_deg_bound_add {P Q : Polynomial k} {B : ℕ}
    (hP : P = 0 ∨ P.natDegree ≤ B) (hQ : Q = 0 ∨ Q.natDegree ≤ B) :
    P + Q = 0 ∨ (P + Q).natDegree ≤ B := by
  by_cases h0 : P + Q = 0
  · exact Or.inl h0
  · right
    refine le_trans (Polynomial.natDegree_add_le P Q) (max_le ?_ ?_)
    · rcases hP with rfl | h; · simp
      · exact h
    · rcases hQ with rfl | h; · simp
      · exact h

private lemma poly_deg_bound_sub {P Q : Polynomial k} {B : ℕ}
    (hP : P = 0 ∨ P.natDegree ≤ B) (hQ : Q = 0 ∨ Q.natDegree ≤ B) :
    P - Q = 0 ∨ (P - Q).natDegree ≤ B := by
  rw [sub_eq_add_neg]
  apply poly_deg_bound_add hP
  rcases hQ with rfl | h
  · left; simp
  · right; simpa using h

private lemma poly_deg_bound_mul {P Q : Polynomial k} {B₁ B₂ : ℕ}
    (hP : P = 0 ∨ P.natDegree ≤ B₁) (hQ : Q = 0 ∨ Q.natDegree ≤ B₂) :
    P * Q = 0 ∨ (P * Q).natDegree ≤ B₁ + B₂ := by
  rcases hP with rfl | hp
  · left; simp
  · rcases hQ with rfl | hq
    · left; simp
    · by_cases h0 : P * Q = 0
      · exact Or.inl h0
      · right
        rw [Polynomial.natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
        omega

private lemma natDegree_neg_one_pow (m : ℕ) : ((-1 : Polynomial k) ^ m).natDegree = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Polynomial.natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (neg_ne_zero.mpr one_ne_zero), ih]
    simp

private lemma polyWordMat_entry_deg_le {W : List (Polynomial k)}
    (hW : ∀ a ∈ W, 1 ≤ a.natDegree) {D : ℕ} (hD : (wordDen W).natDegree = D)
    (r s : Fin 2) :
    polyWordMat W r s = 0 ∨ (polyWordMat W r s).natDegree ≤ D := by
  have hp := polyWordMat_deg_props W hW
  have h10 := wordNum_deg_lt_wordDen hW
  have h00 : (polyWordMat W 0 0).natDegree = D := hD
  fin_cases r <;> fin_cases s
  · right; exact h00.le
  · change polyWordMat W 0 1 = 0 ∨ (polyWordMat W 0 1).natDegree ≤ D
    rcases hp.2.2 with h0 | hlt
    · exact Or.inl h0
    · right; omega
  · change polyWordMat W 1 0 = 0 ∨ (polyWordMat W 1 0).natDegree ≤ D
    change wordNum W = 0 ∨ (wordNum W).natDegree < (wordDen W).natDegree at h10
    rcases h10 with h0 | hlt
    · exact Or.inl h0
    · right; rw [hD] at hlt; exact hlt.le
  · change polyWordMat W 1 1 = 0 ∨ (polyWordMat W 1 1).natDegree ≤ D
    by_cases h11 : polyWordMat W 1 1 = 0
    · exact Or.inl h11
    · right
      have hdet := det_polyWordMat W
      rw [Matrix.det_fin_two] at hdet
      have heq_prod : polyWordMat W 0 0 * polyWordMat W 1 1 =
          polyWordMat W 0 1 * polyWordMat W 1 0 + (-1 : Polynomial k) ^ W.length := by
        linear_combination hdet
      have h00_ne : polyWordMat W 0 0 ≠ 0 := hp.1
      have hsum_le : (polyWordMat W 0 0).natDegree + (polyWordMat W 1 1).natDegree ≤ 2 * D := by
        rw [← Polynomial.natDegree_mul h00_ne h11, heq_prod]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · by_cases hmul0 : polyWordMat W 0 1 * polyWordMat W 1 0 = 0
          · rw [hmul0]; simp
          · rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hmul0) (right_ne_zero_of_mul hmul0)]
            have h1 := hp.2.2.resolve_left (left_ne_zero_of_mul hmul0)
            have h2 := h10.resolve_left (right_ne_zero_of_mul hmul0)
            change (polyWordMat W 1 0).natDegree < (wordDen W).natDegree at h2
            omega
        · rw [natDegree_neg_one_pow]; omega
      omega

/-- **Characteristic-Free Periodic-Block Homography Separation
(`homography_separation_of_periodic_blocks`)**:
If `b₁, b₂ : ℕ → Polynomial k` have positive-degree partial quotients and admit arbitrarily large
synchronized prefix denominator degrees `D` followed by `10 * D + 20` steps of `X` vs. `X, X²`,
then `evalPolyCF b₁` and `evalPolyCF b₂` are not `PGL₂(k(X))`-homographic. -/
theorem homography_separation_of_periodic_blocks
    {b₁ b₂ : ℕ → Polynomial k}
    (hb₁ : ∀ i, 1 ≤ (b₁ i).natDegree) (hb₂ : ∀ i, 1 ≤ (b₂ i).natDegree)
    (hsync : ∀ D₀ : ℕ, ∃ n₁ n₂ D : ℕ,
      D₀ ≤ D ∧
      (wordDen (prefixWord b₁ n₁)).natDegree = D ∧
      (wordDen (prefixWord b₂ n₂)).natDegree = D ∧
      (∀ i < 10 * D + 20, b₁ (n₁ + i) = Polynomial.X) ∧
      (∀ i < 10 * D + 20, b₂ (n₂ + i) = xi1Seq i)) :
    ¬ ArePolyHomographic (evalPolyCF b₁) (evalPolyCF b₂) := by
  rintro ⟨A, B, C, D_hom, hdet_hom, hden_hom, heq_hom⟩
  let δ : ℕ := max (max A.natDegree B.natDegree) (max C.natDegree D_hom.natDegree)
  obtain ⟨n₁, n₂, D, hD_ge, hdeg₁, hdeg₂, hblk₁, hblk₂⟩ := hsync (4 * δ + 1)
  let M₁ := polyWordMat (prefixWord b₁ n₁)
  let M₂ := polyWordMat (prefixWord b₂ n₂)
  let τ₁ := evalPolyCF (fun i => b₁ (n₁ + i))
  let τ₂ := evalPolyCF (fun i => b₂ (n₂ + i))
  obtain ⟨hden₁, hmob₁⟩ := evalPolyCF_prefix_mobius hb₁ n₁
  obtain ⟨hden₂, hmob₂⟩ := evalPolyCF_prefix_mobius hb₂ n₂
  change polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁ ≠ 0 at hden₁
  change polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂ ≠ 0 at hden₂
  let U₁ : Polynomial k := A * M₁ 1 1 + B * M₁ 0 1
  let V₁ : Polynomial k := A * M₁ 1 0 + B * M₁ 0 0
  let W₁ : Polynomial k := C * M₁ 1 1 + D_hom * M₁ 0 1
  let Z₁ : Polynomial k := C * M₁ 1 0 + D_hom * M₁ 0 0
  let A_t : Polynomial k := M₂ 0 0 * U₁ - M₂ 1 0 * W₁
  let B_t : Polynomial k := M₂ 0 0 * V₁ - M₂ 1 0 * Z₁
  let C_t : Polynomial k := M₂ 1 1 * W₁ - M₂ 0 1 * U₁
  let D_t : Polynomial k := M₂ 1 1 * Z₁ - M₂ 0 1 * V₁
  have hdet_t : A_t * D_t - B_t * C_t ≠ 0 := by
    have hdetM₁ := det_polyWordMat (prefixWord b₁ n₁)
    have hdetM₂ := det_polyWordMat (prefixWord b₂ n₂)
    rw [Matrix.det_fin_two, length_prefixWord] at hdetM₁ hdetM₂
    have hfac : A_t * D_t - B_t * C_t =
        (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0) * (A * D_hom - B * C) *
        (M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0) := by
      dsimp [A_t, B_t, C_t, D_t, U₁, V₁, W₁, Z₁]; ring
    change M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 = _ at hdetM₁
    change M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 = _ at hdetM₂
    rw [hfac, hdetM₁, hdetM₂]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet_hom)
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have htau_bilin : bilinFactor A_t B_t C_t D_t τ₁ τ₂ = 0 := by
    have hmul_hom : evalPolyCF b₂ * (polyToLaurent C * evalPolyCF b₁ + polyToLaurent D_hom) =
        polyToLaurent A * evalPolyCF b₁ + polyToLaurent B := by
      rw [heq_hom, div_mul_cancel₀ _ hden_hom]
    rw [hmob₁, hmob₂] at hmul_hom
    change ((polyToLaurent (M₂ 1 0) + polyToLaurent (M₂ 1 1) * τ₂) /
        (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂)) *
        (polyToLaurent C * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
          (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent D_hom) =
      polyToLaurent A * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
        (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent B at hmul_hom
    have hclr1 := congr_arg (fun z => z *
      ((polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂) *
       (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁))) hmul_hom
    have hlhs :
        ((polyToLaurent (M₂ 1 0) + polyToLaurent (M₂ 1 1) * τ₂) /
          (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂)) *
          (polyToLaurent C * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
            (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent D_hom) *
          ((polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂) *
           (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) =
        (polyToLaurent (M₂ 1 0) + polyToLaurent (M₂ 1 1) * τ₂) *
          (polyToLaurent C * (polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) +
           polyToLaurent D_hom * (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) := by
      have hL1 : ((polyToLaurent (M₂ 1 0) + polyToLaurent (M₂ 1 1) * τ₂) /
          (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂)) *
          (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂) =
          polyToLaurent (M₂ 1 0) + polyToLaurent (M₂ 1 1) * τ₂ := div_mul_cancel₀ _ hden₂
      have hL2 : (polyToLaurent C * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
            (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent D_hom) *
          (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁) =
          polyToLaurent C * (polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) +
           polyToLaurent D_hom * (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁) := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden₁]
      calc _ = (((polyToLaurent (M₂ 1 0) + polyToLaurent (M₂ 1 1) * τ₂) /
                (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂)) *
                (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂)) *
               ((polyToLaurent C * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
                 (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent D_hom) *
                (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) := by ring
        _ = _ := by rw [hL1, hL2]
    have hrhs :
        (polyToLaurent A * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
          (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent B) *
          ((polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂) *
           (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) =
        (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂) *
          (polyToLaurent A * (polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) +
           polyToLaurent B * (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) := by
      have hR1 : (polyToLaurent A * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
          (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent B) *
          (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁) =
          polyToLaurent A * (polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) +
           polyToLaurent B * (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁) := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden₁]
      calc _ = (polyToLaurent (M₂ 0 0) + polyToLaurent (M₂ 0 1) * τ₂) *
               ((polyToLaurent A * ((polyToLaurent (M₁ 1 0) + polyToLaurent (M₁ 1 1) * τ₁) /
                 (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) + polyToLaurent B) *
                (polyToLaurent (M₁ 0 0) + polyToLaurent (M₁ 0 1) * τ₁)) := by ring
        _ = _ := by rw [hR1]
    change _ = _ at hclr1
    rw [hlhs, hrhs] at hclr1
    dsimp [bilinFactor, A_t, B_t, C_t, D_t, U₁, V₁, W₁, Z₁]
    simp only [map_sub, map_add, map_mul]
    linear_combination hclr1
  have hA_b : A = 0 ∨ A.natDegree ≤ δ := Or.inr (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB_b : B = 0 ∨ B.natDegree ≤ δ := Or.inr (le_trans (le_max_right _ _) (le_max_left _ _))
  have hC_b : C = 0 ∨ C.natDegree ≤ δ := Or.inr (le_trans (le_max_left _ _) (le_max_right _ _))
  have hDh_b : D_hom = 0 ∨ D_hom.natDegree ≤ δ :=
    Or.inr (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM₁_b := polyWordMat_entry_deg_le (mem_prefixWord_deg hb₁ n₁) hdeg₁
  have hM₂_b := polyWordMat_entry_deg_le (mem_prefixWord_deg hb₂ n₂) hdeg₂
  have hU₁_b := poly_deg_bound_add (poly_deg_bound_mul hA_b (hM₁_b 1 1))
    (poly_deg_bound_mul hB_b (hM₁_b 0 1))
  have hV₁_b := poly_deg_bound_add (poly_deg_bound_mul hA_b (hM₁_b 1 0))
    (poly_deg_bound_mul hB_b (hM₁_b 0 0))
  have hW₁_b := poly_deg_bound_add (poly_deg_bound_mul hC_b (hM₁_b 1 1))
    (poly_deg_bound_mul hDh_b (hM₁_b 0 1))
  have hZ₁_b := poly_deg_bound_add (poly_deg_bound_mul hC_b (hM₁_b 1 0))
    (poly_deg_bound_mul hDh_b (hM₁_b 0 0))
  have hdeg_add_eq : D + (δ + D) = 2 * D + δ := by ring
  have hAt_norm : laurentNorm (polyToLaurent A_t) ≤ (2 : ℝ) ^ (2 * D + δ) := by
    have hb := poly_deg_bound_sub (poly_deg_bound_mul (hM₂_b 0 0) hU₁_b)
      (poly_deg_bound_mul (hM₂_b 1 0) hW₁_b)
    rw [hdeg_add_eq] at hb
    exact laurentNorm_polyToLaurent_le_pow hb
  have hBt_norm : laurentNorm (polyToLaurent B_t) ≤ (2 : ℝ) ^ (2 * D + δ) := by
    have hb := poly_deg_bound_sub (poly_deg_bound_mul (hM₂_b 0 0) hV₁_b)
      (poly_deg_bound_mul (hM₂_b 1 0) hZ₁_b)
    rw [hdeg_add_eq] at hb
    exact laurentNorm_polyToLaurent_le_pow hb
  have hCt_norm : laurentNorm (polyToLaurent C_t) ≤ (2 : ℝ) ^ (2 * D + δ) := by
    have hb := poly_deg_bound_sub (poly_deg_bound_mul (hM₂_b 1 1) hW₁_b)
      (poly_deg_bound_mul (hM₂_b 0 1) hU₁_b)
    rw [hdeg_add_eq] at hb
    exact laurentNorm_polyToLaurent_le_pow hb
  have hDt_norm : laurentNorm (polyToLaurent D_t) ≤ (2 : ℝ) ^ (2 * D + δ) := by
    have hb := poly_deg_bound_sub (poly_deg_bound_mul (hM₂_b 1 1) hZ₁_b)
      (poly_deg_bound_mul (hM₂_b 0 1) hV₁_b)
    rw [hdeg_add_eq] at hb
    exact laurentNorm_polyToLaurent_le_pow hb
  let R : ℕ := 10 * D + 20
  have hτ₁_close : laurentNorm (τ₁ - xi0 k) ≤ (2 : ℝ) ^ (-(R : ℤ)) :=
    laurentNorm_evalPolyCF_sub_of_prefix_eq (fun i => hb₁ (n₁ + i)) (xi0Seq_deg_pos (k := k))
      (fun i hi => hblk₁ i hi)
  have hτ₂_close : laurentNorm (τ₂ - xi1 k) ≤ (2 : ℝ) ^ (-(R : ℤ)) :=
    laurentNorm_evalPolyCF_sub_of_prefix_eq (fun i => hb₂ (n₂ + i)) (xi1Seq_deg_pos (k := k))
      (fun i hi => hblk₂ i hi)
  have hxi0_lt1 : laurentNorm (xi0 k) < 1 := laurentNorm_evalPolyCF_lt_one (xi0Seq_deg_pos (k := k))
  have hxi1_lt1 : laurentNorm (xi1 k) < 1 := laurentNorm_evalPolyCF_lt_one (xi1Seq_deg_pos (k := k))
  have hτ₂_lt1 : laurentNorm τ₂ < 1 := laurentNorm_evalPolyCF_lt_one (fun i => hb₂ (n₂ + i))
  have hF00_le :
      laurentNorm (bilinFactor A_t B_t C_t D_t (xi0 k) (xi1 k)) ≤
        (2 : ℝ) ^ ((2 * D + δ : ℤ) - (R : ℤ)) := by
    have hdiff_id :
        bilinFactor A_t B_t C_t D_t (xi0 k) (xi1 k) =
          bilinFactor A_t B_t C_t D_t (xi0 k) (xi1 k) - bilinFactor A_t B_t C_t D_t τ₁ τ₂ := by
      rw [htau_bilin, sub_zero]
    have hexp_diff :
        bilinFactor A_t B_t C_t D_t (xi0 k) (xi1 k) - bilinFactor A_t B_t C_t D_t τ₁ τ₂ =
          -(τ₂ - xi1 k) * (polyToLaurent C_t * xi0 k + polyToLaurent D_t) +
          (-(polyToLaurent C_t * τ₂ - polyToLaurent A_t)) * (τ₁ - xi0 k) := by
      dsimp [bilinFactor]; ring
    rw [hdiff_id, hexp_diff]
    have hK : (2 : ℝ) ^ (2 * D + δ) = (2 : ℝ) ^ (2 * D + δ : ℤ) := by norm_cast
    have hbound1 :
        laurentNorm (-(τ₂ - xi1 k) * (polyToLaurent C_t * xi0 k + polyToLaurent D_t)) ≤
          (2 : ℝ) ^ ((2 * D + δ : ℤ) - (R : ℤ)) := by
      rw [laurentNorm_mul, laurentNorm_neg]
      have hsub1 : laurentNorm (polyToLaurent C_t * xi0 k + polyToLaurent D_t) ≤
          (2 : ℝ) ^ (2 * D + δ) := by
        refine le_trans (laurentNorm_add_le _ _) (max_le ?_ hDt_norm)
        rw [laurentNorm_mul]
        calc laurentNorm (polyToLaurent C_t) * laurentNorm (xi0 k)
            ≤ (2 : ℝ) ^ (2 * D + δ) * 1 :=
              mul_le_mul hCt_norm hxi0_lt1.le (laurentNorm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * D + δ) := mul_one _
      calc laurentNorm (τ₂ - xi1 k) * laurentNorm (polyToLaurent C_t * xi0 k + polyToLaurent D_t)
          ≤ (2 : ℝ) ^ (-(R : ℤ)) * (2 : ℝ) ^ (2 * D + δ) :=
            mul_le_mul hτ₂_close hsub1 (laurentNorm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((2 * D + δ : ℤ) - (R : ℤ)) := by
            rw [hK, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1
    have hbound2 :
        laurentNorm ((-(polyToLaurent C_t * τ₂ - polyToLaurent A_t)) * (τ₁ - xi0 k)) ≤
          (2 : ℝ) ^ ((2 * D + δ : ℤ) - (R : ℤ)) := by
      rw [laurentNorm_mul, laurentNorm_neg]
      have hsub2 : laurentNorm (polyToLaurent C_t * τ₂ - polyToLaurent A_t) ≤
          (2 : ℝ) ^ (2 * D + δ) := by
        refine le_trans (laurentNorm_sub_le _ _) (max_le ?_ hAt_norm)
        rw [laurentNorm_mul]
        calc laurentNorm (polyToLaurent C_t) * laurentNorm τ₂
            ≤ (2 : ℝ) ^ (2 * D + δ) * 1 :=
              mul_le_mul hCt_norm hτ₂_lt1.le (laurentNorm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * D + δ) := mul_one _
      calc laurentNorm (polyToLaurent C_t * τ₂ - polyToLaurent A_t) * laurentNorm (τ₁ - xi0 k)
          ≤ (2 : ℝ) ^ (2 * D + δ) * (2 : ℝ) ^ (-(R : ℤ)) :=
            mul_le_mul hsub2 hτ₁_close (laurentNorm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((2 * D + δ : ℤ) - (R : ℤ)) := by
            rw [hK, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1
    exact le_trans (laurentNorm_add_le _ _) (max_le hbound1 hbound2)
  have hconj_bound : ∀ z₀ z₁ : LaurentSeries k,
      laurentNorm z₀ ≤ 2 → laurentNorm z₁ ≤ 4 →
      laurentNorm (bilinFactor A_t B_t C_t D_t z₀ z₁) ≤ (2 : ℝ) ^ (2 * D + δ + 3 : ℤ) := by
    intro z₀ z₁ hz₀ hz₁
    dsimp [bilinFactor]
    have h1 : laurentNorm (polyToLaurent C_t * z₀ + polyToLaurent D_t) ≤
        (2 : ℝ) ^ (2 * D + δ + 1) := by
      refine le_trans (laurentNorm_add_le _ _) (max_le ?_ ?_)
      · rw [laurentNorm_mul]
        calc laurentNorm (polyToLaurent C_t) * laurentNorm z₀
            ≤ (2 : ℝ) ^ (2 * D + δ) * 2 :=
              mul_le_mul hCt_norm hz₀ (laurentNorm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * D + δ + 1) := by ring
      · exact le_trans hDt_norm (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : laurentNorm (polyToLaurent A_t * z₀ + polyToLaurent B_t) ≤
        (2 : ℝ) ^ (2 * D + δ + 1) := by
      refine le_trans (laurentNorm_add_le _ _) (max_le ?_ ?_)
      · rw [laurentNorm_mul]
        calc laurentNorm (polyToLaurent A_t) * laurentNorm z₀
            ≤ (2 : ℝ) ^ (2 * D + δ) * 2 :=
              mul_le_mul hAt_norm hz₀ (laurentNorm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * D + δ + 1) := by ring
      · exact le_trans hBt_norm (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpow_cast : (2 : ℝ) ^ (2 * D + δ + 3) = (2 : ℝ) ^ (2 * D + δ + 3 : ℤ) := by norm_cast
    rw [← hpow_cast]
    refine le_trans (laurentNorm_sub_le _ _) (max_le ?_ ?_)
    · rw [laurentNorm_mul]
      calc laurentNorm z₁ * laurentNorm (polyToLaurent C_t * z₀ + polyToLaurent D_t)
          ≤ 4 * (2 : ℝ) ^ (2 * D + δ + 1) :=
            mul_le_mul hz₁ h1 (laurentNorm_nonneg _) (by norm_num)
        _ = (2 : ℝ) ^ (2 * D + δ + 3) := by ring
    · exact le_trans h2 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hnorm_xi0Bar : laurentNorm (xi0Bar k) ≤ 2 := by
    dsimp [xi0Bar]
    rw [sub_eq_add_neg]
    refine le_trans (laurentNorm_add_le _ _) (max_le ?_ ?_)
    · rw [laurentNorm_neg]; linarith
    · rw [laurentNorm_neg, laurentNorm_polyToLaurent Polynomial.X_ne_zero,
        Polynomial.natDegree_X]; norm_num
  have hnorm_xi1Bar : laurentNorm (xi1Bar k) ≤ 4 := by
    dsimp [xi1Bar]
    rw [sub_eq_add_neg]
    refine le_trans (laurentNorm_add_le _ _) (max_le ?_ ?_)
    · rw [laurentNorm_neg]; linarith
    · rw [laurentNorm_neg, laurentNorm_polyToLaurent (pow_ne_zero 2 Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]; norm_num
  have hxi0Bar_irr : IsIrrationalSeries (xi0Bar k) := by
    rintro ⟨p, q, hq, hrat⟩
    dsimp [xi0Bar] at hrat
    have hqL : polyToLaurent q ≠ 0 := (polyToLaurent_eq_zero_iff q).not.mpr hq
    have hrat0 : xi0 k = polyToLaurent (-p - Polynomial.X * q) / polyToLaurent q := by
      rw [eq_div_iff hqL] at hrat ⊢
      simp only [map_sub, map_neg, map_mul]
      linear_combination -hrat
    exact xi0_irrational ⟨-p - Polynomial.X * q, q, hq, hrat0⟩
  have hnot00 : ¬ ArePolyHomographic (xi0 k) (xi1 k) := not_arePolyHomographic_xi0_xi1
  have hnot01 : ¬ ArePolyHomographic (xi0 k) (xi1Bar k) := fun h =>
    hnot00 (arePolyHomographic_trans h (arePolyHomographic_symm arePolyHomographic_xi1_xi1Bar))
  have hnot10 : ¬ ArePolyHomographic (xi0Bar k) (xi1 k) := fun h =>
    hnot00 (arePolyHomographic_trans arePolyHomographic_xi0_xi0Bar h)
  have hnot11 : ¬ ArePolyHomographic (xi0Bar k) (xi1Bar k) := fun h =>
    hnot01 (arePolyHomographic_trans arePolyHomographic_xi0_xi0Bar h)
  have hf00_ne := bilinFactor_ne_zero hdet_t xi0_irrational hnot00
  have hf01_ne := bilinFactor_ne_zero hdet_t xi0_irrational hnot01
  have hf10_ne := bilinFactor_ne_zero hdet_t hxi0Bar_irr hnot10
  have hf11_ne := bilinFactor_ne_zero hdet_t hxi0Bar_irr hnot11
  obtain ⟨N_poly, hN_eq⟩ := four_conjugate_norm_poly A_t B_t C_t D_t
  have hN_ne : N_poly ≠ 0 := by
    intro h0
    have hprod_ne :
        bilinFactor A_t B_t C_t D_t (xi0 k) (xi1 k) *
        bilinFactor A_t B_t C_t D_t (xi0 k) (xi1Bar k) *
        bilinFactor A_t B_t C_t D_t (xi0Bar k) (xi1 k) *
        bilinFactor A_t B_t C_t D_t (xi0Bar k) (xi1Bar k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hf00_ne hf01_ne) hf10_ne) hf11_ne
    rw [← hN_eq, h0, map_zero] at hprod_ne
    exact hprod_ne rfl
  have hN_ge1 : (1 : ℝ) ≤ laurentNorm (polyToLaurent N_poly) :=
    laurentNorm_polyToLaurent_ge_one hN_ne
  have hN_upper :
      laurentNorm (polyToLaurent N_poly) ≤
        (2 : ℝ) ^ ((8 * D + 4 * δ + 9 : ℤ) - (R : ℤ)) := by
    rw [hN_eq, laurentNorm_mul, laurentNorm_mul, laurentNorm_mul]
    have hb01 := hconj_bound (xi0 k) (xi1Bar k) (by linarith) hnorm_xi1Bar
    have hb10 := hconj_bound (xi0Bar k) (xi1 k) hnorm_xi0Bar (by linarith)
    have hb11 := hconj_bound (xi0Bar k) (xi1Bar k) hnorm_xi0Bar hnorm_xi1Bar
    have hm1 := mul_le_mul hF00_le hb01 (laurentNorm_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hb10 (laurentNorm_nonneg _) (by positivity)
    have hm3 := mul_le_mul hm2 hb11 (laurentNorm_nonneg _) (by positivity)
    refine le_trans hm3 ?_
    simp only [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    apply le_of_eq; congr 1; ring
  have hN_lt1 : (2 : ℝ) ^ ((8 * D + 4 * δ + 9 : ℤ) - (R : ℤ)) < 1 := by
    rw [← zpow_zero (2 : ℝ)]
    apply zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
    dsimp [R]; omega
  linarith

end PeriodicOrbitsAndSeparation

end TruthMines.Results.PowerSeriesLittlewood
