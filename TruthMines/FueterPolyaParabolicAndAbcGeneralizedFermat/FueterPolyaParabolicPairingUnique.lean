import TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat.FueterPolyaQuadraticFoundationsAndNoRatPairing

/-!
# Unconditional Parabolic and Degenerate Quadratic Fueter–Pólya Theorem (`PairingUnique`)

Building on the half-integer coefficient extraction, dyadic harmonic-block exclusion, and
linear-strip lattice overcounting from `FueterPolyaQuadraticFoundationsAndNoRatPairing.lean`, this
module proves unconditionally that every real polynomial `f ∈ ℝ[X₀, X₁]` of `totalDegree ≤ 2` whose
quadratic part is parabolic (`4 * f_{2,0} * f_{0,2} = f_{1,1}^2`) or axis-degenerate
(`f_{2,0} = 0 ∨ f_{0,2} = 0`) and which realizes a bijection `ℕ × ℕ ≃ ℕ` equals one of the two
Cantor pairing polynomials (`pairingUnique_of_parabolic_totalDegree_le_two`), collapsing quadratic
`PairingUnique` equivalently to the strict non-parabolic, non-degenerate regime
(`pairingUnique_totalDegree_le_two_iff_nonparabolic`).
-/

namespace TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat

open scoped BigOperators

private lemma cantor_poly_totalDegree_le_two_left :
    (((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) ^ 2 +
      3 * MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 2 := by
  have h1 : ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hadd : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        simp
    omega
  have h2 : (3 * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC3 : (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (3 : ℝ) :=
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 3).symm
    have h30 : (3 : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
      rw [hC3, MvPolynomial.totalDegree_C]
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
    omega
  have h3 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    simp
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h3)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)

private lemma cantor_poly_totalDegree_le_two_right :
    (((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) ^ 2 +
      MvPolynomial.X 0 + 3 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 2 := by
  have h1 : ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hadd : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        simp
    omega
  have h2 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    simp
  have h3 : (3 * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC3 : (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (3 : ℝ) :=
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 3).symm
    have h30 : (3 : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
      rw [hC3, MvPolynomial.totalDegree_C]
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
    omega
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h3)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)

private lemma parabolic_card_contradiction
    (a b C0 k M N cardS : ℕ)
    (ha_pos : 0 < a) (hb_ge2 : 2 ≤ b)
    (hk_eq : 2 * (C0 + a + b + a * b + 2) = k)
    (hM_eq : M = 2 * a * b * k + C0)
    (hN_eq : N = 2 * a * b ^ 2 * k ^ 2)
    (hN1_le : N + 1 ≤ cardS)
    (hS_ub_q : (cardS : ℚ) ≤
      ∑ y ∈ Finset.range (M / b + 1), (((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) + 1)) :
    False := by
  let q : ℕ := M / b
  have ha_pos_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
  have hb_pos_q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have hsum_eval :
      ∑ y ∈ Finset.range (q + 1), (((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) + 1) =
        ((q : ℚ) + 1) * ((M : ℚ) / (a : ℚ) + 1) -
          ((b : ℚ) / (a : ℚ)) * ((q : ℚ) * ((q : ℚ) + 1) / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h1 : ∑ y ∈ Finset.range (q + 1), ((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) =
        ((q : ℚ) + 1) * ((M : ℚ) / (a : ℚ)) -
          ((b : ℚ) / (a : ℚ)) * (∑ y ∈ Finset.range (q + 1), (y : ℚ)) := by
      have hterm : ∀ y : ℕ, ((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) =
          (M : ℚ) / (a : ℚ) - ((b : ℚ) / (a : ℚ)) * (y : ℚ) := fun y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
      push_cast
      ring
    have hsum_id : ∑ y ∈ Finset.range (q + 1), (y : ℚ) =
        (q : ℚ) * ((q : ℚ) + 1) / 2 := by
      have hnat : ∀ n : ℕ, 2 * ∑ y ∈ Finset.range (n + 1), y = n * (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          linarith [ih]
      have hq2 : (2 : ℚ) * ∑ y ∈ Finset.range (q + 1), (y : ℚ) = (q : ℚ) * ((q : ℚ) + 1) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hnat q
      linarith
    rw [h1, hsum_id]
    push_cast
    ring
  have hq_lb : (M : ℚ) / (b : ℚ) - 1 ≤ (q : ℚ) := by
    have hnat : M < b * (q + 1) := by
      have hdiv := Nat.div_add_mod M b
      have hmod := Nat.mod_lt M (by omega : 0 < b)
      dsimp [q]
      linarith
    have hq_lt : (M : ℚ) < (b : ℚ) * ((q : ℚ) + 1) := by exact_mod_cast hnat
    rw [sub_le_iff_le_add, div_le_iff₀ hb_pos_q]
    linarith
  have hq_ub : (q : ℚ) ≤ (M : ℚ) / (b : ℚ) := by
    rw [le_div_iff₀ hb_pos_q]
    exact_mod_cast Nat.div_mul_le_self M b
  have hmul := mul_le_mul_of_nonneg_left hS_ub_q (by positivity : 0 ≤ 2 * (a : ℚ) * (b : ℚ))
  change 2 * (a : ℚ) * (b : ℚ) * (cardS : ℚ) ≤
    2 * (a : ℚ) * (b : ℚ) * ∑ y ∈ Finset.range (q + 1),
      (((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) + 1) at hmul
  rw [hsum_eval] at hmul
  have h2ab_eq :
      2 * (a : ℚ) * (b : ℚ) * (((q : ℚ) + 1) * ((M : ℚ) / (a : ℚ) + 1) -
        ((b : ℚ) / (a : ℚ)) * ((q : ℚ) * ((q : ℚ) + 1) / 2)) =
        (b : ℚ) * ((q : ℚ) + 1) * (2 * (M : ℚ) - (b : ℚ) * (q : ℚ)) +
          2 * (a : ℚ) * (b : ℚ) * ((q : ℚ) + 1) := by
    field_simp [ha_pos_q.ne']
    ring
  rw [h2ab_eq] at hmul
  have hbq_lb : (M : ℚ) - (b : ℚ) ≤ (b : ℚ) * (q : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hq_lb hb_pos_q.le
    have hbb : (b : ℚ) * ((M : ℚ) / (b : ℚ) - 1) = (M : ℚ) - (b : ℚ) := by
      rw [mul_sub, mul_div_cancel₀ _ hb_pos_q.ne', mul_one]
    linarith
  have hbq_ub : (b : ℚ) * (q : ℚ) ≤ (M : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hq_ub hb_pos_q.le
    have hbb : (b : ℚ) * ((M : ℚ) / (b : ℚ)) = (M : ℚ) :=
      mul_div_cancel₀ _ hb_pos_q.ne'
    linarith
  have hterm1 : (b : ℚ) * ((q : ℚ) + 1) * (2 * (M : ℚ) - (b : ℚ) * (q : ℚ)) ≤
      ((M : ℚ) + (b : ℚ)) ^ 2 := by
    have hf1 : (b : ℚ) * ((q : ℚ) + 1) ≤ (M : ℚ) + (b : ℚ) := by linarith
    have hf2 : 2 * (M : ℚ) - (b : ℚ) * (q : ℚ) ≤ (M : ℚ) + (b : ℚ) := by linarith
    have hf1_nn : 0 ≤ (b : ℚ) * ((q : ℚ) + 1) := by positivity
    have hf2_nn : 0 ≤ 2 * (M : ℚ) - (b : ℚ) * (q : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) M]
    calc (b : ℚ) * ((q : ℚ) + 1) * (2 * (M : ℚ) - (b : ℚ) * (q : ℚ))
        ≤ ((M : ℚ) + (b : ℚ)) * ((M : ℚ) + (b : ℚ)) := mul_le_mul hf1 hf2 hf2_nn (by positivity)
      _ = ((M : ℚ) + (b : ℚ)) ^ 2 := by ring
  have hterm2 : 2 * (a : ℚ) * (b : ℚ) * ((q : ℚ) + 1) ≤
      2 * (a : ℚ) * ((M : ℚ) + (b : ℚ)) := by
    have hf1 : (b : ℚ) * ((q : ℚ) + 1) ≤ (M : ℚ) + (b : ℚ) := by linarith
    calc 2 * (a : ℚ) * (b : ℚ) * ((q : ℚ) + 1)
        = 2 * (a : ℚ) * ((b : ℚ) * ((q : ℚ) + 1)) := by ring
      _ ≤ 2 * (a : ℚ) * ((M : ℚ) + (b : ℚ)) :=
          mul_le_mul_of_nonneg_left hf1 (by positivity)
  have hS_q : 2 * (a : ℚ) * (b : ℚ) * (cardS : ℚ) ≤
      ((M : ℚ) + (b : ℚ)) ^ 2 + 2 * (a : ℚ) * ((M : ℚ) + (b : ℚ)) := by linarith
  have hN1_q : 2 * (a : ℚ) * (b : ℚ) * ((N : ℚ) + 1) ≤
      2 * (a : ℚ) * (b : ℚ) * (cardS : ℚ) := by
    have h1 : ((N : ℚ) + 1) ≤ (cardS : ℚ) := by exact_mod_cast hN1_le
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcontra_q : 2 * (a : ℚ) * (b : ℚ) * ((N : ℚ) + 1) ≤
      ((M : ℚ) + (b : ℚ)) ^ 2 + 2 * (a : ℚ) * ((M : ℚ) + (b : ℚ)) :=
    hN1_q.trans hS_q
  have hN_q : (N : ℚ) = 2 * (a : ℚ) * (b : ℚ) ^ 2 * (k : ℚ) ^ 2 := by
    rw [hN_eq]; push_cast; rfl
  have hM_q : (M : ℚ) = 2 * (a : ℚ) * (b : ℚ) * (k : ℚ) + (C0 : ℚ) := by
    rw [hM_eq]; push_cast; rfl
  have ha_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha_pos
  have hb_q : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb_ge2
  have hk_q : 2 * ((C0 : ℚ) + (a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) + 2) = (k : ℚ) := by
    rw [← hk_eq]; push_cast; rfl
  rw [hN_q, hM_q] at hcontra_q
  have hC0_nn : (0 : ℚ) ≤ (C0 : ℚ) := Nat.cast_nonneg C0
  let X : ℚ := 2 * (a : ℚ) * (b : ℚ) * (k : ℚ)
  let Y : ℚ := (C0 : ℚ) + (b : ℚ)
  have hab1 : (2 : ℚ) ≤ (a : ℚ) * (b : ℚ) := by
    calc (2 : ℚ) = 1 * 2 := by norm_num
      _ ≤ (a : ℚ) * (b : ℚ) := mul_le_mul ha_q hb_q (by norm_num) (by linarith)
  have hS_pos : 0 < (C0 : ℚ) + (a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) + 2 := by linarith
  have hX_ge : 8 * ((C0 : ℚ) + (a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) + 2) ≤ X := by
    have h8 : 8 ≤ 2 * (2 * (a : ℚ) * (b : ℚ)) := by linarith
    calc 8 * ((C0 : ℚ) + (a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) + 2)
        ≤ (2 * (2 * (a : ℚ) * (b : ℚ))) * ((C0 : ℚ) + (a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) + 2) :=
          mul_le_mul_of_nonneg_right h8 hS_pos.le
      _ = (2 * (a : ℚ) * (b : ℚ)) * (2 * ((C0 : ℚ) + (a : ℚ) + (b : ℚ) + (a : ℚ) * (b : ℚ) + 2)) := by ring
      _ = (2 * (a : ℚ) * (b : ℚ)) * (k : ℚ) := by rw [hk_q]
      _ = X := rfl
  have hY_le : Y ≤ X / 8 := by dsimp [Y]; linarith
  have ha_le : (a : ℚ) ≤ X / 8 := by linarith
  have hLHS_ge : 2 * X ^ 2 + 2 * (a : ℚ) * (b : ℚ) ≤
      2 * (a : ℚ) * (b : ℚ) * (2 * (a : ℚ) * (b : ℚ) ^ 2 * (k : ℚ) ^ 2 + 1) := by
    have hid : 2 * (a : ℚ) * (b : ℚ) * (2 * (a : ℚ) * (b : ℚ) ^ 2 * (k : ℚ) ^ 2 + 1) =
        (b : ℚ) * X ^ 2 + 2 * (a : ℚ) * (b : ℚ) := by dsimp [X]; ring
    rw [hid]
    have hmul : 2 * X ^ 2 ≤ (b : ℚ) * X ^ 2 := mul_le_mul_of_nonneg_right hb_q (sq_nonneg X)
    linarith
  have hRHS_lt : (X + Y) ^ 2 + 2 * (a : ℚ) * (X + Y) < 2 * X ^ 2 + 2 * (a : ℚ) * (b : ℚ) := by
    have hX_pos : 0 ≤ X := by linarith
    have hY_nn : 0 ≤ Y := by dsimp [Y]; linarith
    have hXY1 : 2 * X * Y ≤ 2 * X * (X / 8) := by gcongr
    have hXY2 : Y ^ 2 ≤ (X / 8) ^ 2 := by gcongr
    have haX : 2 * (a : ℚ) * (X + Y) ≤ 2 * (X / 8) * (X + X / 8) := by gcongr
    have hexp : (X + Y) ^ 2 + 2 * (a : ℚ) * (X + Y) =
        X ^ 2 + 2 * X * Y + Y ^ 2 + 2 * (a : ℚ) * (X + Y) := by ring
    have hcomb : X ^ 2 + 2 * X * (X / 8) + (X / 8) ^ 2 + 2 * (X / 8) * (X + X / 8) =
        (99 / 64) * X ^ 2 := by ring
    have h99 : (99 / 64) * X ^ 2 ≤ 2 * X ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg X)
    linarith
  have hcontra_XY : 2 * (a : ℚ) * (b : ℚ) * (2 * (a : ℚ) * (b : ℚ) ^ 2 * (k : ℚ) ^ 2 + 1) ≤
      (X + Y) ^ 2 + 2 * (a : ℚ) * (X + Y) := by
    have hXY_eq : X + Y = 2 * (a : ℚ) * (b : ℚ) * (k : ℚ) + (C0 : ℚ) + (b : ℚ) := by
      dsimp [X, Y]; ring
    rw [hXY_eq]
    exact hcontra_q
  linarith

private lemma parabolic_B_eq_one
    (e : ℕ × ℕ ≃ ℕ) {A B C D E h0 : ℤ}
    (hA_pos : 1 ≤ A) (hB_pos : 1 ≤ B) (hB2_eq : B ^ 2 = A * C)
    (hrep : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2 +
        D * (x : ℤ) + E * (y : ℤ) + 2 * h0) :
    B = 1 := by
  by_contra hB_ne1
  have hB2 : 2 ≤ B := by omega
  let a : ℕ := A.toNat
  let b : ℕ := B.toNat
  have ha_Z : (a : ℤ) = A := Int.toNat_of_nonneg (by omega)
  have hb_Z : (b : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hb_ge2 : 2 ≤ b := by omega
  let C0 : ℕ := D.natAbs + a * E.natAbs + 2 * a * h0.natAbs + 1
  let k : ℕ := 2 * (C0 + a + b + a * b + 2)
  let N : ℕ := 2 * a * b ^ 2 * k ^ 2
  let M : ℕ := 2 * a * b * k + C0
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => a * p.1 + b * p.2 ≤ M)
  have hS_sup : ∀ p : ℕ × ℕ, e p ≤ N → p ∈ S := by
    intro ⟨x, y⟩ hep
    have h2a_eq :
        2 * (a : ℤ) * (e (x, y) : ℤ) =
          (A * (x : ℤ) + B * (y : ℤ)) ^ 2 + A * D * (x : ℤ) +
            A * E * (y : ℤ) + 2 * A * h0 := by
      have h1 := hrep x y
      have h2 : A * C = B ^ 2 := hB2_eq.symm
      calc 2 * (a : ℤ) * (e (x, y) : ℤ)
          = A * (2 * (e (x, y) : ℤ)) := by rw [ha_Z]; ring
        _ = A * (A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2 +
              D * (x : ℤ) + E * (y : ℤ) + 2 * h0) := by rw [h1]
        _ = (A * (x : ℤ) + B * (y : ℤ)) ^ 2 + (A * C - B ^ 2) * (y : ℤ) ^ 2 +
              A * D * (x : ℤ) + A * E * (y : ℤ) + 2 * A * h0 := by ring
        _ = (A * (x : ℤ) + B * (y : ℤ)) ^ 2 + A * D * (x : ℤ) +
              A * E * (y : ℤ) + 2 * A * h0 := by rw [h2, sub_self, zero_mul, add_zero]
    let u : ℕ := a * x + b * y
    have hu_Z : (u : ℤ) = A * (x : ℤ) + B * (y : ℤ) := by
      dsimp [u]; rw [ha_Z, hb_Z]
    have hADx : -(|D| * (u : ℤ)) ≤ A * D * (x : ℤ) := by
      have h1 : A * (x : ℤ) ≤ (u : ℤ) := by
        rw [hu_Z]
        have hBy : (0 : ℤ) ≤ B * (y : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg y)
        linarith
      have h2 : -|D| ≤ D := neg_abs_le D
      have hAx_nn : 0 ≤ A * (x : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg x)
      have h3 : -|D| * (A * (x : ℤ)) ≤ D * (A * (x : ℤ)) :=
        mul_le_mul_of_nonneg_right h2 hAx_nn
      have h4 : -(|D| * (u : ℤ)) ≤ -(|D| * (A * (x : ℤ))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left h1 (abs_nonneg D))
      have h3' : -(|D| * (A * (x : ℤ))) ≤ A * D * (x : ℤ) := by linarith [h3]
      exact h4.trans h3'
    have hAEy : -(A * |E| * (u : ℤ)) ≤ A * E * (y : ℤ) := by
      have h1 : B * (y : ℤ) ≤ (u : ℤ) := by
        rw [hu_Z]
        have hAx : (0 : ℤ) ≤ A * (x : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg x)
        linarith
      have hy_By : (y : ℤ) ≤ B * (y : ℤ) := by
        have hmul := mul_le_mul_of_nonneg_right hB_pos (Nat.cast_nonneg (α := ℤ) y)
        simpa using hmul
      have h2 : (y : ℤ) ≤ (u : ℤ) := hy_By.trans h1
      have h3 : -|E| ≤ E := neg_abs_le E
      have hAy_nn : 0 ≤ A * (y : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg y)
      have h4 : -|E| * (A * (y : ℤ)) ≤ E * (A * (y : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 hAy_nn
      have h5 : -(A * |E| * (u : ℤ)) ≤ -(A * |E| * (y : ℤ)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by omega) (abs_nonneg E)))
      have h4' : -(A * |E| * (y : ℤ)) ≤ A * E * (y : ℤ) := by linarith [h4]
      exact h5.trans h4'
    have h2Ah0 : -(2 * A * |h0|) ≤ 2 * A * h0 := by
      have h1 : -|h0| ≤ h0 := neg_abs_le h0
      have h2A_nn : (0 : ℤ) ≤ 2 * A := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 h2A_nn
      linarith
    have hu_le : u ≤ M := by
      by_contra hgt
      have hu_gt : M + 1 ≤ u := by omega
      have hu_ge_C0 : (C0 : ℤ) ≤ (u : ℤ) := by
        have : C0 ≤ M + 1 := by dsimp [M]; omega
        exact_mod_cast (this.trans hu_gt)
      have hC0_Z : (C0 : ℤ) = |D| + A * |E| + 2 * A * |h0| + 1 := by
        dsimp [C0]; push_cast; rw [ha_Z]
      have h2Ah0_u : -(2 * A * |h0| * (u : ℤ)) ≤ -(2 * A * |h0|) := by
        have hu1 : (1 : ℤ) ≤ (u : ℤ) := by
          have : 1 ≤ C0 := by dsimp [C0]; omega
          have hC1 : (1 : ℤ) ≤ (C0 : ℤ) := by exact_mod_cast this
          exact hC1.trans hu_ge_C0
        have hnn : (0 : ℤ) ≤ 2 * A * |h0| := mul_nonneg (by omega) (abs_nonneg h0)
        have hmul := mul_le_mul_of_nonneg_left hu1 hnn
        linarith
      have hquad_lb : ((u : ℤ) - (C0 : ℤ)) * (u : ℤ) < 2 * (a : ℤ) * (e (x, y) : ℤ) := by
        have hsum : ((u : ℤ) - (C0 : ℤ)) * (u : ℤ) =
            (u : ℤ) ^ 2 - |D| * (u : ℤ) - A * |E| * (u : ℤ) -
              2 * A * |h0| * (u : ℤ) - (u : ℤ) := by
          rw [hC0_Z]; ring
        have hu_pos : (0 : ℤ) < (u : ℤ) := by
          have : 0 < M + 1 := Nat.succ_pos M
          exact_mod_cast (this.trans_le hu_gt)
        rw [h2a_eq, ← hu_Z, hsum]
        linarith
      have hM_lb : (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) ^ 2 < ((u : ℤ) - (C0 : ℤ)) * (u : ℤ) := by
        have hMC0 : 2 * (a : ℤ) * (b : ℤ) * (k : ℤ) < (u : ℤ) - (C0 : ℤ) := by
          have hM_Z : (M : ℤ) = 2 * (a : ℤ) * (b : ℤ) * (k : ℤ) + (C0 : ℤ) := by
            simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have huM : (M : ℤ) + 1 ≤ (u : ℤ) := by exact_mod_cast hu_gt
          linarith
        have h1 : 2 * (a : ℤ) * (b : ℤ) * (k : ℤ) < (u : ℤ) := by
          have hC0_nn : (0 : ℤ) ≤ (C0 : ℤ) := Nat.cast_nonneg C0
          linarith
        have hnn : (0 : ℤ) ≤ 2 * (a : ℤ) * (b : ℤ) * (k : ℤ) := by positivity
        have hmul1 : (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) * (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) <
            ((u : ℤ) - (C0 : ℤ)) * (u : ℤ) := by
          have hle1 : (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) * (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) ≤
              ((u : ℤ) - (C0 : ℤ)) * (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) :=
            mul_le_mul_of_nonneg_right hMC0.le hnn
          have hlt2 : ((u : ℤ) - (C0 : ℤ)) * (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) <
              ((u : ℤ) - (C0 : ℤ)) * (u : ℤ) :=
            mul_lt_mul_of_pos_left h1 (by linarith)
          exact lt_of_le_of_lt hle1 hlt2
        simpa [sq] using hmul1
      have h2ae_ub : 2 * (a : ℤ) * (e (x, y) : ℤ) ≤ (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) ^ 2 := by
        have hep_Z : (e (x, y) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hep
        have hN_Z : 2 * (a : ℤ) * (N : ℤ) = (2 * (a : ℤ) * (b : ℤ) * (k : ℤ)) ^ 2 := by
          dsimp [N]; ring
        have hmul := mul_le_mul_of_nonneg_left hep_Z (by positivity : (0 : ℤ) ≤ 2 * (a : ℤ))
        linarith
      linarith
    have hx_le_M : x ≤ M := by
      have : x ≤ a * x + b * y := by
        calc x = 1 * x := (one_mul x).symm
          _ ≤ a * x := Nat.mul_le_mul_right x ha_pos
          _ ≤ a * x + b * y := Nat.le_add_right _ _
      exact this.trans hu_le
    have hy_le_M : y ≤ M := by
      have : y ≤ a * x + b * y := by
        calc y = 1 * y := (one_mul y).symm
          _ ≤ b * y := Nat.mul_le_mul_right y (by omega)
          _ ≤ a * x + b * y := Nat.le_add_left _ _
      exact this.trans hu_le
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le hx_le_M, Nat.lt_succ_of_le hy_le_M⟩, hu_le⟩
  have hN1_le : N + 1 ≤ S.card := add_one_le_card_of_nat_bijection e N S hS_sup
  have hS_ub : S.card ≤ ∑ y ∈ Finset.range (M / b + 1), ((M - b * y) / a + 1) := by
    have hsub : S ⊆ (Finset.range (M / b + 1)).biUnion
        (fun y => (Finset.range ((M - b * y) / a + 1)).image (fun x => (x, y))) := by
      intro ⟨x, y⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hxy : a * x + b * y ≤ M := hp.2
      have hy_le : y ≤ M / b := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by
        have hcomm : y * b = b * y := mul_comm y b
        omega)
      have hx_le : x ≤ (M - b * y) / a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by
        have hcomm : x * a = a * x := mul_comm x a
        omega)
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_range.mpr (Nat.lt_succ_of_le hy_le), ?_⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (Nat.lt_succ_of_le hx_le), rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum (fun y _ => Finset.card_image_le.trans_eq (Finset.card_range _))
  have hS_ub_q : (S.card : ℚ) ≤
      ∑ y ∈ Finset.range (M / b + 1), (((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) + 1) := by
    have h1 : (S.card : ℚ) ≤
        ∑ y ∈ Finset.range (M / b + 1), (((M - b * y) / a + 1 : ℕ) : ℚ) := by
      exact_mod_cast hS_ub
    refine h1.trans (Finset.sum_le_sum (fun y hy => ?_))
    have hy_le : y ≤ M / b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    have hby_le : b * y ≤ M := by
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp hy_le
      linarith [mul_comm b y]
    have hdiv_q : (((M - b * y) / a : ℕ) : ℚ) ≤ ((M : ℚ) - (b : ℚ) * (y : ℚ)) / (a : ℚ) := by
      have ha_pos_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
      rw [le_div_iff₀ ha_pos_q]
      have hnat : ((M - b * y) / a) * a ≤ M - b * y := Nat.div_mul_le_self (M - b * y) a
      have hnat_q : (((M - b * y) / a : ℕ) : ℚ) * (a : ℚ) ≤ ((M - b * y : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hby_le] at hnat_q
      push_cast at hnat_q ⊢
      exact hnat_q
    push_cast
    linarith
  exact False.elim
    (parabolic_card_contradiction a b C0 k M N S.card ha_pos hb_ge2 rfl rfl rfl hN1_le hS_ub_q)

private lemma cantor_coeffs_of_unit_parabolic
    (e : ℕ × ℕ ≃ ℕ) {D E h0 : ℤ}
    (hrep : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      1 * (x : ℤ) ^ 2 + 2 * 1 * (x : ℤ) * (y : ℤ) + 1 * (y : ℤ) ^ 2 +
        D * (x : ℤ) + E * (y : ℤ) + 2 * h0) :
    h0 = 0 ∧ ((D = 3 ∧ E = 1) ∨ (D = 1 ∧ E = 3)) := by
  have hDE_odd : D % 2 ≠ 0 ∧ E % 2 ≠ 0 := by
    have h10 := hrep 1 0
    have h01 := hrep 0 1
    omega
  have hD_pos : 1 ≤ D := by
    by_contra hle
    have hD_neg : D ≤ -1 := by omega
    let x0 : ℕ := (-D).toNat
    have hx0 : (x0 : ℤ) = -D := Int.toNat_of_nonneg (by omega)
    have heq : e (x0, 0) = e (0, 0) := by
      have h1 := hrep x0 0
      have h2 := hrep 0 0
      have h1' : 2 * (e (x0, 0) : ℤ) = 2 * h0 := by
        rw [h1, hx0]; ring
      omega
    have hp := e.injective heq
    have hx0_zero : x0 = 0 := congrArg Prod.fst hp
    omega
  have hE_pos : 1 ≤ E := by
    by_contra hle
    have hE_neg : E ≤ -1 := by omega
    let y0 : ℕ := (-E).toNat
    have hy0 : (y0 : ℤ) = -E := Int.toNat_of_nonneg (by omega)
    have heq : e (0, y0) = e (0, 0) := by
      have h1 := hrep 0 y0
      have h2 := hrep 0 0
      have h1' : 2 * (e (0, y0) : ℤ) = 2 * h0 := by
        rw [h1, hy0]; ring
      omega
    have hp := e.injective heq
    have hy0_zero : y0 = 0 := congrArg Prod.snd hp
    omega
  have hh0_nn : 0 ≤ h0 := by
    have h00 := hrep 0 0
    omega
  have hDE_ne : D ≠ E := by
    intro hDE_eq
    have heq : e (1, 0) = e (0, 1) := by
      have h1 := hrep 1 0
      have h2 := hrep 0 1
      rw [hDE_eq] at h1 h2
      omega
    have hp := e.injective heq
    exact absurd (congrArg Prod.fst hp) (by decide)
  have hxy_le_one_of_le_two : ∀ x y : ℕ, e (x, y) ≤ 2 → x + y ≤ 1 := by
    intro x y hep
    by_contra hge2
    have hz := hrep x y
    have hDx : (x : ℤ) ≤ D * (x : ℤ) := by
      have := mul_le_mul_of_nonneg_right hD_pos (Nat.cast_nonneg (α := ℤ) x)
      simpa using this
    have hEy : (y : ℤ) ≤ E * (y : ℤ) := by
      have := mul_le_mul_of_nonneg_right hE_pos (Nat.cast_nonneg (α := ℤ) y)
      simpa using this
    have hs_ge2 : (2 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by
      exact_mod_cast (by omega : 2 ≤ x + y)
    have hsq_ge4 : (4 : ℤ) ≤ ((x : ℤ) + (y : ℤ)) ^ 2 := by
      calc (4 : ℤ) = 2 * 2 := by norm_num
        _ ≤ ((x : ℤ) + (y : ℤ)) * ((x : ℤ) + (y : ℤ)) :=
            mul_le_mul hs_ge2 hs_ge2 (by norm_num) (by linarith)
        _ = ((x : ℤ) + (y : ℤ)) ^ 2 := by ring
    have hexp : 1 * (x : ℤ) ^ 2 + 2 * 1 * (x : ℤ) * (y : ℤ) + 1 * (y : ℤ) ^ 2 =
        ((x : ℤ) + (y : ℤ)) ^ 2 := by ring
    have hep_Z : (e (x, y) : ℤ) ≤ 2 := by exact_mod_cast hep
    linarith
  have hD_le4 : D ≤ 4 := by
    by_contra hgt
    have hD5 : 5 ≤ D := by omega
    let S1 : Finset (ℕ × ℕ) := {(0, 0), (0, 1)}
    have hS1_sup : ∀ p : ℕ × ℕ, e p ≤ 2 → p ∈ S1 := by
      intro ⟨x, y⟩ hep
      have hxy1 := hxy_le_one_of_le_two x y hep
      rcases (by omega : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [S1]
      · simp [S1]
      · have h10 := hrep 1 0
        have hep_Z : (e (1, 0) : ℤ) ≤ 2 := by exact_mod_cast hep
        omega
    have h3 : 3 ≤ S1.card := add_one_le_card_of_nat_bijection e 2 S1 hS1_sup
    have h2 : S1.card ≤ 2 := Finset.card_le_two
    omega
  have hE_le4 : E ≤ 4 := by
    by_contra hgt
    have hE5 : 5 ≤ E := by omega
    let S1 : Finset (ℕ × ℕ) := {(0, 0), (1, 0)}
    have hS1_sup : ∀ p : ℕ × ℕ, e p ≤ 2 → p ∈ S1 := by
      intro ⟨x, y⟩ hep
      have hxy1 := hxy_le_one_of_le_two x y hep
      rcases (by omega : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [S1]
      · have h01 := hrep 0 1
        have hep_Z : (e (0, 1) : ℤ) ≤ 2 := by exact_mod_cast hep
        omega
      · simp [S1]
    have h3 : 3 ≤ S1.card := add_one_le_card_of_nat_bijection e 2 S1 hS1_sup
    have h2 : S1.card ≤ 2 := Finset.card_le_two
    omega
  have hh0_zero : h0 = 0 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective 0
    have hz := hrep x y
    rw [hxy] at hz
    push_cast at hz
    have hsq : 0 ≤ 1 * (x : ℤ) ^ 2 + 2 * 1 * (x : ℤ) * (y : ℤ) + 1 * (y : ℤ) ^ 2 := by
      have : 1 * (x : ℤ) ^ 2 + 2 * 1 * (x : ℤ) * (y : ℤ) + 1 * (y : ℤ) ^ 2 =
          ((x : ℤ) + (y : ℤ)) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    have hDx : 0 ≤ D * (x : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg x)
    have hEy : 0 ≤ E * (y : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg y)
    linarith
  exact ⟨hh0_zero, by omega⟩

private lemma two_mul_eq_of_eval_nat
    (f g : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2)
    (heq_eval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] (2 * f) =
      MvPolynomial.eval ![(x : ℝ), (y : ℝ)] g) :
    2 * f = g := by
  have h2f_deg : (2 * f).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC2 : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (2 : ℝ) :=
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2).symm
    have h20 : (2 : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
      rw [hC2, MvPolynomial.totalDegree_C]
    omega
  have hc00 : (2 * f).coeff m00 = g.coeff m00 := by
    have h0 := heq_eval 0 0
    rw [eval_eq_quadratic_of_totalDegree_le_two h2f_deg,
      eval_eq_quadratic_of_totalDegree_le_two hg] at h0
    simpa using h0
  have h10_eval := heq_eval 1 0
  have h20_eval := heq_eval 2 0
  have h01_eval := heq_eval 0 1
  have h02_eval := heq_eval 0 2
  have h11_eval := heq_eval 1 1
  rw [eval_eq_quadratic_of_totalDegree_le_two h2f_deg,
    eval_eq_quadratic_of_totalDegree_le_two hg] at h10_eval h20_eval h01_eval h02_eval h11_eval
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h10_eval h20_eval h01_eval h02_eval h11_eval
  have hc20 : (2 * f).coeff m20 = g.coeff m20 := by linarith
  have hc10 : (2 * f).coeff m10 = g.coeff m10 := by linarith
  have hc02 : (2 * f).coeff m02 = g.coeff m02 := by linarith
  have hc01 : (2 * f).coeff m01 = g.coeff m01 := by linarith
  have hc11 : (2 * f).coeff m11 = g.coeff m11 := by linarith
  exact mvPolynomial_eq_of_coeffs_le_two h2f_deg hg hc00 hc10 hc01 hc20 hc11 hc02

/-- **Unconditional Parabolic & Degenerate Fueter–Pólya Theorem**: every real polynomial
`f : MvPolynomial (Fin 2) ℝ` of `totalDegree ≤ 2` whose quadratic part is parabolic or degenerate
(`4 * f_{2,0} * f_{0,2} = f_{1,1}^2` or `f_{2,0} = 0 ∨ f_{0,2} = 0`) and which realizes a
bijection `e : ℕ × ℕ ≃ ℕ` MUST be one of the two Cantor pairing polynomials. -/
theorem pairingUnique_of_parabolic_totalDegree_le_two
    (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ 2)
    (hpara : 4 * f.coeff m20 * f.coeff m02 = f.coeff m11 ^ 2 ∨
      f.coeff m20 = 0 ∨ f.coeff m02 = 0)
    (e : ℕ × ℕ ≃ ℕ)
    (he : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∨
      2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        MvPolynomial.X 0 + 3 * MvPolynomial.X 1 := by
  obtain ⟨A, B, C, D, E, h0, hA, hB, hC, hD, hE, hh0, hA0, hC0, hh00, hD0, hE0, hrep⟩ :=
    halfIntQuad_of_nat_bijection hf e he
  have hswap : ∃ e' : ℕ × ℕ ≃ ℕ, (∀ x y : ℕ, 2 * (e' (x, y) : ℤ) =
      C * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + A * (y : ℤ) ^ 2 +
        E * (x : ℤ) + D * (y : ℤ) + 2 * h0) := by
    refine ⟨(Equiv.prodComm ℕ ℕ).trans e, fun x y => ?_⟩
    simpa [Equiv.trans_apply, Equiv.prodComm_apply] using
      (by
        have h := hrep y x
        linarith [h])
  have hnot_A0 : A = 0 → False := by
    intro hA_eq
    by_cases hB0 : B = 0
    · by_cases hC_eq : C = 0
      · exact not_nat_bijection_of_A_zero_B_zero_C_zero e (h0 := h0) (hD0 hA_eq) (hE0 hC_eq) (fun x y => by
          have h := hrep x y
          rw [hA_eq, hB0, hC_eq] at h
          ring_nf at h ⊢
          exact h)
      · exact not_nat_bijection_of_linear_strip e (fun p => (p.2, p.1))
          (fun p1 p2 hp => Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
          (D.natAbs + 1)
          (fun K => C.toNat * K ^ 2 + E.natAbs * K + h0.natAbs + 1)
          (fun K y0 t hy0 => by
            have hz := hrep t y0
            rw [hA_eq, hB0] at hz
            simp only [zero_mul, mul_zero, zero_add, add_zero] at hz
            have hC_toNat : (C.toNat : ℤ) = C := Int.toNat_of_nonneg hC0
            have hD_abs : (D.natAbs : ℤ) = |D| := Int.natCast_natAbs D
            have hE_abs : (E.natAbs : ℤ) = |E| := Int.natCast_natAbs E
            have hh0_abs : (h0.natAbs : ℤ) = |h0| := Int.natCast_natAbs h0
            have hy_le : (y0 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hy0.le
            have hCy : C * (y0 : ℤ) ^ 2 ≤ C * (K : ℤ) ^ 2 := by gcongr
            have hDt : D * (t : ℤ) ≤ |D| * (t : ℤ) :=
              mul_le_mul_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg t)
            have hEy : E * (y0 : ℤ) ≤ |E| * (K : ℤ) := by
              calc E * (y0 : ℤ) ≤ |E| * (y0 : ℤ) :=
                    mul_le_mul_of_nonneg_right (le_abs_self E) (Nat.cast_nonneg y0)
                _ ≤ |E| * (K : ℤ) := mul_le_mul_of_nonneg_left hy_le (abs_nonneg E)
            have h2 : 2 * (e (t, y0) : ℤ) ≤
                2 * (((D.natAbs + 1 : ℕ) : ℤ) * (t : ℤ) +
                  ((C.toNat * K ^ 2 + E.natAbs * K + h0.natAbs + 1 : ℕ) : ℤ)) := by
              push_cast
              rw [hC_toNat]
              have hCK2 : 0 ≤ C * (K : ℤ) ^ 2 := mul_nonneg hC0 (sq_nonneg _)
              have hDt_nn : 0 ≤ |D| * (t : ℤ) := mul_nonneg (abs_nonneg D) (Nat.cast_nonneg t)
              have hEK : 0 ≤ |E| * (K : ℤ) := mul_nonneg (abs_nonneg E) (Nat.cast_nonneg K)
              linarith [hz, hCy, hDt, hEy, le_abs_self h0, Nat.cast_nonneg (α := ℤ) t, hCK2, hDt_nn, hEK, abs_nonneg h0]
            dsimp
            exact_mod_cast (by linarith [h2] :
              (e (t, y0) : ℤ) ≤ (((D.natAbs + 1 : ℕ) : ℤ) * (t : ℤ) +
                ((C.toNat * K ^ 2 + E.natAbs * K + h0.natAbs + 1 : ℕ) : ℤ))))
    · exact not_nat_bijection_of_A_zero_B_ne_zero e hB0 hC0 (hD0 hA_eq) hh00 (fun x y => by
        have h := hrep x y
        rw [hA_eq, zero_mul, zero_add] at h
        linarith)
  have hnot_C0 : C = 0 → False := by
    intro hC_eq
    obtain ⟨e', he'⟩ := hswap
    by_cases hB0 : B = 0
    · by_cases hA_eq : A = 0
      · exact hnot_A0 hA_eq
      · exact not_nat_bijection_of_linear_strip e' (fun p => (p.2, p.1))
          (fun p1 p2 hp => Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
          (E.natAbs + 1)
          (fun K => A.toNat * K ^ 2 + D.natAbs * K + h0.natAbs + 1)
          (fun K y0 t hy0 => by
            have hz := he' t y0
            rw [hC_eq, hB0] at hz
            simp only [zero_mul, mul_zero, zero_add, add_zero] at hz
            have hA_toNat : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA0
            have hD_abs : (D.natAbs : ℤ) = |D| := Int.natCast_natAbs D
            have hE_abs : (E.natAbs : ℤ) = |E| := Int.natCast_natAbs E
            have hh0_abs : (h0.natAbs : ℤ) = |h0| := Int.natCast_natAbs h0
            have hy_le : (y0 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hy0.le
            have hAy : A * (y0 : ℤ) ^ 2 ≤ A * (K : ℤ) ^ 2 := by gcongr
            have hEt : E * (t : ℤ) ≤ |E| * (t : ℤ) :=
              mul_le_mul_of_nonneg_right (le_abs_self E) (Nat.cast_nonneg t)
            have hDy : D * (y0 : ℤ) ≤ |D| * (K : ℤ) := by
              calc D * (y0 : ℤ) ≤ |D| * (y0 : ℤ) :=
                    mul_le_mul_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg y0)
                _ ≤ |D| * (K : ℤ) := mul_le_mul_of_nonneg_left hy_le (abs_nonneg D)
            have h2 : 2 * (e' (t, y0) : ℤ) ≤
                2 * (((E.natAbs + 1 : ℕ) : ℤ) * (t : ℤ) +
                  ((A.toNat * K ^ 2 + D.natAbs * K + h0.natAbs + 1 : ℕ) : ℤ)) := by
              push_cast
              rw [hA_toNat]
              have hAK2 : 0 ≤ A * (K : ℤ) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
              have hEt_nn : 0 ≤ |E| * (t : ℤ) := mul_nonneg (abs_nonneg E) (Nat.cast_nonneg t)
              have hDK : 0 ≤ |D| * (K : ℤ) := mul_nonneg (abs_nonneg D) (Nat.cast_nonneg K)
              linarith [hz, hAy, hEt, hDy, le_abs_self h0, Nat.cast_nonneg (α := ℤ) t, hAK2, hEt_nn, hDK, abs_nonneg h0]
            dsimp
            exact_mod_cast (by linarith [h2] :
              (e' (t, y0) : ℤ) ≤ (((E.natAbs + 1 : ℕ) : ℤ) * (t : ℤ) +
                ((A.toNat * K ^ 2 + D.natAbs * K + h0.natAbs + 1 : ℕ) : ℤ))))
    · exact not_nat_bijection_of_A_zero_B_ne_zero e' hB0 hA0 (hE0 hC_eq) hh00 (fun x y => by
        have h := he' x y
        rw [hC_eq, zero_mul, zero_add] at h
        linarith)
  have hA_pos : 1 ≤ A := by
    have hAne : A ≠ 0 := hnot_A0
    omega
  have hC_pos : 1 ≤ C := by
    have hCne : C ≠ 0 := hnot_C0
    omega
  have hB2_eq : B ^ 2 = A * C := by
    rcases hpara with hdisc | h20 | h02
    · have hreal : ((B ^ 2 : ℤ) : ℝ) = ((A * C : ℤ) : ℝ) := by
        push_cast
        rw [hA, hB, hC]
        linarith
      exact_mod_cast hreal
    · exact False.elim (hnot_A0 (by exact_mod_cast (by rw [hA, h20, mul_zero] : (A : ℝ) = 0)))
    · exact False.elim (hnot_C0 (by exact_mod_cast (by rw [hC, h02, mul_zero] : (C : ℝ) = 0)))
  have hB_pos : 1 ≤ B := by
    by_contra hle
    have hB_neg : B ≤ -1 := by
      have hB_ne : B ≠ 0 := by
        intro h0
        rw [h0] at hB2_eq
        nlinarith
      omega
    let b' : ℕ := (-B).toNat
    let a' : ℕ := A.toNat
    have hb' : (b' : ℤ) = -B := Int.toNat_of_nonneg (by omega)
    have ha' : (a' : ℤ) = A := Int.toNat_of_nonneg hA0
    let P : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + b' * p.2, a' * p.2)
    have hP_inj : Function.Injective P := by
      intro ⟨x1, t1⟩ ⟨x2, t2⟩ hp
      have hy : a' * t1 = a' * t2 := congrArg Prod.snd hp
      have ha'_pos : 0 < a' := by omega
      have ht : t1 = t2 := Nat.eq_of_mul_eq_mul_left ha'_pos hy
      subst ht
      have hx : x1 + b' * t1 = x2 + b' * t1 := congrArg Prod.fst hp
      exact Prod.ext (by omega) rfl
    exact not_nat_bijection_of_linear_strip e P hP_inj
      ((A * E - B * D).natAbs + 1)
      (fun K => a' * K ^ 2 + D.natAbs * K + h0.natAbs + 1)
      (fun K x0 t hx0 => by
        have hz := hrep (x0 + b' * t) (a' * t)
        have hzero : A * C - B ^ 2 = 0 := by linarith
        have hident :
            2 * (e (x0 + b' * t, a' * t) : ℤ) =
            A * (x0 : ℤ) ^ 2 + D * (x0 : ℤ) + (A * E - B * D) * (t : ℤ) + 2 * h0 := by
          calc 2 * (e (x0 + b' * t, a' * t) : ℤ)
              = A * (x0 + b' * t : ℤ) ^ 2 + 2 * B * (x0 + b' * t : ℤ) * (a' * t : ℤ) +
                  C * (a' * t : ℤ) ^ 2 + D * (x0 + b' * t : ℤ) + E * (a' * t : ℤ) + 2 * h0 := by
                push_cast at hz; exact hz
            _ = A * (x0 : ℤ) ^ 2 + D * (x0 : ℤ) + (A * E - B * D) * (t : ℤ) + 2 * h0 +
                  (A * C - B ^ 2) * A * (t : ℤ) ^ 2 := by
                rw [hb', ha']; ring
            _ = A * (x0 : ℤ) ^ 2 + D * (x0 : ℤ) + (A * E - B * D) * (t : ℤ) + 2 * h0 := by
                rw [hzero]; ring
        have hx_le : (x0 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hx0.le
        have hAx : A * (x0 : ℤ) ^ 2 ≤ A * (K : ℤ) ^ 2 := by gcongr
        have hDx : D * (x0 : ℤ) ≤ |D| * (K : ℤ) := by
          calc D * (x0 : ℤ) ≤ |D| * (x0 : ℤ) :=
                mul_le_mul_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg x0)
            _ ≤ |D| * (K : ℤ) := mul_le_mul_of_nonneg_left hx_le (abs_nonneg D)
        have hLt : (A * E - B * D) * (t : ℤ) ≤ |A * E - B * D| * (t : ℤ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg t)
        have h2 : 2 * (e (P (x0, t)) : ℤ) ≤
            2 * ((((A * E - B * D).natAbs + 1 : ℕ) : ℤ) * (t : ℤ) +
              ((a' * K ^ 2 + D.natAbs * K + h0.natAbs + 1 : ℕ) : ℤ)) := by
          change 2 * (e (x0 + b' * t, a' * t) : ℤ) ≤ _
          rw [hident]
          push_cast
          rw [ha']
          have hAK2 : 0 ≤ A * (K : ℤ) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
          have hDK : 0 ≤ |D| * (K : ℤ) := mul_nonneg (abs_nonneg D) (Nat.cast_nonneg K)
          have hLt_nn : 0 ≤ |A * E - B * D| * (t : ℤ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg t)
          linarith [hAx, hDx, hLt, le_abs_self h0, Nat.cast_nonneg (α := ℤ) t, hAK2, hDK, hLt_nn, abs_nonneg h0]
        exact_mod_cast (by linarith [h2] :
          (e (P (x0, t)) : ℤ) ≤ (((A * E - B * D).natAbs + 1 : ℕ) : ℤ) * (t : ℤ) +
            ((a' * K ^ 2 + D.natAbs * K + h0.natAbs + 1 : ℕ) : ℤ)))
  have hB_eq_one : B = 1 := parabolic_B_eq_one e hA_pos hB_pos hB2_eq hrep
  have hAC1 : A * C = 1 := by rw [← hB2_eq, hB_eq_one]; norm_num
  have hA1 : A = 1 := by
    have hle : A ≤ 1 := by
      by_contra hgt
      have hA2 : 2 ≤ A := by omega
      have hmul : 2 * 1 ≤ A * C := mul_le_mul hA2 hC_pos (by omega) (by omega)
      omega
    omega
  have hC1 : C = 1 := by rw [hA1, one_mul] at hAC1; exact hAC1
  have hrep1 : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      1 * (x : ℤ) ^ 2 + 2 * 1 * (x : ℤ) * (y : ℤ) + 1 * (y : ℤ) ^ 2 +
        D * (x : ℤ) + E * (y : ℤ) + 2 * h0 := by
    intro x y
    have h := hrep x y
    rw [hA1, hB_eq_one, hC1] at h
    exact h
  obtain ⟨hh0_zero, hDE_cases⟩ := cantor_coeffs_of_unit_parabolic e hrep1
  rcases hDE_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine two_mul_eq_of_eval_nat f _ hf cantor_poly_totalDegree_le_two_left (fun x y => ?_)
    have h1 : MvPolynomial.eval ![(x : ℝ), (y : ℝ)] (2 * f) =
        2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f := by simp
    rw [h1, he x y]
    have hrep_xy := hrep1 x y
    rw [hh0_zero] at hrep_xy
    have hreal : (2 * (e (x, y) : ℝ)) =
        (((x : ℝ) + (y : ℝ)) ^ 2 + 3 * (x : ℝ) + (y : ℝ)) := by
      exact_mod_cast (by linarith :
        2 * (e (x, y) : ℤ) = ((x : ℤ) + (y : ℤ)) ^ 2 + 3 * (x : ℤ) + (y : ℤ))
    rw [hreal]
    simp
  · right
    refine two_mul_eq_of_eval_nat f _ hf cantor_poly_totalDegree_le_two_right (fun x y => ?_)
    have h1 : MvPolynomial.eval ![(x : ℝ), (y : ℝ)] (2 * f) =
        2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f := by simp
    rw [h1, he x y]
    have hrep_xy := hrep1 x y
    rw [hh0_zero] at hrep_xy
    have hreal : (2 * (e (x, y) : ℝ)) =
        (((x : ℝ) + (y : ℝ)) ^ 2 + (x : ℝ) + 3 * (y : ℝ)) := by
      exact_mod_cast (by linarith :
        2 * (e (x, y) : ℤ) = ((x : ℤ) + (y : ℤ)) ^ 2 + (x : ℤ) + 3 * (y : ℤ))
    rw [hreal]
    simp

/-- **Exact non-parabolic frontier collapse of quadratic `PairingUnique`**: for polynomials
`f : MvPolynomial (Fin 2) ℝ` of `totalDegree ≤ 2`, Alpöge's `PairingUnique` reduces equivalently
to the strict non-parabolic, non-degenerate regime (`f_{2,0} ≠ 0 ∧ f_{0,2} ≠ 0 ∧
4 * f_{2,0} * f_{0,2} ≠ f_{1,1}^2`). -/
theorem pairingUnique_totalDegree_le_two_iff_nonparabolic :
    (∀ (f : MvPolynomial (Fin 2) ℝ), f.totalDegree ≤ 2 →
      ∀ (e : ℕ × ℕ ≃ ℕ),
        (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
        2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
            3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∨
          2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
            MvPolynomial.X 0 + 3 * MvPolynomial.X 1) ↔
      (∀ (f : MvPolynomial (Fin 2) ℝ), f.totalDegree ≤ 2 →
        f.coeff m20 ≠ 0 → f.coeff m02 ≠ 0 →
        4 * f.coeff m20 * f.coeff m02 ≠ f.coeff m11 ^ 2 →
        ∀ (e : ℕ × ℕ ≃ ℕ),
          (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
          2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
              3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∨
            2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
              MvPolynomial.X 0 + 3 * MvPolynomial.X 1) := by
  constructor
  · intro h f hf _ _ _ e he
    exact h f hf e he
  · intro h f hf e he
    by_cases hpara : 4 * f.coeff m20 * f.coeff m02 = f.coeff m11 ^ 2 ∨
        f.coeff m20 = 0 ∨ f.coeff m02 = 0
    · exact pairingUnique_of_parabolic_totalDegree_le_two f hf hpara e he
    · push Not at hpara
      exact h f hf hpara.2.1 hpara.2.2 hpara.1 e he

end TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat
