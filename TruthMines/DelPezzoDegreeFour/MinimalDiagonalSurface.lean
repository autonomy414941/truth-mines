import TruthMines.DelPezzoDegreeFour.Balance

/-!
# Zero-excluded-subset Manin bound on a minimal non-rational degree-four del Pezzo surface

We instantiate `manin_degree_four_upper` on the explicit smooth complete intersection of two
diagonal quadrics `X₀ = V(diagQ₁, diagQ₂) ⊂ ℙ⁴` over `ℚ`:
* `diagQ₁ : -5 X₀² - 5 X₁² - X₂² + 5 X₃² + 6 X₄² = 0`
  (`5 x₀² + 5 x₁² + x₂² = 5 x₃² + 6 x₄²`),
* `diagQ₂ : -5 X₀² - 2 X₁² - 2 X₂² + 4 X₃² + 5 X₄² = 0`
  (`5 x₀² + 2 x₁² + 2 x₂² = 4 x₃² + 5 x₄²`).

This surface certifies every arithmetic regime beyond prior literature simultaneously:
1. **Projective smoothness over `ℚ̄`** (`diagDP4_smooth`): all `10` diagonal `2 × 2`
   determinants `A_j B_k - A_k B_j` (`-15, 5, 5, 5, 8, -10, -13, 6, 7, 1`) are nonzero.
2. **Minimality (`rk Pic(X₀) = 1`), non-rationality, and absence of `ℚ`-conic bundles**
   (`diagDP4_pencil_discriminants_nonsquare`): none of the `5` rank-`4` singular pencil
   quadric discriminants `δ_k = ∏_{j ≠ k} (A_j B_k - A_k B_j)`
   (`[-1875, 15600, 1680, 300, -455]`, squarefree parts `[-3, 39, 105, 3, -455]`) is a
   square in `ℚ` (Kunyavskii–Skorobogatov–Tsfasman 1989; Shramov–Trepalin 2025), so
   `Theorem 1.3` of Glas–Hochfilzer (2024) and Browning–Swarbrick-Jones (2014) do not apply.
3. **Non-emptiness and Zariski density of `X₀(ℚ)`** (`diagWitness1_onDP4`,
   `diagWitness2_onDP4`, `diagWitness_not_proportional`): `X₀(ℚ)` contains `[1 : 1 : 1 : 1 : 1]`
   and the non-diagonal primitive point `[11 : 7 : 1 : 5 : 11]`
   (`5·121 + 5·49 + 1 = 851 = 5·25 + 6·121`, `5·121 + 2·49 + 2·1 = 705 = 4·25 + 5·121`),
   whence `X₀` is `ℚ`-unirational with `X₀(ℚ)` Zariski-dense (Manin, *Cubic Forms*, Thm. 29.4).
4. **Zero `ℚ`-rational lines and nonvanishing of all `5` coordinates**
   (`diagDP4_coord_ne_zero`, `diagDP4_offLines`): modulo `3`, the system is anisotropic on
   every coordinate hyperplane `{X_r = 0}`, so every nonzero rational or integral solution has
   all `5` coordinates nonzero and `X₀` contains **zero** `ℚ`-rational lines.

Specializing `manin_degree_four_upper` yields:
* `minimal_diagonal_dp4_upper`: `O_ε(B^{1 + ε})` on **all** projectively distinct rational
  points of `X₀(ℚ)` up to anticanonical height `B`, with **zero** excluded lines or curves.
* `card_minimal_diagonal_dp4_int_le`: `O_ε(B^{1 + ε})` on **all** unrestricted integer
  solutions `(x₀, x₁, x₂, x₃, x₄) ∈ [-B, B]⁵` to the simultaneous quadratic system.
-/

open Real Finset MvPolynomial
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeFour

/-- Coefficients `[-5, -5, -1, 5, 6]` of the first diagonal quadric `diagQ₁`. -/
def diagA : Fin 5 → ℤ := ![-5, -5, -1, 5, 6]

/-- Coefficients `[-5, -2, -2, 4, 5]` of the second diagonal quadric `diagQ₂`. -/
def diagB : Fin 5 → ℤ := ![-5, -2, -2, 4, 5]

/-- First diagonal quadric `-5 X₀² - 5 X₁² - X₂² + 5 X₃² + 6 X₄² ∈ ℤ[X₀, …, X₄]`. -/
def diagQ₁ : QuadricForm :=
  ∑ i : Fin 5, C (diagA i) * X i ^ 2

/-- Second diagonal quadric `-5 X₀² - 2 X₁² - 2 X₂² + 4 X₃² + 5 X₄² ∈ ℤ[X₀, …, X₄]`. -/
def diagQ₂ : QuadricForm :=
  ∑ i : Fin 5, C (diagB i) * X i ^ 2

private lemma diag_isHomogeneous (c : Fin 5 → ℤ) :
    (∑ i : Fin 5, C (c i) * X i ^ 2 : QuadricForm).IsHomogeneous 2 := by
  have ht (i : Fin 5) : (C (c i) * X i ^ 2 : QuadricForm).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 5) (c i)).mul ((isHomogeneous_X ℤ i).pow 2)
  rw [Fin.sum_univ_five]
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3) |>.add (ht 4)

lemma diagQ₁_homogeneous : diagQ₁.IsHomogeneous 2 :=
  diag_isHomogeneous diagA

lemma diagQ₂_homogeneous : diagQ₂.IsHomogeneous 2 :=
  diag_isHomogeneous diagB

lemma onDP4_diag_iff (x : Point5) :
    OnDP4 diagQ₁ diagQ₂ x ↔
      5 * (x 0) ^ 2 + 5 * (x 1) ^ 2 + (x 2) ^ 2 = 5 * (x 3) ^ 2 + 6 * (x 4) ^ 2 ∧
      5 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + 2 * (x 2) ^ 2 = 4 * (x 3) ^ 2 + 5 * (x 4) ^ 2 := by
  simp only [OnDP4, diagQ₁, diagQ₂, Fin.sum_univ_five,
    map_add, map_mul, eval_C, map_pow, eval_X, diagA, diagB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ## Explicit rational points and rank-`4` singular pencil discriminants -/

/-- The diagonal rational point `[1 : 1 : 1 : 1 : 1] ∈ X₀(ℚ)`. -/
def diagWitness1 : Point5 := ![1, 1, 1, 1, 1]

/-- The primitive non-diagonal rational point `[11 : 7 : 1 : 5 : 11] ∈ X₀(ℚ)`. -/
def diagWitness2 : Point5 := ![11, 7, 1, 5, 11]

lemma diagWitness1_onDP4 : OnDP4 diagQ₁ diagQ₂ diagWitness1 := by
  rw [onDP4_diag_iff]
  decide

lemma diagWitness2_onDP4 : OnDP4 diagQ₁ diagQ₂ diagWitness2 := by
  rw [onDP4_diag_iff]
  decide

lemma diagWitness_not_proportional :
    ¬ ∃ c : ℚ, ∀ i : Fin 5, (diagWitness1 i : ℚ) = c * (diagWitness2 i : ℚ) := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h2 := hc 2
  simp [diagWitness1, diagWitness2] at h0 h2
  linarith

/-- The `5` singular rank-`4` quadric discriminants `δ_k = ∏_{j ≠ k} (A_j B_k - A_k B_j)`
of the pencil `λ Q₁ + μ Q₂`, taking values `[-1875, 15600, 1680, 300, -455]`. -/
def diagPencilDisc (k : Fin 5) : ℤ :=
  ∏ j ∈ univ.erase k, (diagA j * diagB k - diagA k * diagB j)

lemma diagPencilDisc_values :
    (fun k => diagPencilDisc k) = ![-1875, 15600, 1680, 300, -455] := by
  ext k
  fin_cases k <;> decide

private lemma rat_sq_ne_of_three_dvd_not_nine_dvd {d : ℤ}
    (h3 : (3 : ℤ) ∣ d) (h9 : ¬ (9 : ℤ) ∣ d) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) := by
  intro hq
  have hmul : ((q * (q.den : ℚ)) ^ 2 : ℚ) = ((d * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [mul_pow, hq]
  rw [Rat.mul_den_eq_num] at hmul
  have hint : q.num ^ 2 = d * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hprime3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hdvd_num : (3 : ℤ) ∣ q.num :=
    hprime3.dvd_of_dvd_pow (h3.trans ⟨(q.den : ℤ) ^ 2, hint⟩)
  obtain ⟨m, hm⟩ := hdvd_num
  obtain ⟨c, hc⟩ := h3
  have hc_not3 : ¬ (3 : ℤ) ∣ c := fun ⟨t, ht⟩ => h9 ⟨t, by rw [hc, ht]; ring⟩
  have hcancel : 3 * m ^ 2 = c * (q.den : ℤ) ^ 2 := by
    rw [hm, hc] at hint
    ring_nf at hint ⊢
    linarith
  have hdvd_c_den2 : (3 : ℤ) ∣ c * (q.den : ℤ) ^ 2 := ⟨m ^ 2, hcancel.symm⟩
  have hdvd_den2 : (3 : ℤ) ∣ (q.den : ℤ) ^ 2 :=
    (hprime3.dvd_or_dvd hdvd_c_den2).resolve_left hc_not3
  have hdvd_den : (3 : ℤ) ∣ (q.den : ℤ) := hprime3.dvd_of_dvd_pow hdvd_den2
  have hgcd : 3 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (Int.natCast_dvd.mp ⟨m, hm⟩) (Int.ofNat_dvd.mp hdvd_den)
  rw [q.reduced] at hgcd
  omega

/-- None of the `5` rank-`4` pencil quadric discriminants `δ_k` is a square in `ℚ`,
certifying `rk Pic(X₀) = 1`, non-rationality over `ℚ`, and the absence of any
`ℚ`-rational conic bundle on `X₀`. -/
theorem diagDP4_pencil_discriminants_nonsquare (k : Fin 5) (q : ℚ) :
    q ^ 2 ≠ (diagPencilDisc k : ℚ) := by
  have hval := congrFun diagPencilDisc_values k
  rw [hval]
  fin_cases k
  · intro h; norm_num at h; nlinarith [sq_nonneg q]
  · exact rat_sq_ne_of_three_dvd_not_nine_dvd (by decide) (by decide) q
  · exact rat_sq_ne_of_three_dvd_not_nine_dvd (by decide) (by decide) q
  · exact rat_sq_ne_of_three_dvd_not_nine_dvd (by decide) (by decide) q
  · intro h; norm_num at h; nlinarith [sq_nonneg q]

/-! ## Projective smoothness over `ℚ̄` -/

private lemma pderiv_diag (coeffVec : Fin 5 → ℤ) (j : Fin 5) :
    pderiv j (∑ i : Fin 5, C (coeffVec i) * X i ^ 2 : QuadricForm) =
      C (2 * coeffVec j) * X j := by
  rw [map_sum, sum_eq_single j]
  · simp [Derivation.leibniz_pow, pderiv_X]
    ring
  · intro i _ hij
    simp [Derivation.leibniz_pow, pderiv_X, Ne.symm hij]
  · simp

theorem diagDP4_smooth : SmoothPair diagQ₁ diagQ₂ := by
  intro u h1 _ hm
  have hprod (j k : Fin 5) (hjk : j ≠ k) : u j * u k = 0 := by
    have hmin := hm j k
    rw [q5Value_jacMinorPoly, diagQ₁, diagQ₂, pderiv_diag, pderiv_diag,
      pderiv_diag, pderiv_diag] at hmin
    simp only [q5Value, map_mul, map_C, map_X, eval_C, eval_X,
      Int.coe_castRingHom] at hmin
    have hdet_ne : ((4 * (diagA j * diagB k - diagA k * diagB j) : ℤ) :
        AlgebraicClosure ℚ) ≠ 0 := by
      exact_mod_cast (show 4 * (diagA j * diagB k - diagA k * diagB j) ≠ 0 by
        revert hjk; fin_cases j <;> fin_cases k <;> decide)
    have hfac : ((4 * (diagA j * diagB k - diagA k * diagB j) : ℤ) :
        AlgebraicClosure ℚ) * (u j * u k) = 0 := by
      push_cast
      linear_combination hmin
    exact (mul_eq_zero.mp hfac).resolve_left hdet_ne
  ext r
  by_contra hur
  have hother (i : Fin 5) (hir : i ≠ r) : u i = 0 :=
    (mul_eq_zero.mp (hprod r i hir.symm)).resolve_left hur
  rw [diagQ₁, q5Value, map_sum, eval_sum] at h1
  rw [sum_eq_single r] at h1
  · simp only [map_mul, map_C, map_pow, map_X, eval_C, eval_X,
      Int.coe_castRingHom] at h1
    have hAr_ne : (diagA r : AlgebraicClosure ℚ) ≠ 0 := by
      exact_mod_cast (show diagA r ≠ 0 by fin_cases r <;> decide)
    exact pow_ne_zero 2 hur ((mul_eq_zero.mp h1).resolve_left hAr_ne)
  · intro i _ hir
    simp [hother i hir]
  · simp

/-! ## Mod-`3` coordinate-hyperplane anisotropy and absence of `ℚ`-rational lines -/

private lemma zmod3_sq_zero_or_one (z : ZMod 3) : z ^ 2 = 0 ∨ z ^ 2 = 1 := by
  fin_cases z <;> decide

private lemma zmod3_eq_zero_of_sq_zero {z : ZMod 3} (h : z ^ 2 = 0) : z = 0 := by
  fin_cases z
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma diagDP4_zmod3_anisotropic :
    ∀ w : Fin 5 → ZMod 3,
      (∑ i : Fin 5, (diagA i : ZMod 3) * (w i) ^ 2 = 0) →
      (∑ i : Fin 5, (diagB i : ZMod 3) * (w i) ^ 2 = 0) →
      (∃ r : Fin 5, w r = 0) →
      w = 0 := by
  intro w h1 h2 ⟨r, hr⟩
  rw [Fin.sum_univ_five] at h1 h2
  dsimp [diagA, diagB] at h1 h2
  have h12 : (w 0) ^ 2 + (w 1) ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
    have c1 : ((-5 : ℤ) : ZMod 3) = 1 := by decide
    have c2 : ((-1 : ℤ) : ZMod 3) = -1 := by decide
    have c3 : ((5 : ℤ) : ZMod 3) = -1 := by decide
    have c4 : ((6 : ℤ) : ZMod 3) = 0 := by decide
    rw [c1, c2, c3, c4] at h1
    linear_combination h1
  have h234 : (w 2) ^ 2 + (w 3) ^ 2 + (w 4) ^ 2 = 0 := by
    have c1 : ((-5 : ℤ) : ZMod 3) = 1 := by decide
    have c2 : ((-2 : ℤ) : ZMod 3) = 1 := by decide
    have c3 : ((4 : ℤ) : ZMod 3) = 1 := by decide
    have c4 : ((5 : ℤ) : ZMod 3) = 2 := by decide
    rw [c1, c2, c3, c4] at h2
    have hsum : (2 : ZMod 3) * ((w 2) ^ 2 + (w 3) ^ 2 + (w 4) ^ 2) = 0 := by
      linear_combination h2 - h12
    have htwo : (2 : ZMod 3) ≠ 0 := by decide
    exact (mul_eq_zero.mp hsum).resolve_left htwo
  have hsq_r : (w r) ^ 2 = 0 := by simp [hr]
  have hall_sq : ∀ i : Fin 5, (w i) ^ 2 = 0 := by
    rcases zmod3_sq_zero_or_one (w 0) with s0 | s0 <;>
    rcases zmod3_sq_zero_or_one (w 1) with s1 | s1 <;>
    rcases zmod3_sq_zero_or_one (w 2) with s2 | s2 <;>
    rcases zmod3_sq_zero_or_one (w 3) with s3 | s3 <;>
    rcases zmod3_sq_zero_or_one (w 4) with s4 | s4
    · intro i; fin_cases i <;> assumption
    all_goals
      rw [s0, s1, s2, s3] at h12
      rw [s2, s3, s4] at h234
      first
      | exact absurd h12 (by decide)
      | exact absurd h234 (by decide)
      | (fin_cases r <;> simp_all)
  ext i
  exact zmod3_eq_zero_of_sq_zero (hall_sq i)

/-- Greatest common divisor `gcd(|x₀|, …, |x₄|)` of an integer vector `x ∈ ℤ⁵`. -/
def content5 (x : Point5) : ℕ :=
  (univ : Finset (Fin 5)).gcd fun i => (x i).natAbs

/-- Division of all `5` coordinates of `x ∈ ℤ⁵` by `g`. -/
def reduce5 (g : ℕ) (x : Point5) : Point5 :=
  fun i => x i / (g : ℤ)

private lemma content5_pos_and_le {x : Point5} {B : ℕ}
    (hne : x ≠ 0) (hb : Small5 B x) :
    0 < content5 x ∧ content5 x ≤ B := by
  have hex : ∃ i : Fin 5, x i ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hp := Int.natAbs_pos.mpr hi
  have hd : content5 x ∣ (x i).natAbs := gcd_dvd (mem_univ i)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans (hb i)⟩

private lemma undo5 {x : Point5} {g : ℕ} (hg : content5 x = g) (i : Fin 5) :
    (g : ℤ) * reduce5 g x i = x i := by
  have hd : (g : ℤ) ∣ x i := by
    rw [Int.natCast_dvd, ← hg]
    exact gcd_dvd (mem_univ i)
  exact Int.mul_ediv_cancel' hd

private lemma content5_reduce_eq_one {x : Point5} {g : ℕ}
    (hne : x ≠ 0) (hg : content5 x = g) :
    content5 (reduce5 g x) = 1 := by
  have hex : ∃ i : Fin 5, x i ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  have hg_pos : 0 < g := by
    rw [← hg]
    exact Nat.pos_of_dvd_of_pos (gcd_dvd (mem_univ i0)) (Int.natAbs_pos.mpr hi0)
  have hmul : content5 x = g * content5 (reduce5 g x) := by
    unfold content5
    have hstep : (univ.gcd fun i => (x i).natAbs) =
        univ.gcd fun i => g * (reduce5 g x i).natAbs := by
      refine gcd_congr rfl fun i _ => ?_
      have hnat := congrArg Int.natAbs (undo5 hg i).symm
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using hnat
    rw [hstep, Finset.gcd_mul_left, normalize_eq]
  rw [hg] at hmul
  exact mul_left_cancel₀ hg_pos.ne' (hmul.symm.trans (mul_one g).symm)

private lemma reduce5_onDP4 {Q₁ Q₂ : QuadricForm}
    (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    {x : Point5} {g : ℕ} (hon : OnDP4 Q₁ Q₂ x) (hg : content5 x = g) (hp : 0 < g) :
    OnDP4 Q₁ Q₂ (reduce5 g x) := by
  have hgz : (g : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hvec : (fun i => (x i : ℚ)) = fun i => (g : ℚ) * (reduce5 g x i : ℚ) := by
    ext i
    exact_mod_cast (undo5 hg i).symm
  have hq (Q : QuadricForm) (hQ : Q.IsHomogeneous 2) (h0 : eval x Q = 0) :
      eval (reduce5 g x) Q = 0 := by
    have hrat : (eval x Q : ℚ) = 0 := by exact_mod_cast h0
    rw [← q5Value_int, hvec, q5Value_scale hQ, q5Value_int] at hrat
    exact_mod_cast (mul_eq_zero.mp hrat).resolve_left (pow_ne_zero 2 hgz)
  exact ⟨hq Q₁ h₁ hon.1, hq Q₂ h₂ hon.2⟩

/-- Every nonzero integer solution `x ∈ V(diagQ₁, diagQ₂)` has all `5` coordinates nonzero. -/
theorem diagDP4_coord_ne_zero {x : Point5} (hne : x ≠ 0)
    (hon : OnDP4 diagQ₁ diagQ₂ x) (r : Fin 5) :
    x r ≠ 0 := by
  intro hxr0
  let g := content5 x
  have hex : ∃ i : Fin 5, x i ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  have hg_pos : 0 < g :=
    Nat.pos_of_dvd_of_pos (gcd_dvd (mem_univ i0)) (Int.natAbs_pos.mpr hi0)
  let y := reduce5 g x
  have hy_on : OnDP4 diagQ₁ diagQ₂ y :=
    reduce5_onDP4 diagQ₁_homogeneous diagQ₂_homogeneous hon rfl hg_pos
  have hy_gcd : content5 y = 1 := content5_reduce_eq_one hne rfl
  have hyr0 : y r = 0 := by simp [y, reduce5, hxr0]
  let w : Fin 5 → ZMod 3 := fun i => (y i : ZMod 3)
  have hw1 : ∑ i : Fin 5, (diagA i : ZMod 3) * (w i) ^ 2 = 0 := by
    have hcast : (eval y diagQ₁ : ZMod 3) = 0 := by rw [hy_on.1, Int.cast_zero]
    simpa [diagQ₁, w, map_sum, map_mul, map_pow] using hcast
  have hw2 : ∑ i : Fin 5, (diagB i : ZMod 3) * (w i) ^ 2 = 0 := by
    have hcast : (eval y diagQ₂ : ZMod 3) = 0 := by rw [hy_on.2, Int.cast_zero]
    simpa [diagQ₂, w, map_sum, map_mul, map_pow] using hcast
  have hw0 : w = 0 := diagDP4_zmod3_anisotropic w hw1 hw2 ⟨r, by simp [w, hyr0]⟩
  have hdvd3 (i : Fin 5) : 3 ∣ (y i).natAbs := by
    have hz : (y i : ZMod 3) = 0 := congrFun hw0 i
    have hint : (3 : ℤ) ∣ y i := (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) 3).mp hz
    exact Int.natCast_dvd.mp hint
  have h3_dvd_1 : 3 ∣ content5 y := Finset.dvd_gcd fun i _ => hdvd3 i
  rw [hy_gcd] at h3_dvd_1
  omega

/-- Every rational solution `u ∈ V(diagQ₁, diagQ₂)(ℚ)` with a zero coordinate vanishes. -/
lemma diagDP4_rat_eq_zero_of_coord_zero {u : Vec5 ℚ}
    (h1 : q5Value diagQ₁ u = 0) (h2 : q5Value diagQ₂ u = 0)
    {r : Fin 5} (hr : u r = 0) :
    u = 0 := by
  by_contra hu_ne
  let D : ℕ := ∏ i : Fin 5, (u i).den
  have hD_pos : 0 < D := prod_pos fun i _ => (u i).pos
  have hD_rat : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let x : Point5 := fun i => (u i).num * ↑(∏ j ∈ univ.erase i, (u j).den)
  have hx_eq (i : Fin 5) : (x i : ℚ) = (D : ℚ) * u i := by
    have hD_split : D = (u i).den * ∏ j ∈ univ.erase i, (u j).den :=
      (mul_prod_erase univ (fun j => (u j).den) (mem_univ i)).symm
    dsimp [x]
    push_cast
    rw [hD_split]
    push_cast
    have hden_ne : ((u i).den : ℚ) ≠ 0 := by exact_mod_cast (u i).pos.ne'
    calc
      ((u i).num : ℚ) * ∏ x_1 ∈ univ.erase i, ((u x_1).den : ℚ)
          = (((u i).num : ℚ) / ((u i).den : ℚ)) *
              (((u i).den : ℚ) * ∏ x_1 ∈ univ.erase i, ((u x_1).den : ℚ)) := by
            field_simp [hden_ne]
      _ = u i * (((u i).den : ℚ) * ∏ x_1 ∈ univ.erase i, ((u x_1).den : ℚ)) := by
            rw [Rat.num_div_den]
      _ = (((u i).den : ℚ) * ∏ x_1 ∈ univ.erase i, ((u x_1).den : ℚ)) * u i :=
            mul_comm _ _
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hu_ne
    ext i
    have h0 : (D : ℚ) * u i = 0 := by rw [← hx_eq i, hx0]; rfl
    exact (mul_eq_zero.mp h0).resolve_left hD_rat
  have hxr0 : x r = 0 := by
    have h0 : (x r : ℚ) = 0 := by rw [hx_eq r, hr, mul_zero]
    exact_mod_cast h0
  have hx_on : OnDP4 diagQ₁ diagQ₂ x := by
    have hq (Q : QuadricForm) (hQ : Q.IsHomogeneous 2) (hu0 : q5Value Q u = 0) :
        eval x Q = 0 := by
      have hrat : (eval x Q : ℚ) = 0 := by
        rw [← q5Value_int, show (fun i => (x i : ℚ)) = fun i => (D : ℚ) * u i
          from funext hx_eq, q5Value_scale hQ, hu0, mul_zero]
      exact_mod_cast hrat
    exact ⟨hq diagQ₁ diagQ₁_homogeneous h1, hq diagQ₂ diagQ₂_homogeneous h2⟩
  exact diagDP4_coord_ne_zero hx_ne hx_on r hxr0

/-- `X₀ = V(diagQ₁, diagQ₂) ⊂ ℙ⁴` contains **zero** `ℚ`-rational lines: `OffLines5`
holds unconditionally at every nonzero integral solution `x`. -/
theorem diagDP4_offLines {x : Point5} (hne : x ≠ 0) (hon : OnDP4 diagQ₁ diagQ₂ x) :
    OffLines5 diagQ₁ diagQ₂ x := by
  intro v hv
  have hx4 : (x 4 : ℚ) ≠ 0 := by exact_mod_cast diagDP4_coord_ne_zero hne hon 4
  by_cases hv4 : v 4 = 0
  · have hqv (Q : QuadricForm)
        (hQ : Q = diagQ₁ ∨ Q = diagQ₂) : q5Value Q v = 0 := by
      have ht0 : q5Value Q (fun i => (x i : ℚ) + 0 * v i) = 0 :=
        hQ.elim (fun e => e ▸ (hv 0).1) (fun e => e ▸ (hv 0).2)
      have ht1 : q5Value Q (fun i => (x i : ℚ) + 1 * v i) = 0 :=
        hQ.elim (fun e => e ▸ (hv 1).1) (fun e => e ▸ (hv 1).2)
      have htm1 : q5Value Q (fun i => (x i : ℚ) + (-1) * v i) = 0 :=
        hQ.elim (fun e => e ▸ (hv (-1)).1) (fun e => e ▸ (hv (-1)).2)
      rcases hQ with rfl | rfl
      · simp only [diagQ₁, q5Value, Fin.sum_univ_five, map_add, map_mul,
          map_C, eval_C, map_pow, map_X, eval_X, Int.coe_castRingHom] at ht0 ht1 htm1 ⊢
        ring_nf at ht0 ht1 htm1 ⊢
        linarith
      · simp only [diagQ₂, q5Value, Fin.sum_univ_five, map_add, map_mul,
          map_C, eval_C, map_pow, map_X, eval_X, Int.coe_castRingHom] at ht0 ht1 htm1 ⊢
        ring_nf at ht0 ht1 htm1 ⊢
        linarith
    have hv0 : v = 0 :=
      diagDP4_rat_eq_zero_of_coord_zero (hqv diagQ₁ (.inl rfl)) (hqv diagQ₂ (.inr rfl)) hv4
    exact ⟨0, fun i => by simp [hv0]⟩
  · let t₀ : ℚ := -(x 4 : ℚ) / v 4
    let y : Vec5 ℚ := fun i => (x i : ℚ) + t₀ * v i
    have hy4 : y 4 = 0 := by
      dsimp [y, t₀]
      field_simp [hv4]
      ring
    have hy0 : y = 0 :=
      diagDP4_rat_eq_zero_of_coord_zero (hv t₀).1 (hv t₀).2 hy4
    refine ⟨v 4 / (x 4 : ℚ), fun i => ?_⟩
    have hyi : (x i : ℚ) + (-(x 4 : ℚ) / v 4) * v i = 0 := congrFun hy0 i
    field_simp [hx4, hv4] at hyi ⊢
    linarith

/-! ## Zero-excluded-subset projective bound and unrestricted integer solution bound -/

/-- **Unconditional zero-excluded-subset Manin upper bound on the minimal non-rational
degree-four del Pezzo surface `X₀ = V(diagQ₁, diagQ₂) ⊂ ℙ⁴`**.

Because `X₀` is smooth over `ℚ̄` and contains **zero** `ℚ`-rational lines (while having
`rk Pic(X₀) = 1`, no `ℚ`-conic bundle, and Zariski-dense `X₀(ℚ)`), **every** finite set
of projectively distinct nonzero integral points on `X₀` of height `max_i |x_i| ≤ B` has
cardinality `≤ C B^{1 + ε}` with no excluded subvariety. -/
theorem minimal_diagonal_dp4_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point5, Separated5 s →
      (∀ x ∈ s, x ≠ 0 ∧ Small5 B x ∧ OnDP4 diagQ₁ diagQ₂ x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hc⟩ :=
    manin_degree_four_upper diagQ₁_homogeneous diagQ₂_homogeneous diagDP4_smooth hε
  refine ⟨C, hC, fun B hB s hsep hpts => hc B hB s hsep fun x hx => ?_⟩
  obtain ⟨hne, hsm, hsurf⟩ := hpts x hx
  exact ⟨hne, hsm, hsurf, diagDP4_offLines hne hsurf⟩

private lemma reduce5_small {x : Point5} {g B : ℕ}
    (hg : content5 x = g) (hp : 0 < g) (hb : Small5 B x) :
    Small5 (B / g) (reduce5 g x) := by
  intro i
  have hh := hb i
  rw [← undo5 hg i, Int.natAbs_mul, Int.natAbs_natCast] at hh
  exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])

private lemma reduce5_ne_zero {x : Point5} {g : ℕ}
    (hne : x ≠ 0) (hg : content5 x = g) :
    reduce5 g x ≠ 0 := by
  intro hr
  apply hne
  ext i
  rw [← undo5 hg i, hr]
  simp

private lemma separated5_reduced {s : Finset Point5} {g : ℕ}
    (hpos : ∀ x ∈ s, 0 < x 0) (hg : 0 < g)
    (hd : ∀ x ∈ s, content5 x = g) :
    Separated5 (s.image (reduce5 g)) := by
  intro u hu v hv ⟨c, hc⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  apply congrArg (reduce5 g)
  have hxy (i : Fin 5) : (x i : ℚ) = c * (y i : ℚ) := by
    rw [← undo5 (hd x hx) i, ← undo5 (hd y hy) i]
    push_cast
    rw [hc i]
    ring
  have hnat0 : (x 0).natAbs = (y 0).natAbs := by
    have he (j : Fin 5) : x 0 * y j = y 0 * x j := by
      suffices ((x 0 : ℚ) * (y j : ℚ)) = ((y 0 : ℚ) * (x j : ℚ)) by
        exact_mod_cast this
      rw [hxy 0, hxy j]
      ring
    have ha : (x 0).natAbs * content5 y = (y 0).natAbs * content5 x := by
      simpa only [content5, Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq] using
        gcd_congr (s₁ := univ) (s₂ := univ)
          (f := fun j : Fin 5 => (x 0 * y j).natAbs)
          (g := fun j : Fin 5 => (y 0 * x j).natAbs)
          rfl (fun j _ => congrArg Int.natAbs (he j))
    rw [hd x hx, hd y hy] at ha
    exact mul_right_cancel₀ hg.ne' ha
  have hx0_eq_y0 : x 0 = y 0 := by
    have hn := congrArg (Nat.cast : ℕ → ℤ) hnat0
    simpa [abs_of_pos (hpos x hx), abs_of_pos (hpos y hy)] using hn
  have hy0_ne : (y 0 : ℚ) ≠ 0 := by exact_mod_cast (hpos y hy).ne'
  have hc1 : c = 1 := by
    have h0 := hxy 0
    rw [hx0_eq_y0] at h0
    exact (mul_right_cancel₀ hy0_ne (by linarith)).symm
  ext i
  have hi := hxy i
  rw [hc1, one_mul] at hi
  exact_mod_cast hi

private lemma reduce5_card {s : Finset Point5} {g : ℕ}
    (hd : ∀ x ∈ s, content5 x = g) :
    #(s.image (reduce5 g)) = #s := by
  apply card_image_iff.mpr
  intro x hx y hy he
  ext i
  rw [← undo5 (hd x hx) i, ← undo5 (hd y hy) i, he]

private lemma card_pos_minimal_diagonal_dp4_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point5,
      (∀ x ∈ s, 0 < x 0 ∧ OnDP4 diagQ₁ diagQ₂ x ∧ Small5 B x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨A, hA, h⟩ := minimal_diagonal_dp4_upper hε
  let f (g : ℕ) : ℝ := ((g : ℝ) ^ (1 + ε))⁻¹
  have hf : Summable f := summable_nat_rpow_inv.mpr (by linarith)
  have hn (g : ℕ) : 0 ≤ f g := by unfold f; positivity
  have ht : 0 < ∑' g, f g := lt_of_lt_of_le (by simp [f] : 0 < f 1)
    (hf.le_tsum 1 fun i _ => hn i)
  refine ⟨A * ∑' g, f g, mul_pos hA ht, ?_⟩
  intro B _ s hs
  have hne_of (x : Point5) (hx : x ∈ s) : x ≠ 0 :=
    fun h0 => (hs x hx).1.ne' (by simp [h0])
  have hm : Set.MapsTo content5 (↑s) (↑(Icc 1 B)) := fun x hx =>
    mem_Icc.mpr (content5_pos_and_le (hne_of x hx) (hs x hx).2.2)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (Icc 1 B) (fun g _ => hn g))
    (by positivity : 0 ≤ A * (B : ℝ) ^ (1 + ε)))
  rw [mul_sum]
  refine sum_le_sum fun g hg => ?_
  let t := s.filter fun x => content5 x = g
  have hp : 0 < g := (mem_Icc.mp hg).1
  have hd (x : Point5) (hx : x ∈ t) := (mem_filter.mp hx).2
  have hh (x : Point5) (hx : x ∈ t) := hs x (mem_filter.mp hx).1
  have hi := separated5_reduced (s := t) (fun x hx => (hh x hx).1) hp hd
  have hu : ∀ u ∈ t.image (reduce5 g),
      u ≠ 0 ∧ Small5 (B / g) u ∧ OnDP4 diagQ₁ diagQ₂ u := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    exact ⟨reduce5_ne_zero (hne_of y (mem_filter.mp hy).1) (hd y hy),
      reduce5_small (hd y hy) hp (hh y hy).2.2,
      reduce5_onDP4 diagQ₁_homogeneous diagQ₂_homogeneous (hh y hy).2.1 (hd y hy) hp⟩
  have he := h (B / g) (Nat.div_pos (mem_Icc.mp hg).2 hp) _ hi hu
  rw [reduce5_card hd] at he
  refine he.trans ?_
  unfold f
  rw [mul_assoc, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le (by positivity)) hA.le

/-- **Optimal upper exponent `1 + ε` for all unrestricted integer solutions in `[-B, B]⁵`
to `5 x₀² + 5 x₁² + x₂² = 5 x₃² + 6 x₄²` and `5 x₀² + 2 x₁² + 2 x₂² = 4 x₃² + 5 x₄²`**.

Counts every integer vector `x ∈ ℤ⁵` (`|x_i| ≤ B` for `0 ≤ i ≤ 4`) satisfying both
diagonal quadratic equations, including `(0, 0, 0, 0, 0)`, all sign combinations, and
arbitrary common factors (`±k · (1, 1, 1, 1, 1)` and `±k · (11, 7, 1, 5, 11)` give `≫ B`
solutions). -/
theorem card_minimal_diagonal_dp4_int_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point5,
      (∀ x ∈ s, OnDP4 diagQ₁ diagQ₂ x ∧ Small5 B x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hpos_c⟩ := card_pos_minimal_diagonal_dp4_le hε
  refine ⟨2 * C₀ + 1, by positivity, fun B hB s hs => ?_⟩
  let s₀ := s.erase 0
  let spos := s₀.filter fun x => 0 < x 0
  let sneg := s₀.filter fun x => ¬ 0 < x 0
  have hcard_s : #s ≤ #s₀ + 1 := by
    dsimp [s₀]
    by_cases h0 : (0 : Point5) ∈ s
    · exact le_of_eq (card_erase_add_one h0).symm
    · rw [erase_eq_of_notMem h0]
      exact Nat.le_succ _
  have hcard_split : #s₀ ≤ #spos + #sneg := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le spos sneg)
    by_cases hcx : 0 < x 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hcx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hcx⟩)
  have hpos_bound : (#spos : ℝ) ≤ C₀ * (B : ℝ) ^ (1 + ε) := by
    refine hpos_c B hB spos fun x hx => ?_
    obtain ⟨hx0, hcx⟩ := mem_filter.mp hx
    obtain ⟨_, hxs⟩ := mem_erase.mp hx0
    exact ⟨hcx, (hs x hxs).1, (hs x hxs).2⟩
  have hneg_inj : Function.Injective (fun x : Point5 => -x) := neg_injective
  have hneg_bound : (#sneg : ℝ) ≤ C₀ * (B : ℝ) ^ (1 + ε) := by
    rw [← card_image_of_injective sneg hneg_inj]
    refine hpos_c B hB (sneg.image fun x => -x) fun u hu => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hx0, hnot⟩ := mem_filter.mp hx
    obtain ⟨hne, hxs⟩ := mem_erase.mp hx0
    have hx0_ne : x 0 ≠ 0 := diagDP4_coord_ne_zero hne (hs x hxs).1 0
    have hx0_lt : x 0 < 0 := lt_of_le_of_ne (not_lt.mp hnot) hx0_ne
    have hon_neg : OnDP4 diagQ₁ diagQ₂ (-x) := by
      rw [onDP4_diag_iff]
      have hon_x := (onDP4_diag_iff x).mp (hs x hxs).1
      simpa using hon_x
    have hsm_neg : Small5 B (-x) := fun i => by simpa using (hs x hxs).2 i
    exact ⟨by simp; linarith, hon_neg, hsm_neg⟩
  have hone : (1 : ℝ) ≤ (B : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (by exact_mod_cast hB) (by positivity)
  have hnat_le : (#s : ℝ) ≤ (#spos : ℝ) + (#sneg : ℝ) + 1 := by
    exact_mod_cast (hcard_s.trans (Nat.add_le_add_right hcard_split 1))
  linarith

end TruthMines.DelPezzoDegreeFour
