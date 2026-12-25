module

public import TruthMines.Results.HigherMahlerMeasure.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Algebraic Rigidity of Stationary Outer Polynomials

This module proves the algebraic polynomial rigidity core of the `H^2(𝔻)` dilogarithm theorem:
if `lam : Fin d → ℂ` (`1 ≤ d`) satisfies `∏ j, ‖lam j‖ < 1` and the conjugate outer polynomial
`G(X) = ∏ j, (1 - C (conj (lam j)) * X)` takes a common value `α : ℂ` at every `μ = lam j` to
multiplicity at least `#{i | lam i = μ}`, then `F(X) = ∏ j, (1 - C (lam j) * X)` collapses to the
pure binomial `1 + C (F.coeff d) * X ^ d`, and its weighted power-sum energy
`∑_{n ≥ 1} ‖∑_j (lam j)^n‖^2 / n^2` equals `realDilog ((∏_j ‖lam j‖)^2)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HigherMahlerMeasure

open Polynomial Finset

/-- The `n`-th power sum `∑_{j : Fin d} (lam j)^n`. -/
def powerSum (d : ℕ) (lam : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∑ j : Fin d, (lam j) ^ n

/-- The `H^2(𝔻)` logarithmic energy `∑_{n=0}^∞ ‖S_{n+1}‖^2 / (n + 1)^2` of `F(z) = ∏_j (1 - lam_j z)`. -/
noncomputable def outerPowerSumEnergy (d : ℕ) (lam : Fin d → ℂ) : ℝ :=
  ∑' n : ℕ, ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)

/-- The outer polynomial `F(X) = ∏_{j : Fin d} (1 - C (lam j) * X)`. -/
noncomputable def outerPoly (d : ℕ) (lam : Fin d → ℂ) : ℂ[X] :=
  ∏ j : Fin d, (1 - C (lam j) * X)

/-- The conjugate outer polynomial `G(X) = ∏_{j : Fin d} (1 - C (conj (lam j)) * X)`. -/
noncomputable def conjOuterPoly (d : ℕ) (lam : Fin d → ℂ) : ℂ[X] :=
  outerPoly d (fun j ↦ starRingEnd ℂ (lam j))

/-- The monic reflected polynomial `H(X) = ∏_{j : Fin d} (X - C (lam j))`. -/
noncomputable def reflectedRootPoly (d : ℕ) (lam : Fin d → ℂ) : ℂ[X] :=
  ∏ j : Fin d, (X - C (lam j))

lemma natDegree_one_sub_C_mul_X_le (a : ℂ) : (1 - C a * X).natDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  rw [Polynomial.natDegree_one, Nat.zero_max, Polynomial.natDegree_neg]
  exact le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])

lemma natDegree_outerPoly_le (d : ℕ) (lam : Fin d → ℂ) :
    (outerPoly d lam).natDegree ≤ d := by
  induction d with
  | zero =>
      simp [outerPoly]
  | succ m ih =>
      rw [outerPoly, Fin.prod_univ_castSucc]
      refine le_trans Polynomial.natDegree_mul_le ?_
      exact Nat.add_le_add (ih (fun i ↦ lam i.castSucc)) (natDegree_one_sub_C_mul_X_le _)

lemma reflect_outerPoly_eq_reflectedRootPoly (d : ℕ) (lam : Fin d → ℂ) :
    reflect d (outerPoly d lam) = reflectedRootPoly d lam := by
  induction d with
  | zero =>
      simp [outerPoly, reflectedRootPoly]
  | succ m ih =>
      rw [outerPoly, Fin.prod_univ_castSucc, reflectedRootPoly, Fin.prod_univ_castSucc]
      have hdeg1 : (outerPoly m (fun i : Fin m ↦ lam i.castSucc)).natDegree ≤ m :=
        natDegree_outerPoly_le m _
      have hdeg2 : (1 - C (lam (Fin.last m)) * X).natDegree ≤ 1 :=
        natDegree_one_sub_C_mul_X_le _
      rw [show (∏ i : Fin m, (1 - C (lam i.castSucc) * X)) =
          outerPoly m (fun i : Fin m ↦ lam i.castSucc) from rfl]
      rw [reflect_mul _ _ hdeg1 hdeg2, ih (fun i ↦ lam i.castSucc)]
      congr 1
      rw [sub_eq_add_neg, reflect_add, reflect_one, Polynomial.reflect_neg,
        reflect_C_mul, reflect_one_X, mul_one, pow_one, sub_eq_add_neg]

lemma outerPoly_coeff_zero (d : ℕ) (lam : Fin d → ℂ) :
    (outerPoly d lam).coeff 0 = 1 := by
  have : (outerPoly d lam).eval 0 = 1 := by
    simp [outerPoly, Polynomial.eval_prod]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using this

lemma norm_outerPoly_coeff_d (d : ℕ) (lam : Fin d → ℂ) :
    ‖(outerPoly d lam).coeff d‖ = ∏ j : Fin d, ‖lam j‖ := by
  have href := reflect_outerPoly_eq_reflectedRootPoly d lam
  have h0 : (reflect d (outerPoly d lam)).coeff 0 = (outerPoly d lam).coeff d := by
    rw [coeff_reflect, revAt_zero]
  have hev : (reflectedRootPoly d lam).coeff 0 = ∏ j : Fin d, (-lam j) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [reflectedRootPoly, Polynomial.eval_prod]
  rw [← h0, href, hev, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ norm_neg (lam j)

lemma conjOuterPoly_coeff (d : ℕ) (lam : Fin d → ℂ) (k : ℕ) :
    (conjOuterPoly d lam).coeff k = starRingEnd ℂ ((outerPoly d lam).coeff k) := by
  have hmap : conjOuterPoly d lam = (outerPoly d lam).map (starRingEnd ℂ) := by
    simp [conjOuterPoly, outerPoly, Polynomial.map_prod]
  rw [hmap, Polynomial.coeff_map]

/-! ## Multiplicity divisibility and collapse to `1 + c_d X^d` -/

lemma reflectedRootPoly_monic (d : ℕ) (lam : Fin d → ℂ) :
    (reflectedRootPoly d lam).Monic := by
  dsimp [reflectedRootPoly]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)

lemma reflectedRootPoly_natDegree (d : ℕ) (lam : Fin d → ℂ) :
    (reflectedRootPoly d lam).natDegree = d := by
  dsimp [reflectedRootPoly]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)]
  simp

lemma roots_reflectedRootPoly (d : ℕ) (lam : Fin d → ℂ) :
    (reflectedRootPoly d lam).roots = (Finset.univ.val.map lam) := by
  induction d with
  | zero =>
      simp [reflectedRootPoly]
  | succ m ih =>
      rw [reflectedRootPoly, Fin.prod_univ_castSucc]
      have h1 : (∏ i : Fin m, (X - C (lam i.castSucc))) ≠ 0 :=
        (reflectedRootPoly_monic m (fun i ↦ lam i.castSucc)).ne_zero
      have h2 : (X - C (lam (Fin.last m))) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      rw [Polynomial.roots_mul (mul_ne_zero h1 h2)]
      change (reflectedRootPoly m (fun i ↦ lam i.castSucc)).roots +
        (X - C (lam (Fin.last m))).roots = _
      rw [ih (fun i ↦ lam i.castSucc), Polynomial.roots_X_sub_C]
      have huniv : (Finset.univ : Finset (Fin (m + 1))).val =
          Fin.last m ::ₘ (Finset.univ : Finset (Fin m)).val.map Fin.castSucc := by
        rw [Fin.univ_castSuccEmb]
        rfl
      rw [huniv, Multiset.map_cons, Multiset.map_map]
      simp [add_comm]

lemma reflectedRootPoly_dvd_of_rootMultiplicity_ge (d : ℕ) (lam : Fin d → ℂ) {Q : ℂ[X]}
    (hmult : ∀ μ : ℂ, (Finset.univ.filter fun j : Fin d ↦ lam j = μ).card ≤ Q.rootMultiplicity μ) :
    reflectedRootPoly d lam ∣ Q := by
  by_cases hQ : Q = 0
  · simp [hQ]
  have hle : (reflectedRootPoly d lam).roots ≤ Q.roots := by
    rw [Multiset.le_iff_count]
    intro μ
    rw [roots_reflectedRootPoly, Polynomial.count_roots]
    have hcnt : (Finset.univ.val.map lam).count μ =
        (Finset.univ.filter fun j : Fin d ↦ lam j = μ).card := by
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 2
      funext j
      exact propext eq_comm
    rw [hcnt]
    exact hmult μ
  have hprod_eq : ((reflectedRootPoly d lam).roots.map fun a ↦ X - C a).prod =
      reflectedRootPoly d lam := by
    rw [roots_reflectedRootPoly, Multiset.map_map]
    rfl
  rw [← hprod_eq]
  exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans Q.prod_multiset_X_sub_C_dvd

/-- **Stationary outer polynomial collapse**: if `∏_j ‖lam j‖ < 1` and `conjOuterPoly d lam - C α`
vanishes at each `μ = lam j` to order at least `#{i | lam i = μ}`, then `outerPoly d lam` is the
pure binomial `1 + C ((outerPoly d lam).coeff d) * X ^ d`. -/
theorem outerPoly_eq_one_add_coeff_d_mul_X_pow {d : ℕ} (lam : Fin d → ℂ) {α : ℂ}
    (hrho_lt : (∏ j : Fin d, ‖lam j‖) < 1)
    (hmult : ∀ μ : ℂ,
      (Finset.univ.filter fun j : Fin d ↦ lam j = μ).card ≤
        (conjOuterPoly d lam - C α).rootMultiplicity μ) :
    outerPoly d lam = 1 + C ((outerPoly d lam).coeff d) * X ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    simp at hrho_lt
  set F := outerPoly d lam
  set G := conjOuterPoly d lam
  set H := reflectedRootPoly d lam
  have hdvd : H ∣ (G - C α) := reflectedRootPoly_dvd_of_rootMultiplicity_ge d lam hmult
  obtain ⟨R, hR⟩ := hdvd
  have hdegQ : (G - C α).natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [G, conjOuterPoly, natDegree_outerPoly_le]
  have hR_const : ∃ κ : ℂ, R = C κ := by
    by_cases hR0 : R = 0
    · exact ⟨0, by simp [hR0]⟩
    · have hH0 : H ≠ 0 := (reflectedRootPoly_monic d lam).ne_zero
      have hdeg_add : (G - C α).natDegree = H.natDegree + R.natDegree := by
        rw [hR, Polynomial.natDegree_mul hH0 hR0]
      rw [reflectedRootPoly_natDegree] at hdeg_add
      have hRdeg : R.natDegree = 0 := by omega
      exact ⟨R.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hRdeg⟩
  obtain ⟨κ, rfl⟩ := hR_const
  have hH_coeff : ∀ k ≤ d, H.coeff k = F.coeff (d - k) := by
    intro k hk
    dsimp [H, F]
    rw [← reflect_outerPoly_eq_reflectedRootPoly d lam, coeff_reflect, revAt_le hk]
  have hκ : κ = starRingEnd ℂ (F.coeff d) := by
    have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff d) hR
    have hCα : (C α : ℂ[X]).coeff d = 0 := Polynomial.coeff_C_of_ne_zero hd0
    simp only [Polynomial.coeff_sub, hCα, sub_zero, Polynomial.coeff_mul_C,
      hH_coeff d (le_refl d), Nat.sub_self] at h1
    have hF0 : F.coeff 0 = 1 := outerPoly_coeff_zero d lam
    rw [hF0, one_mul] at h1
    rw [← h1]
    exact conjOuterPoly_coeff d lam d
  have hinter : ∀ k : ℕ, 1 ≤ k → k < d → F.coeff k = 0 := by
    intro k hk1 hkd
    have h_k : starRingEnd ℂ (F.coeff k) = starRingEnd ℂ (F.coeff d) * F.coeff (d - k) := by
      have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff k) hR
      have hCα : (C α : ℂ[X]).coeff k = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
      simp only [Polynomial.coeff_sub, hCα, sub_zero, Polynomial.coeff_mul_C,
        hH_coeff k hkd.le, hκ] at h1
      rw [← conjOuterPoly_coeff d lam k]
      change G.coeff k = _
      rw [h1, mul_comm]
    have h_dk : starRingEnd ℂ (F.coeff (d - k)) = starRingEnd ℂ (F.coeff d) * F.coeff k := by
      have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff (d - k)) hR
      have hCα : (C α : ℂ[X]).coeff (d - k) = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
      have hsub : d - (d - k) = k := by omega
      simp only [Polynomial.coeff_sub, hCα, sub_zero, Polynomial.coeff_mul_C,
        hH_coeff (d - k) (Nat.sub_le d k), hsub, hκ] at h1
      rw [← conjOuterPoly_coeff d lam (d - k)]
      change G.coeff (d - k) = _
      rw [h1, mul_comm]
    have hconj_dk := congr_arg (starRingEnd ℂ) h_dk
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul] at hconj_dk
    rw [hconj_dk] at h_k
    have hnorm_sq : starRingEnd ℂ (F.coeff d) * F.coeff d = ((‖F.coeff d‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfixed : (1 - ((‖F.coeff d‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (F.coeff k) = 0 := by
      calc
        (1 - ((‖F.coeff d‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (F.coeff k)
          = starRingEnd ℂ (F.coeff k) -
              (starRingEnd ℂ (F.coeff d) * F.coeff d) * starRingEnd ℂ (F.coeff k) := by
              rw [hnorm_sq]; ring
        _ = 0 := by
              rw [mul_assoc]
              exact sub_eq_zero.mpr h_k
    have hlt1 : ‖F.coeff d‖ ^ 2 < 1 := by
      rw [norm_outerPoly_coeff_d]
      nlinarith [hrho_lt, Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (lam j))]
    have hne0 : (1 - ((‖F.coeff d‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    have hconj0 : starRingEnd ℂ (F.coeff k) = 0 := (mul_eq_zero.mp hfixed).resolve_left hne0
    simpa using congr_arg (starRingEnd ℂ) hconj0
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    have h0ne : (0 : ℕ) ≠ d := Ne.symm hd0
    simp [F, outerPoly_coeff_zero, h0ne]
  · by_cases hkd : k = d
    · subst hkd
      simp [hd0]
    · by_cases hlt : k < d
      · have hk1 : 1 ≤ k := by omega
        simp [F, hinter k hk1 hlt, hk0, hkd]
      · have hgt : d < k := by omega
        have hF0 : F.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_outerPoly_le d lam).trans_lt hgt)
        simp [F, hF0, hk0, hkd]

/-! ## Power sums and `H^2` energy of `1 + γ X^d` -/

lemma mul_geom_sum_X_sub_C (a : ℂ) (k : ℕ) :
    (X - C a) * (∑ m ∈ Finset.range (k + 1), C (a ^ m) * X ^ (k - m)) =
      X ^ (k + 1) - C (a ^ (k + 1)) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hsum : (∑ m ∈ Finset.range (k + 2), C (a ^ m) * X ^ (k + 1 - m)) =
          X ^ (k + 1) + C a * (∑ m ∈ Finset.range (k + 1), C (a ^ m) * X ^ (k - m)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, map_one, one_mul, Nat.sub_zero, Finset.mul_sum]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsub : k + 1 - (m + 1) = k - m := by omega
        rw [hsub, pow_succ', map_mul, mul_assoc]
      rw [hsum, mul_add, ← mul_assoc, mul_comm (X - C a) (C a), mul_assoc, ih]
      simp only [map_pow]
      ring

lemma powerSum_of_outerPoly_binomial {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℂ) {γ : ℂ}
    (hF : outerPoly d lam = 1 + C γ * X ^ d) :
    (∀ r : ℕ, 1 ≤ r → r < d → powerSum d lam r = 0) ∧
    (∀ j : Fin d, (lam j) ^ d = -γ) := by
  have hH : reflectedRootPoly d lam = X ^ d + C γ := by
    rw [← reflect_outerPoly_eq_reflectedRootPoly, hF, reflect_add, reflect_one,
      reflect_C_mul_X_pow, revAt_le (le_refl d), Nat.sub_self, pow_zero, mul_one]
  have hpow : ∀ j : Fin d, (lam j) ^ d = -γ := by
    intro j
    have hev : (reflectedRootPoly d lam).eval (lam j) = 0 := by
      dsimp [reflectedRootPoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp
    rw [hH] at hev
    simp only [eval_add, eval_pow, eval_X, eval_C] at hev
    exact eq_neg_of_add_eq_zero_left hev
  refine ⟨fun r _ hrd ↦ ?_, hpow⟩
  have hderiv_H : derivative (reflectedRootPoly d lam) = C (d : ℂ) * X ^ (d - 1) := by
    rw [hH, derivative_add, derivative_X_pow, derivative_C, add_zero]
  have hderiv_prod : derivative (reflectedRootPoly d lam) =
      ∑ j : Fin d, ∏ i ∈ Finset.univ.erase j, (X - C (lam i)) := by
    dsimp [reflectedRootPoly]
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hgeom : ∀ j : Fin d,
      (∏ i ∈ Finset.univ.erase j, (X - C (lam i))) =
        ∑ m ∈ Finset.range d, C ((lam j) ^ m) * X ^ (d - 1 - m) := by
    intro j
    have hmul_lhs : (X - C (lam j)) * (∏ i ∈ Finset.univ.erase j, (X - C (lam i))) =
        X ^ d - C ((lam j) ^ d) := by
      rw [Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ X - C (lam i)) (Finset.mem_univ j)]
      change reflectedRootPoly d lam = X ^ d - C ((lam j) ^ d)
      rw [hH, hpow j, map_neg, sub_neg_eq_add]
    have hmul_rhs : (X - C (lam j)) *
        (∑ m ∈ Finset.range d, C ((lam j) ^ m) * X ^ (d - 1 - m)) =
        X ^ d - C ((lam j) ^ d) := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
      simpa using mul_geom_sum_X_sub_C (lam j) k
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (lam j)) (hmul_lhs.trans hmul_rhs.symm)
  have hsum_eq : C (d : ℂ) * X ^ (d - 1) =
      ∑ j : Fin d, ∑ m ∈ Finset.range d, C ((lam j) ^ m) * X ^ (d - 1 - m) := by
    rw [← hderiv_H, hderiv_prod]
    exact Finset.sum_congr rfl fun j _ ↦ hgeom j
  have hcoeff := congr_arg (fun p : ℂ[X] ↦ p.coeff (d - 1 - r)) hsum_eq
  have hlhs : (C (d : ℂ) * X ^ (d - 1)).coeff (d - 1 - r) = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : d - 1 - r ≠ d - 1 := by omega
    simp [hne]
  rw [hlhs, Polynomial.finsetSum_coeff] at hcoeff
  have hrhs : (∑ x : Fin d, (∑ m ∈ Finset.range d, C ((lam x) ^ m) * X ^ (d - 1 - m)).coeff (d - 1 - r)) =
      powerSum d lam r := by
    dsimp [powerSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
    · rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot
    · intro m hm _
      have _hm_lt : m < d := Finset.mem_range.mp hm
      have hne : d - 1 - r ≠ d - 1 - m := by omega
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hnot
      exact absurd (Finset.mem_range.mpr hrd) hnot
  exact hrhs.symm.trans hcoeff.symm

theorem outerPowerSumEnergy_eq_realDilog_of_binomial {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℂ)
    (hF : outerPoly d lam = 1 + C ((outerPoly d lam).coeff d) * X ^ d) :
    outerPowerSumEnergy d lam = realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) := by
  set γ := (outerPoly d lam).coeff d
  set ρ : ℝ := ∏ j : Fin d, ‖lam j‖
  have hγ_norm : ‖γ‖ = ρ := norm_outerPoly_coeff_d d lam
  obtain ⟨hzero_rem, hpow_d⟩ := powerSum_of_outerPoly_binomial hd lam hF
  have hPS : ∀ n : ℕ, 1 ≤ n →
      ‖powerSum d lam n‖ ^ 2 / (n : ℝ) ^ 2 =
        if d ∣ n then (ρ ^ 2) ^ (n / d) / ((n / d : ℕ) : ℝ) ^ 2 else 0 := by
    intro n hn1
    by_cases hdvd : d ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      have hps : powerSum d lam (d * q) = (d : ℂ) * (-γ) ^ q := by
        dsimp [powerSum]
        have : ∀ j : Fin d, (lam j) ^ (d * q) = (-γ) ^ q := fun j ↦ by
          rw [pow_mul, hpow_d j]
        simp [this]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (dvd_mul_right d q) hnot,
        Nat.mul_div_cancel_left q (by omega : 0 < d), hps]
      rw [norm_mul, norm_pow, norm_neg, hγ_norm, Complex.norm_natCast]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by
        have : 0 < q := by
          rcases q with _ | q <;> omega
        positivity
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul]
      field_simp [hd_ne, hq_ne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
      have hrem_pos : 1 ≤ n % d := by
        have hne0 : n % d ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hrem_lt : n % d < d := Nat.mod_lt n (by omega)
      have hdiv_mod : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
      have hps0 : powerSum d lam n = 0 := by
        conv_lhs => rw [hdiv_mod]
        dsimp [powerSum]
        have : ∀ j : Fin d, (lam j) ^ (d * (n / d) + n % d) = (-γ) ^ (n / d) * (lam j) ^ (n % d) := by
          intro j
          rw [pow_add, pow_mul, hpow_d j]
        simp_rw [this, ← Finset.mul_sum]
        change (-γ) ^ (n / d) * powerSum d lam (n % d) = 0
        rw [hzero_rem (n % d) hrem_pos hrem_lt, mul_zero]
      simp [hps0]
  dsimp [outerPowerSumEnergy, realDilog]
  have hcongr : (fun m : ℕ ↦ ‖powerSum d lam (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ 2)) =
      (fun m : ℕ ↦ if d ∣ (m + 1) then (ρ ^ 2) ^ ((m + 1) / d) / (((m + 1) / d : ℕ) : ℝ) ^ 2 else 0) := by
    ext m
    simpa [Nat.cast_add, Nat.cast_one] using hPS (m + 1) (by omega)
  rw [hcongr]
  let emb : ℕ → ℕ := fun k ↦ d * (k + 1) - 1
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    have _h1 : 1 ≤ d * (k₁ + 1) := Nat.mul_pos (by omega) (by omega)
    have _h2 : 1 ≤ d * (k₂ + 1) := Nat.mul_pos (by omega) (by omega)
    have hm : d * (k₁ + 1) = d * (k₂ + 1) := by dsimp [emb] at h; omega
    have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hm
    omega
  rw [← hemb_inj.tsum_eq]
  swap
  · intro m hm
    rw [Function.mem_support] at hm
    by_contra hnot_mem
    rw [Set.mem_range] at hnot_mem
    have hnot : ¬ (d ∣ (m + 1)) := by
      rintro ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        rcases q with _ | q <;> omega
      refine hnot_mem ⟨q - 1, ?_⟩
      dsimp [emb]
      rw [Nat.sub_add_cancel hq1, ← hq, Nat.add_sub_cancel]
    exact hm (by simp [hnot])
  refine tsum_congr fun k ↦ ?_
  have h1 : emb k + 1 = d * (k + 1) := by
    dsimp [emb]
    have : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  rw [h1, ite_eq_left_iff.mpr fun hnot ↦ absurd (dvd_mul_right d (k + 1)) hnot,
    Nat.mul_div_cancel_left (k + 1) (by omega : 0 < d)]
  push_cast
  rfl

end TruthMines.Results.HigherMahlerMeasure
