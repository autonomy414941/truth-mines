/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.PrimitiveGaussSumAndInducedFactorization

/-!
# Exceptional-Character Major-Arc Formula, $1/3$ Singular-Series Dominance, and Non-Exceptional AP Isolation

Formalizes the complete binary Goldbach major-arc decomposition that retains **inside the major-arc
main term** the contribution of any designated primitive real quadratic character
`χ_exc : DirichletCharacter ℂ r` (`χ_exc.IsPrimitive`, `χ_exc ^ 2 = 1`) via Dirichlet Gauss sums,
comparing directly to H. L. Montgomery & R. C. Vaughan (*Acta Arith.* 27 (1975), 353–370) and
G. Bhowmik & L. Grimmelt (arXiv:2607.27282):

1. **Two-Character Major-Arc Local Model & Closed-Form Three-Term Singular-Series Formula**
   (`exceptionalMajorArcLocalModel`, `exceptionalMajorArcModelMainTerm_eq_three_terms`):
   * Retains both the principal character `1_q` and the induced exceptional real quadratic character
     `changeLevel hdvd χ_exc` at every modulus `1 ≤ q ≤ Q_*` divisible by `r`, and evaluates the
     squared Farey major-arc sum in closed form as the sum of:
     - the classical main term `cutoffSingularSeries Q_* N * archimedeanKernelIntegral M X H N`,
     - the principal-exceptional cross term
       `2 * (χ_exc N).re * (r * c_r(1) / φ(r)^2) * coprimeCutoffSingularSeries Q_* r N * crossArchimedeanKernel`,
     - and the diagonal exceptional term
       `(χ_exc (-1)).re * (r * c_r(N) / φ(r)^2) * coprimeCutoffSingularSeries Q_* r N * twistedArchimedeanKernel`.
2. **Unconditional Even-Target Vanishing & $\le 1/3$ Singular-Series Contraction (`r ≥ 5`)**
   (`exceptionalCrossLocalFactor_eq_zero_of_not_squarefree_or_not_coprime`,
   `abs_exceptionalCrossLocalFactor_two_mul_le_third`,
   `abs_exceptionalCrossLocalFactor_two_mul_le_third_of_real_zero`):
   * Proves that for **every** conductor `r ≥ 5` (which by `five_le_modulus_of_LFunction_real_zero`
     covers **every** nontrivial character capable of having a real zero `β > 0`) and **every** even
     target `N = 2 * m`, the `r`-local cross singular factor vanishes identically whenever `r` is
     non-squarefree (e.g. `4 ∣ r`, `8 ∣ r`) or shares a factor with `2 * m` (`gcd(r, 2 * m) > 1`),
     and satisfies `|exceptionalCrossLocalFactor χ_exc (2 * m)| ≤ (1 / 3) * truncatedSingularSeries r (2 * m)`
     unconditionally across **all** `r ≥ 5` and **all** `m : ℕ`.
3. **Non-Exceptional Character AP Isolation & Gauss-Sum Pointwise Major-Arc Error Bound**
   (`nonExceptionalOddAPDiscrepancy_eq_erased_charSum`,
   `norm_expSum_sub_exceptionalMajorArcLocalModel_le`):
   * Proves via character orthogonality and discrete Abel summation that subtracting
     `exceptionalMajorArcLocalModel` from `expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))`
     eliminates the exceptional character `changeLevel hdvd χ_exc` completely, leaving only the
     Siegel-zero-free `q = 1` Chebyshev error and characters `χ ∉ {1, changeLevel hdvd χ_exc}`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators

/-! ### Section 1: Real-Valued Quadratic Characters & Closed-Form Three-Term Major-Arc Formula -/

/-- Every quadratic complex Dirichlet character (`χ ^ 2 = 1`) takes purely real values in
`{-1, 0, 1}` across all of `ZMod r`, so `((χ x).re : ℂ) = χ x` and `|(χ x).re| ≤ 1`. -/
theorem ofReal_re_apply_of_quadratic {r : ℕ} {χ : DirichletCharacter ℂ r}
    (hquad : χ ^ 2 = 1) (x : ZMod r) :
    ((χ x).re : ℂ) = χ x ∧ |(χ x).re| ≤ 1 := by
  by_cases hu : IsUnit x
  · have hsq : (χ x) ^ 2 = 1 := by
      rw [sq, ← MulChar.mul_apply, ← sq, hquad, MulChar.one_apply hu]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  · rw [MulChar.map_nonunit χ hu]; norm_num

/-- Primitive-character-twisted odd von Mangoldt Archimedean wave
`U^{χ}_{M, X}(h) = ∑_{n = 1}^{X - 1} Λ_odd(n) χ(n) e_M(h n)`. -/
def twistedExpSum (M X : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) (h : ℤ) : ℂ :=
  ∑ n ∈ Icc 1 (X - 1), (oddVonMangoldt n : ℂ) * χ (n : ZMod r) * eChar M (h * (n : ℤ))

open scoped Classical in
/-- Two-character local major-arc model at Farey triple `(q, a, h)` retaining both the principal
Hardy–Littlewood wave `majorArcLocalModel M X q h` and (whenever `r ∣ q`) the Gauss-sum-weighted
exceptional quadratic character wave. -/
def exceptionalMajorArcLocalModel (M X : ℕ) {r : ℕ} (χ_exc : DirichletCharacter ℂ r)
    (q a : ℕ) (h : ℤ) : ℂ :=
  majorArcLocalModel M X q h +
    if hdvd : r ∣ q then
      (1 / (q.totient : ℂ)) *
        dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ_exc) (a : ℤ) *
        twistedExpSum M X χ_exc h
    else 0

/-- Principal-exceptional Archimedean cross correlation over `|h| ≤ H`:
`ℐ_{0, χ}(M, X, H, N) = Re ((1 / M) ∑_{h = -H}^H U_{M, X}(h) U^{χ}_{M, X}(h) e_M(-h N))`. -/
def crossArchimedeanKernel (M X H N : ℕ) {r : ℕ} (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
      flatExpSum M X h * twistedExpSum M X χ_exc h * eChar M (-(h * (N : ℤ)))).re

/-- Exceptional self-correlation Archimedean kernel over `|h| ≤ H`:
`ℐ_{χ, χ}(M, X, H, N) = Re ((1 / M) ∑_{h = -H}^H U^{χ}_{M, X}(h)^2 e_M(-h N))`. -/
def twistedArchimedeanKernel (M X H N : ℕ) {r : ℕ} (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
      (twistedExpSum M X χ_exc h) ^ 2 * eChar M (-(h * (N : ℤ)))).re

/-- Coprime squarefree cutoff singular series complementing conductor `r`:
`𝔖^{(r)}_{≤ Q_* / r}(N) = ∑_{1 ≤ k ≤ Q_* / r, Squarefree k, gcd(r, k) = 1} c_k(N) / φ(k)^2`. -/
def coprimeCutoffSingularSeries (Q_star r N : ℕ) : ℝ :=
  ∑ k ∈ ((Icc 1 (Q_star / r)).filter Squarefree).filter r.Coprime,
    ramanujanSum k N / ((k.totient : ℝ) ^ 2)

/-- `r`-local cross singular-series weight `(χ_exc N).re * (r * c_r(1) / φ(r)^2)`. -/
def exceptionalCrossLocalFactor {r : ℕ} (χ_exc : DirichletCharacter ℂ r) (N : ℕ) : ℝ :=
  (χ_exc (N : ZMod r)).re * ((r : ℝ) * ramanujanSum r 1 / ((r.totient : ℝ) ^ 2))

/-- `r`-local diagonal exceptional singular-series weight `(χ_exc (-1)).re * (r * c_r(N) / φ(r)^2)`. -/
def exceptionalDiagLocalFactor {r : ℕ} (χ_exc : DirichletCharacter ℂ r) (N : ℕ) : ℝ :=
  (χ_exc (-1 : ZMod r)).re * ((r : ℝ) * ramanujanSum r N / ((r.totient : ℝ) ^ 2))

/-- Complete Farey major-arc main term formed by squaring `exceptionalMajorArcLocalModel` across all
triples `(q, a, h) ∈ fareyMajorArcTriples Q_* H`. -/
def exceptionalMajorArcModelMainTerm (M X Q_star H N : ℕ) {r : ℕ}
    (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ t ∈ fareyMajorArcTriples Q_star H,
      (exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2) ^ 2 *
        eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ)))).re

/-- `c_k(1)^2` is the indicator `(if Squarefree k then 1 else 0)` for every `k ≥ 1`. -/
theorem ramanujanSum_one_sq_eq_ite_squarefree (k : ℕ) :
    (ramanujanSum k 1) ^ 2 = if Squarefree k then 1 else 0 := by
  split_ifs with hsq
  · exact ramanujanSum_one_sq_of_squarefree hsq
  · rw [ramanujanSum_one_eq_zero_of_not_squarefree hsq]; norm_num

/-- Bijection between multiples `q ∈ Icc 1 Q_*` of `r` (`r ∣ q`, `0 < r`) and quotients
`k = q / r ∈ Icc 1 (Q_* / r)`. -/
private lemma sum_Icc_dvd_eq_sum_quot {α : Type*} [AddCommMonoid α]
    {Q_star r : ℕ} (hr : 0 < r) (F : ℕ → α) :
    ∑ q ∈ (Icc 1 Q_star).filter (fun q => r ∣ q), F q =
      ∑ k ∈ Icc 1 (Q_star / r), F (r * k) := by
  refine Finset.sum_bij (fun q _ => q / r) ?_ ?_ ?_ ?_
  · intro q hq
    rcases mem_filter.mp hq with ⟨hqI, hdvd⟩
    rcases mem_Icc.mp hqI with ⟨hq1, hqQ⟩
    have hrk : r * (q / r) = q := Nat.mul_div_cancel' hdvd
    have hk1 : 1 ≤ q / r :=
      Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le zero_lt_one hq1) hdvd) hr
    exact mem_Icc.mpr ⟨hk1, Nat.div_le_div_right hqQ⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 : r * (q₁ / r) = q₁ := Nat.mul_div_cancel' (mem_filter.mp hq₁).2
    have h2 : r * (q₂ / r) = q₂ := Nat.mul_div_cancel' (mem_filter.mp hq₂).2
    rw [← h1, ← h2, heq]
  · intro k hk
    rcases mem_Icc.mp hk with ⟨hk1, hkQ⟩
    refine ⟨r * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hk1, ?_⟩, dvd_mul_right r k⟩,
      Nat.mul_div_right k hr⟩
    exact le_trans (Nat.mul_le_mul_left r hkQ) (Nat.mul_div_le Q_star r)
  · intro q hq
    rw [Nat.mul_div_cancel' (mem_filter.mp hq).2]

/-- **Exact Three-Term Closed-Form Major-Arc Formula Retaining an Exceptional Real Quadratic
Character** (cf. Montgomery–Vaughan 1975, §5; Bhowmik–Grimmelt 2026, arXiv:2607.27282):
for **every** `0 < M`, `Q_* : ℕ` (`∀ q ∈ Icc 1 Q_*, q ∣ M`), `X, H, N : ℕ`, and **every**
primitive quadratic Dirichlet character `χ_exc : DirichletCharacter ℂ r` (`[NeZero r]`,
`χ_exc.IsPrimitive`, `χ_exc ^ 2 = 1`),
`exceptionalMajorArcModelMainTerm M X Q_* H N χ_exc =
  cutoffSingularSeries Q_* N * archimedeanKernelIntegral M X H N +
    2 * exceptionalCrossLocalFactor χ_exc N *
      coprimeCutoffSingularSeries Q_* r N * crossArchimedeanKernel M X H N χ_exc +
    exceptionalDiagLocalFactor χ_exc N *
      coprimeCutoffSingularSeries Q_* r N * twistedArchimedeanKernel M X H N χ_exc`. -/
theorem exceptionalMajorArcModelMainTerm_eq_three_terms {M Q_star : ℕ}
    (hM : 0 < M) (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M) (X H N : ℕ)
    {r : ℕ} [NeZero r] {χ_exc : DirichletCharacter ℂ r}
    (hχ : χ_exc.IsPrimitive) (hquad : χ_exc ^ 2 = 1) :
    exceptionalMajorArcModelMainTerm M X Q_star H N χ_exc =
      cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N +
        2 * exceptionalCrossLocalFactor χ_exc N *
          coprimeCutoffSingularSeries Q_star r N * crossArchimedeanKernel M X H N χ_exc +
        exceptionalDiagLocalFactor χ_exc N *
          coprimeCutoffSingularSeries Q_star r N * twistedArchimedeanKernel M X H N χ_exc := by
  classical
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  -- Unfold the triple sum over `q ∈ Icc 1 Q_*`, `a ∈ (range q).filter q.Coprime`, `|h| ≤ H`.
  have htriple :
      ∑ t ∈ fareyMajorArcTriples Q_star H,
        (exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2) ^ 2 *
          eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) =
        ∑ q ∈ Icc 1 Q_star,
          ∑ a ∈ (range q).filter q.Coprime,
            ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
              (exceptionalMajorArcLocalModel M X χ_exc q a h) ^ 2 *
                eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) := by
    unfold fareyMajorArcTriples
    rw [sum_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [sum_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        rw [sum_image]
        intro h₁ _ h₂ _ heq
        exact (Prod.mk.inj (Prod.mk.inj heq).2).2
      · intro a₁ _ a₂ _ hne s hs₁ hs₂ t ht
        rcases mem_image.mp (hs₁ ht) with ⟨h₁, _, heq₁⟩
        rcases mem_image.mp (hs₂ ht) with ⟨h₂, _, heq₂⟩
        rw [← heq₁] at heq₂
        exact (hne (Prod.mk.inj (Prod.mk.inj heq₂).2).1.symm).elim
    · intro q₁ _ q₂ _ hne s hs₁ hs₂ t ht
      have h1 := hs₁ ht
      have h2 := hs₂ ht
      simp only [mem_biUnion, mem_image] at h1 h2
      rcases h1 with ⟨a₁, _, h₁, _, rfl⟩
      rcases h2 with ⟨a₂, _, h₂, _, heq⟩
      exact (hne (Prod.mk.inj heq).1.symm).elim
  -- Factor `eChar M (-majorArcFreq M (q, a, h) * N) = eChar q (-a * N) * eChar M (-h * N)`.
  have heChar_freq : ∀ q ∈ Icc 1 Q_star, ∀ a h,
      eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
        eChar q (-((a : ℤ) * (N : ℤ))) * eChar M (-(h * (N : ℤ))) := by
    intro q hq a h
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (mem_Icc.mp hq).1
    set D : ℕ := M / q
    have hqM : q * D = M := Nat.mul_div_cancel' (hdvdM q hq)
    unfold majorArcFreq
    dsimp only
    rw [eChar_neg_modNat_mul hM]
    change eChar M (-((((a * D : ℕ) : ℤ) + h) * (N : ℤ))) = _
    have hsplit : -((((a * D : ℕ) : ℤ) + h) * (N : ℤ)) =
        -(((a * D : ℕ) : ℤ) * (N : ℤ)) + -(h * (N : ℤ)) := by ring
    rw [hsplit, eChar_add]
    congr 1
    unfold eChar
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hMq_pos : 0 < D := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hqM; exact hM.ne' hqM.symm
    have hMqR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMq_pos.ne'
    have hMR : (M : ℝ) = (q : ℝ) * (D : ℝ) := by exact_mod_cast hqM.symm
    have hargR :
        2 * Real.pi * ((-(((a * D : ℕ) : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (M : ℝ) =
          2 * Real.pi * ((-((a : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (q : ℝ) := by
      rw [hMR]; push_cast; field_simp [hqR, hMqR]
    rw [hargR]
  -- Define the three complex `h`-sums before taking `(1 / M * ·).re`.
  let I₀ : ℂ := ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
    (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))
  let I₁ : ℂ := ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
    flatExpSum M X h * twistedExpSum M X χ_exc h * eChar M (-(h * (N : ℤ)))
  let I₂ : ℂ := ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
    (twistedExpSum M X χ_exc h) ^ 2 * eChar M (-(h * (N : ℤ)))
  -- Evaluate the inner `(a, h)` sum at each `q ∈ Icc 1 Q_*`.
  have hinner_q : ∀ q ∈ Icc 1 Q_star,
      ∑ a ∈ (range q).filter q.Coprime,
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          (exceptionalMajorArcLocalModel M X χ_exc q a h) ^ 2 *
            eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
        (((ramanujanSum q 1 ^ 2 * ramanujanSum q N / ((q.totient : ℝ) ^ 2) : ℝ) : ℂ) * I₀) +
        (if r ∣ q then
          ((2 * exceptionalCrossLocalFactor χ_exc N *
              (if r.Coprime (q / r) then
                ramanujanSum (q / r) 1 ^ 2 * ramanujanSum (q / r) N /
                  (((q / r).totient : ℝ) ^ 2)
              else 0) : ℝ) : ℂ) * I₁ +
          ((exceptionalDiagLocalFactor χ_exc N *
              (if r.Coprime (q / r) then
                ramanujanSum (q / r) 1 ^ 2 * ramanujanSum (q / r) N /
                  (((q / r).totient : ℝ) ^ 2)
              else 0) : ℝ) : ℂ) * I₂
        else 0) := by
    intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (mem_Icc.mp hq).1
    have : NeZero q := ⟨hq_pos.ne'⟩
    have hram_q := sum_coprime_eChar_neg_eq_ramanujanSum hq_pos hq_pos dvd_rfl N
    rw [Nat.div_self hq_pos] at hram_q
    have hram_q' :
        ∑ a ∈ (range q).filter q.Coprime, eChar q (-((a : ℤ) * (N : ℤ))) =
          (ramanujanSum q N : ℂ) := by
      rw [← hram_q]
      refine sum_congr rfl fun a _ => by congr 1; push_cast; ring
    by_cases hdvd : r ∣ q
    · simp only [hdvd, ↓reduceIte]
      have hexp_pt : ∀ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (exceptionalMajorArcLocalModel M X χ_exc q a h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
            (((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) ^ 2 *
              eChar q (-((a : ℤ) * (N : ℤ)))) * I₀ +
            ((2 * ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * (1 / (q.totient : ℂ)) *
              (dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ_exc) (a : ℤ) *
                eChar q (-((a : ℤ) * (N : ℤ))))) * I₁ +
            ((1 / (q.totient : ℂ)) ^ 2 *
              ((dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ_exc) (a : ℤ)) ^ 2 *
                eChar q (-((a : ℤ) * (N : ℤ))))) * I₂) := by
        intro a _
        dsimp only [I₀, I₁, I₂]
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        rw [heChar_freq q hq a h]
        unfold exceptionalMajorArcLocalModel majorArcLocalModel
        simp only [hdvd, ↓reduceDIte]
        ring
      rw [sum_congr rfl hexp_pt, sum_add_distrib, sum_add_distrib,
        ← sum_mul, ← sum_mul, ← sum_mul,
        ← mul_sum, ← mul_sum, ← mul_sum, hram_q']
      obtain ⟨hgauss₁, hgauss₂⟩ := sum_coprime_inducedGaussSum_quadratic hdvd hχ hquad N
      rw [hgauss₁, hgauss₂]
      have hχN_re : ((χ_exc (N : ZMod r)).re : ℂ) = χ_exc (N : ZMod r) :=
        (ofReal_re_apply_of_quadratic hquad (N : ZMod r)).1
      have hχm1_re : ((χ_exc (-1 : ZMod r)).re : ℂ) = χ_exc (-1 : ZMod r) :=
        (ofReal_re_apply_of_quadratic hquad (-1 : ZMod r)).1
      rw [← hχN_re, ← hχm1_re]
      congr 1
      · congr 1
        push_cast; ring
      · congr 1
        · congr 1
          by_cases hcop_rk : r.Coprime (q / r)
          · simp only [eq_true hcop_rk, ↓reduceIte]
            set k : ℕ := q / r
            have hrk : r * k = q := Nat.mul_div_cancel' hdvd
            have hram_rk : ramanujanSum q 1 = ramanujanSum r 1 * ramanujanSum k 1 := by
              rw [← hrk]; exact ramanujanSum_mul_of_coprime hcop_rk 1
            have htot_rk : q.totient = r.totient * k.totient := by
              rw [← hrk]; exact Nat.totient_mul hcop_rk
            unfold exceptionalCrossLocalFactor
            rw [hram_rk, htot_rk]
            push_cast; ring
          · simp only [eq_false hcop_rk, ↓reduceIte]
            push_cast; ring
        · congr 1
          by_cases hcop_rk : r.Coprime (q / r)
          · simp only [eq_true hcop_rk, ↓reduceIte]
            set k : ℕ := q / r
            have hrk : r * k = q := Nat.mul_div_cancel' hdvd
            have htot_rk : q.totient = r.totient * k.totient := by
              rw [← hrk]; exact Nat.totient_mul hcop_rk
            unfold exceptionalDiagLocalFactor
            rw [htot_rk]
            push_cast; ring
          · simp only [eq_false hcop_rk, ↓reduceIte]
            push_cast; ring
    · simp only [hdvd, ↓reduceIte, add_zero]
      have hexp_pt : ∀ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (exceptionalMajorArcLocalModel M X χ_exc q a h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
            (((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) ^ 2 *
              eChar q (-((a : ℤ) * (N : ℤ)))) * I₀ := by
        intro a _
        dsimp only [I₀]
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [heChar_freq q hq a h]
        unfold exceptionalMajorArcLocalModel majorArcLocalModel
        simp only [hdvd, ↓reduceDIte, add_zero]
        ring
      rw [sum_congr rfl hexp_pt, ← sum_mul, ← mul_sum, hram_q']
      congr 1
      push_cast; ring
  -- Now sum over `q ∈ Icc 1 Q_*`.
  unfold exceptionalMajorArcModelMainTerm
  rw [htriple, sum_congr rfl hinner_q, sum_add_distrib]
  -- Evaluate the first (`I₀`) sum over `q ∈ Icc 1 Q_*`.
  have hsum₀ :
      ∑ q ∈ Icc 1 Q_star,
        (((ramanujanSum q 1 ^ 2 * ramanujanSum q N / ((q.totient : ℝ) ^ 2) : ℝ) : ℂ) * I₀) =
        (cutoffSingularSeries Q_star N : ℂ) * I₀ := by
    rw [← sum_mul]
    congr 1
    rw [← Complex.ofReal_sum]
    congr 1
    unfold cutoffSingularSeries
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [ramanujanSum_one_sq_eq_ite_squarefree q]
    split_ifs <;> ring
  -- Evaluate the `r ∣ q` (`I₁` and `I₂`) sum over `q ∈ Icc 1 Q_*`.
  have hsum₁₂ :
      ∑ q ∈ Icc 1 Q_star,
        (if r ∣ q then
          ((2 * exceptionalCrossLocalFactor χ_exc N *
              (if r.Coprime (q / r) then
                ramanujanSum (q / r) 1 ^ 2 * ramanujanSum (q / r) N /
                  (((q / r).totient : ℝ) ^ 2)
              else 0) : ℝ) : ℂ) * I₁ +
          ((exceptionalDiagLocalFactor χ_exc N *
              (if r.Coprime (q / r) then
                ramanujanSum (q / r) 1 ^ 2 * ramanujanSum (q / r) N /
                  (((q / r).totient : ℝ) ^ 2)
              else 0) : ℝ) : ℂ) * I₂
        else 0) =
        ((2 * exceptionalCrossLocalFactor χ_exc N *
            coprimeCutoffSingularSeries Q_star r N : ℝ) : ℂ) * I₁ +
        ((exceptionalDiagLocalFactor χ_exc N *
            coprimeCutoffSingularSeries Q_star r N : ℝ) : ℂ) * I₂ := by
    rw [← sum_filter, sum_Icc_dvd_eq_sum_quot hr_pos]
    have hquot : ∀ k ∈ Icc 1 (Q_star / r), (r * k) / r = k :=
      fun k _ => Nat.mul_div_right k hr_pos
    have hrew : ∀ k ∈ Icc 1 (Q_star / r),
        ((2 * exceptionalCrossLocalFactor χ_exc N *
            (if r.Coprime ((r * k) / r) then
              ramanujanSum ((r * k) / r) 1 ^ 2 * ramanujanSum ((r * k) / r) N /
                ((((r * k) / r).totient : ℝ) ^ 2)
            else 0) : ℝ) : ℂ) * I₁ +
        ((exceptionalDiagLocalFactor χ_exc N *
            (if r.Coprime ((r * k) / r) then
              ramanujanSum ((r * k) / r) 1 ^ 2 * ramanujanSum ((r * k) / r) N /
                ((((r * k) / r).totient : ℝ) ^ 2)
            else 0) : ℝ) : ℂ) * I₂ =
        (((2 * exceptionalCrossLocalFactor χ_exc N : ℝ) : ℂ) *
          ((if r.Coprime k then
              ramanujanSum k 1 ^ 2 * ramanujanSum k N / ((k.totient : ℝ) ^ 2)
            else 0 : ℝ) : ℂ)) * I₁ +
        (((exceptionalDiagLocalFactor χ_exc N : ℝ) : ℂ) *
          ((if r.Coprime k then
              ramanujanSum k 1 ^ 2 * ramanujanSum k N / ((k.totient : ℝ) ^ 2)
            else 0 : ℝ) : ℂ)) * I₂ := by
      intro k hk
      rw [hquot k hk]
      push_cast; ring
    rw [sum_congr rfl hrew, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
    have hcop_ser :
        ∑ k ∈ Icc 1 (Q_star / r),
          ((if r.Coprime k then
              ramanujanSum k 1 ^ 2 * ramanujanSum k N / ((k.totient : ℝ) ^ 2)
            else 0 : ℝ) : ℂ) =
          (coprimeCutoffSingularSeries Q_star r N : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      unfold coprimeCutoffSingularSeries
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [ramanujanSum_one_sq_eq_ite_squarefree k]
      split_ifs <;> ring
    rw [hcop_ser]
    push_cast; ring
  rw [hsum₀, hsum₁₂]
  have hre_mul : ∀ (c : ℝ) (z : ℂ),
      ((1 / (M : ℂ)) * ((c : ℂ) * z)).re = c * ((1 / (M : ℂ)) * z).re := by
    intro c z
    have h1 : (1 / (M : ℂ)) * ((c : ℂ) * z) = (c : ℂ) * ((1 / (M : ℂ)) * z) := by ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_add, mul_add, Complex.add_re, Complex.add_re, hre_mul, hre_mul, hre_mul]
  unfold archimedeanKernelIntegral crossArchimedeanKernel twistedArchimedeanKernel
  dsimp only [I₀, I₁, I₂]
  ring

/-! ### Section 2: Unconditional Even-Target Vanishing & $1/3$ Singular-Series Contraction (`r ≥ 5`) -/

/-- Whenever `r` is non-squarefree (e.g. `4 ∣ r`, `8 ∣ r`) or shares any common factor with `N`
(in particular for every even `N = 2 * m` whenever `2 ∣ r`), the `r`-local cross singular-series
factor vanishes identically. -/
theorem exceptionalCrossLocalFactor_eq_zero_of_not_squarefree_or_not_coprime
    {r : ℕ} [NeZero r] (χ_exc : DirichletCharacter ℂ r) {N : ℕ}
    (h : ¬ Squarefree r ∨ ¬ r.Coprime N) :
    exceptionalCrossLocalFactor χ_exc N = 0 := by
  unfold exceptionalCrossLocalFactor
  rcases h with hnsq | hncop
  · rw [ramanujanSum_one_eq_zero_of_not_squarefree hnsq]; ring
  · have hnu : ¬ IsUnit (N : ZMod r) :=
      fun hu => hncop ((ZMod.isUnit_iff_coprime N r).mp hu).symm
    rw [MulChar.map_nonunit χ_exc hnu]; simp

/-- `truncatedSingularSeries r (2 * m)` is nonnegative for every `r ≠ 0` and every `m : ℕ`. -/
theorem truncatedSingularSeries_two_mul_nonneg {r : ℕ} (hr : r ≠ 0) (m : ℕ) :
    0 ≤ truncatedSingularSeries r (2 * m) := by
  rw [truncatedSingularSeries_eq_euler_prod hr (2 * m)]
  refine Finset.prod_nonneg fun p hp => ?_
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  rw [ramanujanSum_prime hpr (2 * m)]
  split_ifs with hdvd
  · positivity
  · have hp_ne2 : p ≠ 2 := fun h2 => hdvd (h2 ▸ dvd_mul_right 2 m)
    have hp3 : 3 ≤ p := by have h2 := hpr.two_le; omega
    have hu2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    have hsq4 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hinv : (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq4
    have hrew : 1 + (-1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) =
        1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2) := by ring
    linarith

/-- For any squarefree `r`, `φ(r) = ∏_{p ∈ r.primeFactors} (p - 1)`. -/
private lemma totient_eq_prod_primeFactors_of_squarefree {r : ℕ} (hsq : Squarefree r) :
    r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
  have hprod : r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  conv_lhs => rw [hprod]
  have hpr : ∀ p ∈ r.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  revert hpr
  generalize r.primeFactors = S
  intro hpr
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hpr p (mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
    rw [prod_insert hpT, prod_insert hpT, Nat.totient_mul hcop, Nat.totient_prime hp, ih hT]

/-- **Unconditional $1/3$ Singular-Series Contraction Dominance Across All Conductors `r ≥ 5`**:
for **every** modulus `5 ≤ r`, **every** quadratic character `χ_exc : DirichletCharacter ℂ r`
(`χ_exc ^ 2 = 1`), and **every** even integer `2 * m` (`m : ℕ`),
`|exceptionalCrossLocalFactor χ_exc (2 * m)| ≤ (1 / 3) * truncatedSingularSeries r (2 * m)`. -/
theorem abs_exceptionalCrossLocalFactor_two_mul_le_third {r : ℕ} (hr5 : 5 ≤ r)
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (m : ℕ) :
    |exceptionalCrossLocalFactor χ_exc (2 * m)| ≤
      (1 / 3 : ℝ) * truncatedSingularSeries r (2 * m) := by
  have hr_ne : r ≠ 0 := by omega
  have : NeZero r := ⟨hr_ne⟩
  by_cases hcond : Squarefree r ∧ r.Coprime (2 * m)
  · rcases hcond with ⟨hsq, hcop⟩
    have hnot_dvd2 : ¬ (2 ∣ r) := by
      intro h2
      have h2_gcd : 2 ∣ Nat.gcd r (2 * m) := Nat.dvd_gcd h2 (dvd_mul_right 2 m)
      rw [hcop.gcd_eq_one] at h2_gcd
      norm_num at h2_gcd
    -- Since `r ≥ 5` is odd and squarefree, `r` has at least one prime factor `p₀ ≥ 5`.
    have hex_p5 : ∃ p₀ ∈ r.primeFactors, 5 ≤ p₀ := by
      by_contra hno
      push Not at hno
      have hsub3 : r.primeFactors ⊆ ({3} : Finset ℕ) := by
        intro p hp
        have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hlt5 : p < 5 := hno p hp
        have hp2 : 2 ≤ p := hpr.two_le
        have hp_ne2 : p ≠ 2 := fun h2 => hnot_dvd2 (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
        have hp_ne4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hpr) (by decide)
        exact Finset.mem_singleton.mpr (by omega)
      have hr_le3 : r ≤ 3 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq]
        calc
          ∏ p ∈ r.primeFactors, p
              ≤ ∏ p ∈ ({3} : Finset ℕ), p :=
                Finset.prod_le_prod_of_subset_of_one_le hsub3
                  (fun q hq _ => by rw [Finset.mem_singleton.mp hq]; norm_num)
          _ = 3 := by simp
      omega
    rcases hex_p5 with ⟨p₀, hp₀_mem, hp₀_5⟩
    -- Bound `|exceptionalCrossLocalFactor χ_exc (2 * m)| ≤ r / φ(r)^2`.
    have habs_chi : |(χ_exc ((2 * m : ℕ) : ZMod r)).re| ≤ 1 :=
      (ofReal_re_apply_of_quadratic hquad ((2 * m : ℕ) : ZMod r)).2
    have habs_ram1 : |ramanujanSum r 1| = 1 := by
      have hsq1 := ramanujanSum_one_sq_of_squarefree hsq
      rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
      · rw [h1, abs_one]
      · rw [hm1, abs_neg, abs_one]
    have hlhs_le :
        |exceptionalCrossLocalFactor χ_exc (2 * m)| ≤
          (r : ℝ) / ((r.totient : ℝ) ^ 2) := by
      unfold exceptionalCrossLocalFactor
      rw [abs_mul, abs_div, abs_mul, habs_ram1, mul_one,
        abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)),
        abs_of_nonneg (sq_nonneg (r.totient : ℝ))]
      calc
        |(χ_exc ((2 * m : ℕ) : ZMod r)).re| * ((r : ℝ) / ((r.totient : ℝ) ^ 2))
            ≤ 1 * ((r : ℝ) / ((r.totient : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right habs_chi (by positivity)
        _ = (r : ℝ) / ((r.totient : ℝ) ^ 2) := one_mul _
    -- Rewrite `r / φ(r)^2` as an Euler product over `r.primeFactors`.
    have hprod_lhs :
        (r : ℝ) / ((r.totient : ℝ) ^ 2) =
          ∏ p ∈ r.primeFactors, ((p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      have hr_cast : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        rw [Nat.cast_prod]
      have htot_cast : ((r.totient : ℝ) ^ 2) =
          ∏ p ∈ r.primeFactors, (((p - 1 : ℕ) : ℝ) ^ 2) := by
        rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod, ← Finset.prod_pow]
      rw [hr_cast, htot_cast, Finset.prod_div_distrib]
    -- Rewrite `truncatedSingularSeries r (2 * m)` as an Euler product with `c_p(2 * m) = -1`.
    have hprod_rhs :
        truncatedSingularSeries r (2 * m) =
          ∏ p ∈ r.primeFactors, (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      rw [truncatedSingularSeries_eq_euler_prod hr_ne (2 * m)]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hndvd : ¬ (p ∣ 2 * m) := by
        intro hd
        have hg : p ∣ Nat.gcd r (2 * m) := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
        rw [hcop.gcd_eq_one] at hg
        exact hpr.not_dvd_one hg
      rw [ramanujanSum_prime hpr (2 * m)]
      simp only [hndvd, ↓reduceIte]
      ring
    -- Factor-by-factor inequality with `1 / 3` gain at `p₀ ≥ 5`.
    have hfac_le : ∀ p ∈ r.primeFactors,
        0 ≤ (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) ∧
          (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) ≤ 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2) := by
      intro p hp
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h2 => hnot_dvd2 (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp3 : 3 ≤ p := by have h2 := hpr.two_le; omega
      set u : ℝ := ((p - 1 : ℕ) : ℝ)
      have hu2 : 2 ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ p - 1)
      have hu_pos : 0 < u ^ 2 := by positivity
      have hp_eq : (p : ℝ) = u + 1 := by
        dsimp [u]; rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
      refine ⟨by positivity, ?_⟩
      rw [hp_eq, one_sub_div hu_pos.ne', div_le_div_iff_of_pos_right hu_pos]
      nlinarith
    have hp₀_gain :
        (p₀ : ℝ) / (((p₀ - 1 : ℕ) : ℝ) ^ 2) ≤
          (1 / 3 : ℝ) * (1 - 1 / (((p₀ - 1 : ℕ) : ℝ) ^ 2)) := by
      set u : ℝ := ((p₀ - 1 : ℕ) : ℝ)
      have hu4 : 4 ≤ u := by dsimp [u]; exact_mod_cast (by omega : 4 ≤ p₀ - 1)
      have hu_pos : 0 < u ^ 2 := by positivity
      have hp₀_eq : (p₀ : ℝ) = u + 1 := by
        dsimp [u]; rw [Nat.cast_sub (by omega : 1 ≤ p₀)]; push_cast; ring
      rw [hp₀_eq, one_sub_div hu_pos.ne', mul_div_assoc',
        div_le_div_iff_of_pos_right hu_pos]
      nlinarith
    have hprod_mono : ∀ (S : Finset ℕ),
        (∀ p ∈ S, 0 ≤ (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) ∧
          (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) ≤ 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) →
        0 ≤ ∏ p ∈ S, ((p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) ∧
          ∏ p ∈ S, ((p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) ≤
            ∏ p ∈ S, (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert q T hqT ih =>
        intro hST
        have hq := hST q (mem_insert_self q T)
        have hT := ih (fun p hp => hST p (mem_insert_of_mem hp))
        rw [prod_insert hqT, prod_insert hqT]
        exact ⟨mul_nonneg hq.1 hT.1,
          mul_le_mul hq.2 hT.2 hT.1 (le_trans hq.1 hq.2)⟩
    refine hlhs_le.trans ?_
    rw [hprod_lhs, hprod_rhs,
      ← Finset.mul_prod_erase r.primeFactors (fun p => (p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) hp₀_mem,
      ← Finset.mul_prod_erase r.primeFactors (fun p => 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) hp₀_mem]
    obtain ⟨hrest_lhs_nn, hrest⟩ :=
      hprod_mono (r.primeFactors.erase p₀) (fun p hp => hfac_le p (mem_of_mem_erase hp))
    calc
      ((p₀ : ℝ) / (((p₀ - 1 : ℕ) : ℝ) ^ 2)) *
          ∏ p ∈ r.primeFactors.erase p₀, ((p : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2))
          ≤ ((1 / 3 : ℝ) * (1 - 1 / (((p₀ - 1 : ℕ) : ℝ) ^ 2))) *
              ∏ p ∈ r.primeFactors.erase p₀, (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul hp₀_gain hrest hrest_lhs_nn
              (mul_nonneg (by norm_num)
                (le_trans (hfac_le p₀ hp₀_mem).1 (hfac_le p₀ hp₀_mem).2))
      _ = (1 / 3 : ℝ) *
            ((1 - 1 / (((p₀ - 1 : ℕ) : ℝ) ^ 2)) *
              ∏ p ∈ r.primeFactors.erase p₀, (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2))) := by
            ring
  · have hzero := exceptionalCrossLocalFactor_eq_zero_of_not_squarefree_or_not_coprime
      χ_exc (not_and_or.mp hcond)
    rw [hzero, abs_zero]
    exact mul_nonneg (by norm_num) (truncatedSingularSeries_two_mul_nonneg hr_ne m)

/-- **Effective Real-Zero Singular-Series Contraction Corollary**:
any nontrivial quadratic Dirichlet character `χ_exc : DirichletCharacter ℂ r` (`[NeZero r]`,
`χ_exc ≠ 1`, `χ_exc ^ 2 = 1`) that vanishes at **any** positive real `β > 0`
(`LFunction χ_exc β = 0`) automatically has modulus `5 ≤ r` and satisfies the `1 / 3`
singular-series contraction bound at **every** even integer `2 * m`. -/
theorem abs_exceptionalCrossLocalFactor_two_mul_le_third_of_real_zero
    {r : ℕ} [NeZero r] {χ_exc : DirichletCharacter ℂ r}
    (hχ_ne1 : χ_exc ≠ 1) (hquad : χ_exc ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hzero : DirichletCharacter.LFunction χ_exc (β : ℂ) = 0) (m : ℕ) :
    5 ≤ r ∧
      |exceptionalCrossLocalFactor χ_exc (2 * m)| ≤
        (1 / 3 : ℝ) * truncatedSingularSeries r (2 * m) := by
  have hr5 : 5 ≤ r := five_le_modulus_of_LFunction_real_zero hχ_ne1 hβ hzero
  exact ⟨hr5, abs_exceptionalCrossLocalFactor_two_mul_le_third hr5 hquad m⟩

/-! ### Section 3: Non-Exceptional Character AP Isolation & Gauss-Sum Pointwise Major-Arc Error Bound -/

open scoped Classical in
/-- Exceptional-character-subtracted odd AP discrepancy: subtracts both the coprime principal
average and (whenever `r ∣ q`) the single induced quadratic character `changeLevel hdvd χ_exc`
contribution from `oddPrimeCountAP t q b`. -/
def nonExceptionalOddAPDiscrepancy (t q b : ℕ) {r : ℕ}
    (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  oddPrimeCountAP t q b -
    (1 / (q.totient : ℝ)) * ∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n -
    if hdvd : r ∣ q then
      (1 / (q.totient : ℝ)) *
        (((DirichletCharacter.changeLevel hdvd χ_exc) ((b : ZMod q)⁻¹)).re *
          ∑ n ∈ Icc 1 t,
            oddVonMangoldt n * ((DirichletCharacter.changeLevel hdvd χ_exc) (n : ZMod q)).re)
    else 0

open scoped Classical in
/-- **Exact Character-Orthogonality Isolation of Non-Exceptional Characters**:
for every `q ≥ 1` (`[NeZero q]`), `r ≥ 1` (`[NeZero r]`), nontrivial quadratic character
`χ_exc : DirichletCharacter ℂ r` (`χ_exc ≠ 1`, `χ_exc ^ 2 = 1`), coprime `b < q`, and `t : ℕ`,
`nonExceptionalOddAPDiscrepancy t q b χ_exc` equals the character sum strictly over
`χ ∉ {1, changeLevel hdvd χ_exc}`, completely excluding the exceptional real quadratic character. -/
theorem nonExceptionalOddAPDiscrepancy_eq_erased_charSum {q b r : ℕ} [NeZero q] [NeZero r]
    (hb_lt : b < q) (hb_cop : q.Coprime b)
    {χ_exc : DirichletCharacter ℂ r} (hχ_ne1 : χ_exc ≠ 1) (hquad : χ_exc ^ 2 = 1) (t : ℕ) :
    nonExceptionalOddAPDiscrepancy t q b χ_exc =
      ((1 / (q.totient : ℂ)) *
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).erase
            (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1),
          χ ((b : ZMod q)⁻¹) *
            (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q))).re := by
  unfold nonExceptionalOddAPDiscrepancy
  rw [oddPrimeCountAP_sub_coprimeAvg_eq_nontriv_charSum hb_lt hb_cop t]
  by_cases hdvd : r ∣ q
  · simp only [hdvd, ↓reduceDIte]
    set χ_q : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdvd χ_exc
    have hχq_ne1 : χ_q ≠ 1 :=
      fun h => hχ_ne1 ((DirichletCharacter.changeLevel_eq_one_iff hdvd).mp h)
    have hχq_quad : χ_q ^ 2 = 1 := by
      dsimp [χ_q]
      rw [← map_pow, hquad, map_one]
    have hmem : χ_q ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 :=
      mem_erase.mpr ⟨hχq_ne1, mem_univ χ_q⟩
    have hsplit := Finset.add_sum_erase
      ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1)
      (fun χ => χ ((b : ZMod q)⁻¹) *
        (∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)))
      hmem
    rw [← hsplit, mul_add, Complex.add_re]
    have hterm_re :
        ((1 / (q.totient : ℂ)) *
          (χ_q ((b : ZMod q)⁻¹) *
            ∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ_q (n : ZMod q))).re =
          (1 / (q.totient : ℝ)) *
            ((χ_q ((b : ZMod q)⁻¹)).re *
              ∑ n ∈ Icc 1 t, oddVonMangoldt n * (χ_q (n : ZMod q)).re) := by
      have h1 : χ_q ((b : ZMod q)⁻¹) = ((χ_q ((b : ZMod q)⁻¹)).re : ℂ) :=
        (ofReal_re_apply_of_quadratic hχq_quad ((b : ZMod q)⁻¹)).1.symm
      have h2 : ∀ n ∈ Icc 1 t,
          (oddVonMangoldt n : ℂ) * χ_q (n : ZMod q) =
            ((oddVonMangoldt n * (χ_q (n : ZMod q)).re : ℝ) : ℂ) := by
        intro n _
        rw [← (ofReal_re_apply_of_quadratic hχq_quad (n : ZMod q)).1]
        push_cast; rfl
      conv_lhs => rw [h1, sum_congr rfl h2, ← Complex.ofReal_sum]
      have hc :
          (1 / (q.totient : ℂ)) *
              (((χ_q ((b : ZMod q)⁻¹)).re : ℂ) *
                ((∑ n ∈ Icc 1 t, oddVonMangoldt n * (χ_q (n : ZMod q)).re : ℝ) : ℂ)) =
            (((1 / (q.totient : ℝ)) *
              ((χ_q ((b : ZMod q)⁻¹)).re *
                ∑ n ∈ Icc 1 t, oddVonMangoldt n * (χ_q (n : ZMod q)).re) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hterm_re]
    ring
  · simp only [hdvd, ↓reduceDIte, sub_zero, Finset.erase_idem]

/-- **Pointwise Gauss-Sum Major-Arc Error Bound Isolating Non-Exceptional Characters**:
for any `0 < M`, `0 < q`, `q ∣ M`, `q.Coprime a`, `h : ℤ`, and quadratic character
`χ_exc : DirichletCharacter ℂ r` (`[NeZero r]`, `χ_exc ^ 2 = 1`), if:
- `|oddPrimeCountAP t 1 0 - t| ≤ E₁` for all `t ∈ Icc 1 (X - 1)` (the Siegel-zero-free `q = 1`
  Chebyshev/PNT error), and
- `|nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤ E_ne` for all coprime `b < q` and
  `t ∈ Icc 1 (X - 1)` (excluding `changeLevel hdvd χ_exc`),
then
`‖expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) -
    exceptionalMajorArcLocalModel M X χ_exc q a h‖ ≤
  3 * ω_odd(q) * log(X - 1) +
    (φ(q) * E_ne + E₁ / φ(q)) * (1 + 2π |h| (X - 1) / M)`. -/
theorem norm_expSum_sub_exceptionalMajorArcLocalModel_le {M X q a r : ℕ} [NeZero r]
    (hM : 0 < M) (hq : 0 < q) (hdvdM : q ∣ M) (hcop_a : q.Coprime a) (h : ℤ)
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1)
    {E₁ E_ne : ℝ} (hE₁ : 0 ≤ E₁) (hE_ne : 0 ≤ E_ne)
    (hPNT₁ : ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t 1 0 - (t : ℝ)| ≤ E₁)
    (hAP_ne : ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
      |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤ E_ne) :
    ‖expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) -
        exceptionalMajorArcLocalModel M X χ_exc q a h‖ ≤
      3 * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
        ((q.totient : ℝ) * E_ne + E₁ / (q.totient : ℝ)) *
          (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  let S_q := (range q).filter q.Coprime
  let L := X - 1
  let W_arch : ℝ := 1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * (L : ℝ) / (M : ℝ)
  have hW_nn : 0 ≤ W_arch := by dsimp [W_arch]; positivity
  let R_ram : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log (L : ℝ)
  have hR_ram_ge :
      ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n ≤ R_ram :=
    oddNonCoprimeSum_le_oddPrimeFactors_mul_log hq.ne' X
  have hΛ_nn : ∀ n : ℕ, 0 ≤ oddVonMangoldt n := by
    intro n; rw [oddVonMangoldt_eq_ite_even]
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hR_ram_nn : 0 ≤ R_ram :=
    le_trans (sum_nonneg fun n _ => hΛ_nn n) hR_ram_ge
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) :=
    Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  set D : ℕ := M / q
  have hMq : q * D = M := Nat.mul_div_cancel' hdvdM
  -- Helper rewriting `eChar M (a * (M / q) * b) = eChar q (a * b)`.
  have heChar_Mq : ∀ b : ℕ,
      eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) = eChar q ((a : ℤ) * (b : ℤ)) := by
    intro b
    change eChar M (((a * D : ℕ) : ℤ) * (b : ℤ)) = eChar q ((a : ℤ) * (b : ℤ))
    unfold eChar
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hMq_pos : 0 < D := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hMq; exact hM.ne' hMq.symm
    have hMqR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMq_pos.ne'
    have hMR : (M : ℝ) = (q : ℝ) * (D : ℝ) := by exact_mod_cast hMq.symm
    have hargR :
        2 * Real.pi * ((((a * D : ℕ) : ℤ) * (b : ℤ) : ℤ) : ℝ) / (M : ℝ) =
          2 * Real.pi * (((a : ℤ) * (b : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
      rw [hMR]; push_cast; field_simp [hqR, hMqR]
    rw [hargR]
  -- 1. Split `expSum` into non-coprime ramification `E_ram₁` and coprime residue-class sums.
  let E_ram₁ : ℂ := ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
    (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))
  have hnorm_ram₁ : ‖E_ram₁‖ ≤ R_ram := by
    calc
      ‖E_ram₁‖ ≤ ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          ‖(oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
        refine sum_congr rfl fun n _ => ?_
        rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_of_nonneg (hΛ_nn n)]
      _ ≤ R_ram := hR_ram_ge
  have hexp_split :
      expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) =
        E_ram₁ +
          ∑ b ∈ S_q,
            eChar q ((a : ℤ) * (b : ℤ)) *
              ∑ n ∈ Icc 1 L,
                ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)) := by
    unfold expSum
    change ∑ n ∈ Icc 1 L, _ = _
    rw [← sum_filter_add_sum_filter_not (Icc 1 L) (fun n => q.Coprime n), add_comm]
    congr 1
    have hbi : (Icc 1 L).filter (fun n => q.Coprime n) =
        S_q.biUnion (fun b => (Icc 1 L).filter (fun n => n % q = b)) := by
      ext n
      simp only [mem_filter, mem_biUnion, S_q, mem_range]
      constructor
      · rintro ⟨hnL, hcn⟩
        refine ⟨n % q, ⟨Nat.mod_lt n hq, ?_⟩, hnL, rfl⟩
        rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcn
      · rintro ⟨b, ⟨_, hcb⟩, hnL, rfl⟩
        refine ⟨hnL, ?_⟩
        rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime]
    rw [hbi, sum_biUnion]
    · refine sum_congr rfl fun b _ => ?_
      rw [← heChar_Mq b, sum_filter]
      refine (sum_congr rfl fun n _ => ?_).trans (mul_sum _ _ _).symm
      by_cases hnb : n % q = b
      · simp only [hnb, ↓reduceIte]
        unfold majorArcFreq
        dsimp only
        rw [eChar_modNat_mul hM]
        have hdiv_n : n = q * (n / q) + b := by rw [← hnb]; exact (Nat.div_add_mod n q).symm
        have harg : (((a * (M / q) : ℕ) : ℤ) + h) * (n : ℤ) =
            (((a * (M / q) : ℕ) : ℤ) * (b : ℤ) + h * (n : ℤ)) +
              ((a * (n / q) : ℕ) : ℤ) * (M : ℤ) := by
          have hnat : (a * (M / q)) * n = (a * (M / q)) * b + (a * (n / q)) * M := by
            calc
              (a * (M / q)) * n = (a * (M / q)) * (q * (n / q) + b) := by nth_rw 1 [hdiv_n]
              _ = (a * (M / q)) * b + (a * (n / q)) * (q * (M / q)) := by ring
              _ = (a * (M / q)) * b + (a * (n / q)) * M := by rw [hMq]
          have hint : ((a * (M / q) : ℕ) : ℤ) * (n : ℤ) =
              ((a * (M / q) : ℕ) : ℤ) * (b : ℤ) + ((a * (n / q) : ℕ) : ℤ) * (M : ℤ) := by
            exact_mod_cast hnat
          linarith
        rw [harg, eChar_add_int_mul M hM, eChar_add]
        ring
      · simp [hnb]
    · intro b₁ _ b₂ _ hne s hs₁ hs₂ n hn
      exact (hne ((mem_filter.mp (hs₁ hn)).2.symm.trans (mem_filter.mp (hs₂ hn)).2)).elim
  -- 2. Compare the principal coprime wave `(c_q(1) / φ(q)) ∑_{(n, q)=1} Λ_odd(n) e_M(h n)` against
  --    `majorArcLocalModel M X q h = (c_q(1) / φ(q)) flatExpSum M X h`.
  let U_cop : ℂ := ∑ n ∈ Icc 1 L,
    ((if q.Coprime n then oddVonMangoldt n else 0 : ℝ) : ℂ) * eChar M (h * (n : ℤ))
  have hram_abs_le1 : |ramanujanSum q 1| ≤ 1 := by
    by_cases hsq : Squarefree q
    · have h1 := ramanujanSum_one_sq_of_squarefree hsq
      rcases sq_eq_one_iff.mp h1 with hp | hm
      · rw [hp, abs_one]
      · rw [hm, abs_neg, abs_one]
    · rw [ramanujanSum_one_eq_zero_of_not_squarefree hsq, abs_zero]; norm_num
  have hprinc_diff :
      ‖((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
          majorArcLocalModel M X q h‖ ≤
        R_ram + (E₁ / (q.totient : ℝ)) * W_arch := by
    unfold majorArcLocalModel
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos htot_pos]
    have hcoeff_le : |ramanujanSum q 1| / (q.totient : ℝ) ≤ 1 / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hram_abs_le1 htot_pos.le
    -- Decompose `U_cop - flatExpSum M X h` into `(∑ Λ_odd e_M - flatExpSum)` minus non-coprime sum.
    let S_pnt : ℂ := ∑ n ∈ Icc 1 L,
      ((oddVonMangoldt n - 1 : ℝ) : ℂ) * eChar M (h * (n : ℤ))
    let E_ram₂ : ℂ := ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
      (oddVonMangoldt n : ℂ) * eChar M (h * (n : ℤ))
    have hU_sub : U_cop - flatExpSum M X h = S_pnt - E_ram₂ := by
      dsimp only [U_cop, S_pnt, E_ram₂]
      unfold flatExpSum
      change _ - ∑ n ∈ Icc 1 L, eChar M (h * (n : ℤ)) = _
      rw [sum_filter]
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> push_cast <;> ring
    have hnorm_pnt : ‖S_pnt‖ ≤ E₁ * W_arch := by
      refine norm_sum_Icc_mul_eChar_le hM (fun n => oddVonMangoldt n - 1) L h hE₁ ?_
      intro t ht
      have hsum_d :
          ∑ n ∈ Icc 1 t, (oddVonMangoldt n - 1) = oddPrimeCountAP t 1 0 - (t : ℝ) := by
        rw [sum_sub_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
        unfold oddPrimeCountAP
        congr 1
        have hfilt : (Icc 1 t).filter (fun n => n % 1 = 0) = Icc 1 t :=
          filter_true_of_mem fun n _ => Nat.mod_one n
        rw [hfilt]
      rw [hsum_d]
      exact hPNT₁ t ht
    have hnorm_ram₂ : ‖E_ram₂‖ ≤ R_ram := by
      calc
        ‖E_ram₂‖ ≤ ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
            ‖(oddVonMangoldt n : ℂ) * eChar M (h * (n : ℤ))‖ := norm_sum_le _ _
        _ = ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
          refine sum_congr rfl fun n _ => ?_
          rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_of_nonneg (hΛ_nn n)]
        _ ≤ R_ram := hR_ram_ge
    have hU_norm : ‖U_cop - flatExpSum M X h‖ ≤ R_ram + E₁ * W_arch := by
      rw [hU_sub]
      calc
        ‖S_pnt - E_ram₂‖ ≤ ‖S_pnt‖ + ‖E_ram₂‖ := norm_sub_le _ _
        _ ≤ E₁ * W_arch + R_ram := add_le_add hnorm_pnt hnorm_ram₂
        _ = R_ram + E₁ * W_arch := add_comm _ _
    have hdiv_le1 : 1 / (q.totient : ℝ) ≤ 1 := by
      rw [div_le_iff₀ htot_pos]; linarith
    have hram_mul_le : (1 / (q.totient : ℝ)) * R_ram ≤ R_ram := by
      nlinarith [mul_le_mul_of_nonneg_right hdiv_le1 hR_ram_nn]
    calc
      (|ramanujanSum q 1| / (q.totient : ℝ)) * ‖U_cop - flatExpSum M X h‖
          ≤ (1 / (q.totient : ℝ)) * (R_ram + E₁ * W_arch) :=
            mul_le_mul hcoeff_le hU_norm (norm_nonneg _) (by positivity)
      _ = (1 / (q.totient : ℝ)) * R_ram + (E₁ / (q.totient : ℝ)) * W_arch := by ring
      _ ≤ R_ram + (E₁ / (q.totient : ℝ)) * W_arch := by linarith
  -- 3. Assemble the per-residue non-exceptional difference `d_ne(b, n)` via `norm_sum_Icc_mul_eChar_le`.
  let d_ne : ℕ → ℕ → ℝ := fun b n =>
    (if n % q = b then oddVonMangoldt n else 0) -
      (1 / (q.totient : ℝ)) * (if q.Coprime n then oddVonMangoldt n else 0) -
      if hdvd : r ∣ q then
        (1 / (q.totient : ℝ)) *
          (((DirichletCharacter.changeLevel hdvd χ_exc) ((b : ZMod q)⁻¹)).re *
            (oddVonMangoldt n *
              ((DirichletCharacter.changeLevel hdvd χ_exc) (n : ZMod q)).re))
      else 0
  have hd_ne_sum : ∀ b ∈ S_q, ∀ t ∈ Icc 1 L,
      |∑ n ∈ Icc 1 t, d_ne b n| ≤ E_ne := by
    intro b hb t ht
    have heq_disc : ∑ n ∈ Icc 1 t, d_ne b n = nonExceptionalOddAPDiscrepancy t q b χ_exc := by
      dsimp only [d_ne]
      unfold nonExceptionalOddAPDiscrepancy oddPrimeCountAP
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_filter, ← mul_sum, ← sum_filter]
      congr 1
      by_cases hdvd : r ∣ q
      · simp only [hdvd, ↓reduceDIte]
        rw [← mul_sum, ← mul_sum]
      · simp only [hdvd, ↓reduceDIte, sum_const_zero]
    rw [heq_disc]
    exact hAP_ne b hb t ht
  let S_ne_sum : ℂ := ∑ b ∈ S_q,
    eChar q ((a : ℤ) * (b : ℤ)) *
      ∑ n ∈ Icc 1 L, (d_ne b n : ℂ) * eChar M (h * (n : ℤ))
  have hnorm_Sne : ‖S_ne_sum‖ ≤ (q.totient : ℝ) * E_ne * W_arch := by
    calc
      ‖S_ne_sum‖ ≤ ∑ b ∈ S_q,
          ‖eChar q ((a : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L, (d_ne b n : ℂ) * eChar M (h * (n : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S_q, E_ne * W_arch := by
        refine sum_le_sum fun b hb => ?_
        rw [norm_mul, norm_eChar, one_mul]
        exact norm_sum_Icc_mul_eChar_le hM (d_ne b) L h hE_ne (hd_ne_sum b hb)
      _ = (q.totient : ℝ) * E_ne * W_arch := by
        rw [sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime q]
        ring
  -- 4. Identify `S_ne_sum` with the coprime `expSum` minus `((c_q(1)/φ(q)) U_cop + exc_cop)` and
  --    bound the exceptional ramification `exc_cop - exc_full` by `R_ram`.
  have hram_sum_b : ∑ b ∈ S_q, eChar q ((a : ℤ) * (b : ℤ)) = (ramanujanSum q 1 : ℂ) := by
    rw [← dirichletGaussSum_one_coprime hcop_a, dirichletGaussSum_eq_sum_coprime]
    refine sum_congr rfl fun b hb => ?_
    have hu : IsUnit (b : ZMod q) :=
      (ZMod.isUnit_iff_coprime b q).mpr (mem_filter.mp hb).2.symm
    rw [MulChar.one_apply hu, one_mul]
  by_cases hdvd : r ∣ q
  · -- Case `r ∣ q`: exceptional wave is active.
    let χ_q : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdvd χ_exc
    have hχq_quad : χ_q ^ 2 = 1 := by
      dsimp [χ_q]; rw [← map_pow, hquad, map_one]
    have hχq_inv : χ_q⁻¹ = χ_q :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hχq_quad)
    have hgauss_b :
        ∑ b ∈ S_q, ((χ_q ((b : ZMod q)⁻¹)).re : ℂ) * eChar q ((a : ℤ) * (b : ℤ)) =
          dirichletGaussSum χ_q (a : ℤ) := by
      rw [dirichletGaussSum_eq_sum_coprime]
      refine sum_congr rfl fun b hb => ?_
      rw [(ofReal_re_apply_of_quadratic hχq_quad ((b : ZMod q)⁻¹)).1]
      have hu_b : IsUnit (b : ZMod q) :=
        (ZMod.isUnit_iff_coprime b q).mpr (mem_filter.mp hb).2.symm
      have hinv_b : χ_q ((b : ZMod q)⁻¹) = χ_q (b : ZMod q) := by
        have h1 : χ_q ((b : ZMod q)⁻¹) * χ_q (b : ZMod q) = 1 := by
          rw [← map_mul, ZMod.inv_mul_of_unit (b : ZMod q) hu_b, map_one]
        have h2 : χ_q (b : ZMod q) * χ_q (b : ZMod q) = 1 := by
          rw [← MulChar.mul_apply, ← sq, hχq_quad, MulChar.one_apply hu_b]
        have hne : χ_q (b : ZMod q) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
        exact mul_right_cancel₀ hne (h1.trans h2.symm)
      rw [hinv_b]
    let U_exc_q : ℂ := ∑ n ∈ Icc 1 L,
      (oddVonMangoldt n : ℂ) * χ_q (n : ZMod q) * eChar M (h * (n : ℤ))
    have hSne_id :
        ∑ b ∈ S_q,
            eChar q ((a : ℤ) * (b : ℤ)) *
              ∑ n ∈ Icc 1 L,
                ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)) =
          S_ne_sum + ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop +
            (1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) * U_exc_q := by
      dsimp only [S_ne_sum, d_ne, U_cop, U_exc_q]
      simp only [hdvd, ↓reduceDIte]
      have hpt_b : ∀ b ∈ S_q,
          eChar q ((a : ℤ) * (b : ℤ)) *
              ∑ n ∈ Icc 1 L,
                (((if n % q = b then oddVonMangoldt n else 0) -
                  (1 / (q.totient : ℝ)) * (if q.Coprime n then oddVonMangoldt n else 0) -
                  (1 / (q.totient : ℝ)) *
                    ((χ_q ((b : ZMod q)⁻¹)).re *
                      (oddVonMangoldt n * (χ_q (n : ZMod q)).re)) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ)) =
            eChar q ((a : ℤ) * (b : ℤ)) *
              (∑ n ∈ Icc 1 L,
                ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ))) -
            (eChar q ((a : ℤ) * (b : ℤ)) * (1 / (q.totient : ℂ))) *
              (∑ n ∈ Icc 1 L,
                ((if q.Coprime n then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ))) -
            (((χ_q ((b : ZMod q)⁻¹)).re : ℂ) * eChar q ((a : ℤ) * (b : ℤ)) *
              (1 / (q.totient : ℂ))) *
              (∑ n ∈ Icc 1 L,
                (oddVonMangoldt n : ℂ) * χ_q (n : ZMod q) * eChar M (h * (n : ℤ))) := by
        intro b _
        have hre_n : ∀ n : ℕ, ((χ_q (n : ZMod q)).re : ℂ) = χ_q (n : ZMod q) :=
          fun n => (ofReal_re_apply_of_quadratic hχq_quad (n : ZMod q)).1
        rw [mul_sum]
        have hsub1 : ∀ (f g k : ℕ → ℂ),
            ∑ n ∈ Icc 1 L, (f n - g n - k n) =
              (∑ n ∈ Icc 1 L, f n) - (∑ n ∈ Icc 1 L, g n) - (∑ n ∈ Icc 1 L, k n) := by
          intro f g k; rw [sum_sub_distrib, sum_sub_distrib]
        have hterm : ∀ n ∈ Icc 1 L,
            eChar q ((a : ℤ) * (b : ℤ)) *
              ((((if n % q = b then oddVonMangoldt n else 0) -
                (1 / (q.totient : ℝ)) * (if q.Coprime n then oddVonMangoldt n else 0) -
                (1 / (q.totient : ℝ)) *
                  ((χ_q ((b : ZMod q)⁻¹)).re *
                    (oddVonMangoldt n * (χ_q (n : ZMod q)).re)) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ))) =
              (eChar q ((a : ℤ) * (b : ℤ)) *
                (((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)))) -
              ((eChar q ((a : ℤ) * (b : ℤ)) * (1 / (q.totient : ℂ))) *
                (((if q.Coprime n then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)))) -
              ((((χ_q ((b : ZMod q)⁻¹)).re : ℂ) * eChar q ((a : ℤ) * (b : ℤ)) *
                (1 / (q.totient : ℂ))) *
                ((oddVonMangoldt n : ℂ) * χ_q (n : ZMod q) * eChar M (h * (n : ℤ)))) := by
          intro n _
          push_cast
          rw [hre_n n]
          ring
        rw [sum_congr rfl hterm, hsub1, ← mul_sum, ← mul_sum, ← mul_sum]
      rw [sum_congr rfl hpt_b, sum_sub_distrib, sum_sub_distrib,
        ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, hram_sum_b, hgauss_b]
      push_cast; ring
    -- Bound the exceptional ramification `‖(1 / φ(q)) τ(χ_q, a) (U_exc_q - twistedExpSum)‖ ≤ R_ram`.
    have hgauss_le_tot : ‖dirichletGaussSum χ_q (a : ℤ)‖ ≤ (q.totient : ℝ) := by
      rw [dirichletGaussSum_eq_sum_coprime]
      calc
        ‖∑ b ∈ S_q, χ_q (b : ZMod q) * eChar q ((a : ℤ) * (b : ℤ))‖
            ≤ ∑ b ∈ S_q, ‖χ_q (b : ZMod q) * eChar q ((a : ℤ) * (b : ℤ))‖ := norm_sum_le _ _
        _ = ∑ _b ∈ S_q, (1 : ℝ) := by
          refine sum_congr rfl fun b hb => ?_
          rw [norm_mul, norm_eChar, mul_one, norm_dirichletCharacter_natCast]
          have hcb : q.Coprime b := (mem_filter.mp hb).2
          simp only [eq_true hcb, ↓reduceIte]
        _ = (q.totient : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, ← Nat.totient_eq_card_coprime q]
    have hexc_ram :
        ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
            (U_exc_q - twistedExpSum M X χ_exc h)‖ ≤ R_ram := by
      have hcoeff_le1 :
          ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ)‖ ≤ 1 := by
        rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ htot_pos, mul_one]
        exact hgauss_le_tot
      have hdiff_eq :
          U_exc_q - twistedExpSum M X χ_exc h =
            -(∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
                (oddVonMangoldt n : ℂ) * χ_exc (n : ZMod r) * eChar M (h * (n : ℤ))) := by
        dsimp only [U_exc_q]
        unfold twistedExpSum
        change _ - ∑ n ∈ Icc 1 L, _ = _
        rw [sum_filter, ← neg_sub, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun n _ => ?_
        by_cases hcn : q.Coprime n
        · simp only [eq_true hcn, not_true_eq_false, ↓reduceIte]
          have hchg : χ_q (n : ZMod q) = χ_exc (n : ZMod r) := by
            dsimp [χ_q]
            simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ_exc hdvd
              hcn.symm.isCoprime
          rw [hchg, sub_self]
        · simp only [eq_false hcn, not_false_eq_true, ↓reduceIte]
          have hnu : ¬ IsUnit (n : ZMod q) :=
            fun hu => hcn ((ZMod.isUnit_iff_coprime n q).mp hu).symm
          rw [MulChar.map_nonunit χ_q hnu, mul_zero, zero_mul, sub_zero]
      have hdiff_norm : ‖U_exc_q - twistedExpSum M X χ_exc h‖ ≤ R_ram := by
        rw [hdiff_eq, norm_neg]
        calc
          ‖∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
              (oddVonMangoldt n : ℂ) * χ_exc (n : ZMod r) * eChar M (h * (n : ℤ))‖
              ≤ ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
                  ‖(oddVonMangoldt n : ℂ) * χ_exc (n : ZMod r) * eChar M (h * (n : ℤ))‖ :=
                norm_sum_le _ _
          _ ≤ ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (hΛ_nn n), norm_dirichletCharacter_natCast]
            split_ifs
            · linarith
            · simp [hΛ_nn n]
          _ ≤ R_ram := hR_ram_ge
      rw [norm_mul]
      calc
        ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ)‖ *
            ‖U_exc_q - twistedExpSum M X χ_exc h‖
            ≤ 1 * R_ram := mul_le_mul hcoeff_le1 hdiff_norm (norm_nonneg _) zero_le_one
        _ = R_ram := one_mul _
    -- Combine all four pieces by the triangle inequality.
    unfold exceptionalMajorArcLocalModel
    simp only [hdvd, ↓reduceDIte]
    rw [hexp_split, hSne_id]
    have halg :
        E_ram₁ + (S_ne_sum + ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop +
            (1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) * U_exc_q) -
          (majorArcLocalModel M X q h +
            (1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) * twistedExpSum M X χ_exc h) =
          (E_ram₁ + S_ne_sum) +
            ((((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
                majorArcLocalModel M X q h) +
              (1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
                (U_exc_q - twistedExpSum M X χ_exc h)) := by
      dsimp [χ_q]; ring
    rw [show DirichletCharacter.changeLevel hdvd χ_exc = χ_q from rfl, halg]
    have htri :
        ‖(E_ram₁ + S_ne_sum) +
            ((((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
                majorArcLocalModel M X q h) +
              (1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
                (U_exc_q - twistedExpSum M X χ_exc h))‖ ≤
          ‖E_ram₁‖ + ‖S_ne_sum‖ +
            ‖((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
                majorArcLocalModel M X q h‖ +
            ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
                (U_exc_q - twistedExpSum M X χ_exc h)‖ := by
      have h1 := norm_add_le (E_ram₁ + S_ne_sum)
        ((((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop - majorArcLocalModel M X q h) +
          (1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
            (U_exc_q - twistedExpSum M X χ_exc h))
      have h2 := norm_add_le E_ram₁ S_ne_sum
      have h3 := norm_add_le
        (((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop - majorArcLocalModel M X q h)
        ((1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
          (U_exc_q - twistedExpSum M X χ_exc h))
      linarith
    have htot :
        ‖E_ram₁‖ + ‖S_ne_sum‖ +
            ‖((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
                majorArcLocalModel M X q h‖ +
            ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) *
                (U_exc_q - twistedExpSum M X χ_exc h)‖ ≤
          3 * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
            ((q.totient : ℝ) * E_ne + E₁ / (q.totient : ℝ)) *
              (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) := by
      dsimp only [R_ram, W_arch, L] at hnorm_ram₁ hnorm_Sne hprinc_diff hexc_ram
      linarith [hnorm_ram₁, hnorm_Sne, hprinc_diff, hexc_ram]
    exact htri.trans htot
  · -- Case `¬ r ∣ q`: exceptional wave is absent.
    have hSne_id :
        ∑ b ∈ S_q,
            eChar q ((a : ℤ) * (b : ℤ)) *
              ∑ n ∈ Icc 1 L,
                ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)) =
          S_ne_sum + ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop := by
      dsimp only [S_ne_sum, d_ne, U_cop]
      simp only [hdvd, ↓reduceDIte, sub_zero]
      have hpt_b : ∀ b ∈ S_q,
          eChar q ((a : ℤ) * (b : ℤ)) *
              ∑ n ∈ Icc 1 L,
                (((if n % q = b then oddVonMangoldt n else 0) -
                  (1 / (q.totient : ℝ)) * (if q.Coprime n then oddVonMangoldt n else 0) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ)) =
            eChar q ((a : ℤ) * (b : ℤ)) *
              (∑ n ∈ Icc 1 L,
                ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ))) -
            (eChar q ((a : ℤ) * (b : ℤ)) * (1 / (q.totient : ℂ))) *
              (∑ n ∈ Icc 1 L,
                ((if q.Coprime n then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ))) := by
        intro b _
        rw [mul_sum]
        have hterm : ∀ n ∈ Icc 1 L,
            eChar q ((a : ℤ) * (b : ℤ)) *
              ((((if n % q = b then oddVonMangoldt n else 0) -
                (1 / (q.totient : ℝ)) * (if q.Coprime n then oddVonMangoldt n else 0) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ))) =
              (eChar q ((a : ℤ) * (b : ℤ)) *
                (((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)))) -
              ((eChar q ((a : ℤ) * (b : ℤ)) * (1 / (q.totient : ℂ))) *
                (((if q.Coprime n then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ)))) := by
          intro n _; push_cast; ring
        rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum]
      rw [sum_congr rfl hpt_b, sum_sub_distrib, ← sum_mul, ← sum_mul, hram_sum_b]
      push_cast; ring
    unfold exceptionalMajorArcLocalModel
    simp only [hdvd, ↓reduceDIte, add_zero]
    rw [hexp_split, hSne_id]
    have halg :
        E_ram₁ + (S_ne_sum + ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop) -
          majorArcLocalModel M X q h =
          (E_ram₁ + S_ne_sum) +
            (((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
              majorArcLocalModel M X q h) := by
      ring
    rw [halg]
    have htri :
        ‖(E_ram₁ + S_ne_sum) +
            (((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
              majorArcLocalModel M X q h)‖ ≤
          ‖E_ram₁‖ + ‖S_ne_sum‖ +
            ‖((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
              majorArcLocalModel M X q h‖ := by
      linarith [norm_add_le (E_ram₁ + S_ne_sum)
        (((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop - majorArcLocalModel M X q h),
        norm_add_le E_ram₁ S_ne_sum]
    have htot :
        ‖E_ram₁‖ + ‖S_ne_sum‖ +
            ‖((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * U_cop -
              majorArcLocalModel M X q h‖ ≤
          3 * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
            ((q.totient : ℝ) * E_ne + E₁ / (q.totient : ℝ)) *
              (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) := by
      dsimp only [R_ram, W_arch, L] at hnorm_ram₁ hnorm_Sne hprinc_diff hR_ram_nn
      linarith [hnorm_ram₁, hnorm_Sne, hprinc_diff, hR_ram_nn]
    exact htri.trans htot

end TruthMines.GoldbachConjecture

end
