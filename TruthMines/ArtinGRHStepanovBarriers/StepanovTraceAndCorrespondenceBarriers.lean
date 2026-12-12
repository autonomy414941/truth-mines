import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Stepanov Baseline-Shift Pole Leakage and Entrywise Galois Correspondence Matrix Thresholds

This module formalizes quantitative thresholds and regime-specific obstructions for adapting
Stepanov's polynomial-determinant point-counting upper bound to non-abelian Artin `L`-functions on
the critical line (cf. Rubinstein et al., *Forty-one statements and a missing definition*, §12,
pages 15–16):

1. **Universal Non-Trivial Character Negativity and Baseline-Shift Pole Leakage**
   (`nontrivial_character_min_re_le_neg_deg_div`,
    `shifted_stepanov_weight_permits_critical_line_pole`):
   - In Alpöge's 20 November 2026 Riemann-hypothesis mechanism, local prime weights enter as
     non-negative `p`-adic valuations (`1 + χ_d(p) ∈ {0, 1, 2}`), and for permutation modules
     `Ind_H^G 1` the Frobenius trace counts degree-one prime factors (`∈ ℕ`).
   - By contrast, for **every** finite group `G` (`|G| ≥ 2`) and **every** class function
     `χ : G → ℂ` orthogonal to `1_G` (`∑_g χ(g) = 0`) with `Re χ(1) = d > 0`, pigeonhole averaging
     on `G \ {1}` forces `∃ g ≠ 1, Re χ(g) ≤ -d / (|G| - 1) < 0`.
   - Whenever a pointwise non-negative local weight `W(g) = c + Re χ(g) ≥ 0` is formed by adding
     `c · 1_G`, any negative value `Re χ(g₀) ≤ -m` (`m ≥ 1`) forces `c ≥ m`, and at every zero of
     `ζ_K(s₀)` on `Re(s₀) = 1 / 2` of multiplicity `n₀ ≥ 1`, a one-sided Stepanov
     logarithmic-derivative bound `-(c · n₀ + n_χ) ≤ 0` alone permits critical-line poles of order
     up to `m · n₀` (`n_χ = -m · n₀ ≤ -1`, attained sharply on `A₅` at `χ₄` with `m = c = 1`,
     `n₀ = 1`).

2. **Fourier–Schur Projection and Sharp `L^∞` Threshold on Weil's Correspondence Matrix**
   (`group_convolution_quadratic_form_eq_isotypic`,
    `entrywise_stepanov_correspondence_pos_below_threshold`,
    `entrywise_stepanov_correspondence_sign_flip`,
    `a5_correspondence_quartic_pos_below_one_eleventh`,
    `a5_correspondence_all_subgroups_pos_yet_quartic_neg`):
   - Examines the §12 function-field proposal in which Weil's Hermitian correspondence matrix on
     the graphs `Γ_{σ ∘ Frob^r}` (`σ ∈ G`) is controlled via uniform `L^∞` off-identity bounds
     `|f(u)| ≤ ε` (`u ≠ 1`, `f(1) = M₀ > 0`).
   - Proves the `|G| × |G|` group-convolution quadratic-form identity
     `∑_{g, h ∈ G} χ(g) f(g⁻¹ h) χ(h) = (|G| / d) ∑_{u ∈ G} f(u) χ(u)` for any Schur character `χ`,
     together with the sharp two-sided `L^∞` threshold `ε_crit = d · M₀ / ∑_{u ≠ 1} |χ(u)|`:
     below `ε_crit`, **every** perturbation with `|f(u)| ≤ ε` keeps the `χ`-isotypic form strictly
     positive (`≥ (|G| / d)(d M₀ - ε ∑_{u ≠ 1} |χ(u)|) > 0`), whereas above `ε_crit` there exists an
     `L^∞`-admissible perturbation flipping the `χ`-isotypic form strictly negative.
   - On `A₅` (`|G| = 60`, class sizes `(1, 15, 20, 12, 12)`, `χ₄ = ![4, 0, 1, -1, -1]`), **every**
     class perturbation with `f(0) = M₀` and `|f(c)| ≤ ε` (`c ≠ 0`) has quartic sum at least
     `4 M₀ - (20 + 12 + 12) ε = 4 M₀ - 44 ε`, hence **strictly positive for all `ε < M₀ / 11`**.
     In the coarser error window `M₀ / 11 < ε < M₀ / 5`, the explicit perturbation
     `f = ![M₀, ε, -ε, ε, ε]` keeps all 9 subgroup-sum / subfield Weil traces strictly positive
     (`∑_{h ∈ H} f(h) > 0` for every `H ≤ A₅`) while making the `χ₄`-isotypic sum `4 M₀ - 44 ε < 0`.
     When uniform entrywise estimates do not reach `< M₀ / 11`, preserving block-diagonal Schur
     coupling in `ℂ[G]` is a possible alternative approach.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinGRHStepanovBarriers

open scoped BigOperators

section BaselineShiftBarrier

/-- **Universal Non-Trivial Character Negativity**:
for every finite group `G` with `2 ≤ Fintype.card G` and every `χ : G → ℂ` satisfying orthogonality
`∑ g : G, χ g = 0` against the trivial character and `(χ 1).re = d > 0`, there exists `g ∈ G` with
`g ≠ 1` and `(χ g).re ≤ -d / (Fintype.card G - 1) < 0`. -/
theorem nontrivial_character_min_re_le_neg_deg_div {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hcard : 2 ≤ Fintype.card G) (χ : G → ℂ) {d : ℝ}
    (hd : 0 < d) (h1 : (χ 1).re = d) (hortho : ∑ g : G, χ g = 0) :
    ∃ g : G, g ≠ 1 ∧ (χ g).re ≤ -d / ((Fintype.card G : ℝ) - 1) ∧
      -d / ((Fintype.card G : ℝ) - 1) < 0 := by
  let S : Finset G := Finset.univ.erase 1
  have hS_card_nat : S.card = Fintype.card G - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ]
  have hden_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hcard
    linarith
  have hS_card_real : (S.card : ℝ) = (Fintype.card G : ℝ) - 1 := by
    rw [hS_card_nat, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_re : ∑ g : G, (χ g).re = 0 := by
    have h := congrArg Complex.re hortho
    simpa [Complex.zero_re] using h
  have hsum_S : ∑ g ∈ S, (χ g).re = -d := by
    have hsplit : (χ 1).re + ∑ g ∈ S, (χ g).re = ∑ g : G, (χ g).re :=
      Finset.add_sum_erase Finset.univ (fun g => (χ g).re) (Finset.mem_univ (1 : G))
    linarith [hsplit, h1, hsum_re]
  have hneg_bound : -d / ((Fintype.card G : ℝ) - 1) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hden_pos
  by_contra hall
  have hgt : ∀ g ∈ S, -d / ((Fintype.card G : ℝ) - 1) < (χ g).re := by
    intro g hg
    have hne : g ≠ 1 := (Finset.mem_erase.mp hg).1
    by_contra hle
    have hle' : (χ g).re ≤ -d / ((Fintype.card G : ℝ) - 1) := le_of_not_gt hle
    exact hall ⟨g, hne, hle', hneg_bound⟩
  have hS_nonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc0 : S.card = 0 := by rw [hemp, Finset.card_empty]
    omega
  have hsum_gt :
      ∑ _g ∈ S, (-d / ((Fintype.card G : ℝ) - 1)) < ∑ g ∈ S, (χ g).re :=
    Finset.sum_lt_sum_of_nonempty hS_nonempty hgt
  rw [Finset.sum_const, nsmul_eq_mul, hS_card_real,
    mul_div_cancel₀ (-d) (ne_of_gt hden_pos), hsum_S] at hsum_gt
  exact lt_irrefl (-d) hsum_gt

/-- **Baseline-Shift Pole Leakage Theorem**:
if a shifted Frobenius weight `W(g) = c + Re χ(g)` is pointwise non-negative on `G` and
`Re χ(g₀) ≤ -(m : ℝ)` at some `g₀ ∈ G` (`m ≥ 1`), then `m ≤ c`; consequently, at any base-field
zero of multiplicity `n₀ ≥ 1`, the order pair `(n₀, n_χ) = (n₀, -(m * n₀))` satisfies the one-sided
Stepanov upper-bound condition `-(c * n₀ + n_χ) ≤ 0` while carrying a genuine pole `n_χ ≤ -1 < 0`. -/
theorem shifted_stepanov_weight_permits_critical_line_pole {G : Type*}
    (χ : G → ℂ) (g₀ : G) {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hW_nonneg : ∀ g : G, 0 ≤ c + (χ g).re)
    (hmin : (χ g₀).re ≤ -(m : ℝ))
    {n₀ : ℤ} (hn₀ : 1 ≤ n₀) :
    (m : ℝ) ≤ c ∧
    ∃ n_χ : ℤ,
      n_χ = -(m : ℤ) * n₀ ∧
      n_χ ≤ -1 ∧
      -(c * (n₀ : ℝ) + (n_χ : ℝ)) ≤ 0 := by
  have hc_ge : (m : ℝ) ≤ c := by
    have h0 := hW_nonneg g₀
    linarith
  refine ⟨hc_ge, -(m : ℤ) * n₀, rfl, ?_, ?_⟩
  · have hm_z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  · have hn0_real : (0 : ℝ) ≤ (n₀ : ℝ) := by
      have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
      linarith
    push_cast
    nlinarith

end BaselineShiftBarrier

section CorrespondenceMatrixBarrier

/-- **Fourier–Schur Group-Convolution Quadratic-Form Identity**:
for any finite group `G`, real weight `f : G → ℝ`, non-zero degree `d : ℝ`, and real character
`χ : G → ℝ` satisfying the Schur convolution identity
`∀ u : G, ∑ g : G, χ g * χ (g * u) = (|G| / d) * χ u`, the `|G| × |G|` Galois correspondence
quadratic form equals `(|G| / d) * ∑ u : G, f u * χ u`. -/
theorem group_convolution_quadratic_form_eq_isotypic {G : Type*} [Group G] [Fintype G]
    (f : G → ℝ) (χ : G → ℝ) {d : ℝ}
    (hschur : ∀ u : G, ∑ g : G, χ g * χ (g * u) = ((Fintype.card G : ℝ) / d) * χ u) :
    (∑ g : G, ∑ h : G, χ g * f (g⁻¹ * h) * χ h) =
      ((Fintype.card G : ℝ) / d) * ∑ u : G, f u * χ u := by
  have hinner : ∀ g : G,
      (∑ h : G, χ g * f (g⁻¹ * h) * χ h) =
        ∑ u : G, f u * (χ g * χ (g * u)) := by
    intro g
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
    change f u * (χ g * χ (g * u)) = χ g * f (g⁻¹ * (g * u)) * χ (g * u)
    rw [inv_mul_cancel_left]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hpull : ∀ u : G,
      (∑ g : G, f u * (χ g * χ (g * u))) =
        ((Fintype.card G : ℝ) / d) * (f u * χ u) := by
    intro u
    rw [← Finset.mul_sum, hschur u]
    ring
  simp_rw [hpull, ← Finset.mul_sum]

/-- Real sign function `realSign x ∈ {-1, 0, 1}` satisfying `|realSign x| ≤ 1` and
`realSign x * x = |x|`. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  unfold realSign
  split_ifs <;> norm_num

lemma realSign_mul_self (x : ℝ) : realSign x * x = |x| := by
  unfold realSign
  split_ifs with hpos hneg
  · rw [one_mul, abs_of_pos hpos]
  · rw [neg_one_mul, abs_of_neg hneg]
  · have hx0 : x = 0 := by linarith
    simp [hx0]

/-- **General Entrywise Stepanov Correspondence Positivity Below Threshold**:
for any finite group `G`, real Schur character `χ : G → ℝ` (`χ 1 = d > 0`), main term `M₀`, and
off-identity uniform bound `ε`, **every** `f : G → ℝ` with `f 1 = M₀` and `∀ u ≠ 1, |f u| ≤ ε`
satisfies `d * M₀ - ε * ∑_{u ≠ 1} |χ u| ≤ ∑ u : G, f u * χ u`; hence whenever
`ε * ∑_{u ≠ 1} |χ u| < d * M₀`, the `|G| × |G|` correspondence quadratic form
`∑_{g, h} χ g * f (g⁻¹ * h) * χ h` is strictly positive for all such perturbations. -/
theorem entrywise_stepanov_correspondence_pos_below_threshold {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (χ : G → ℝ) {d M₀ ε : ℝ}
    (hd : 0 < d) (hχ1 : χ 1 = d)
    (hschur : ∀ u : G, ∑ g : G, χ g * χ (g * u) = ((Fintype.card G : ℝ) / d) * χ u)
    (f : G → ℝ) (hf1 : f 1 = M₀) (hf_off : ∀ u : G, u ≠ 1 → |f u| ≤ ε) :
    d * M₀ - ε * (∑ u ∈ Finset.univ.erase (1 : G), |χ u|) ≤ ∑ u : G, f u * χ u ∧
    (ε * (∑ u ∈ Finset.univ.erase (1 : G), |χ u|) < d * M₀ →
      0 < ∑ g : G, ∑ h : G, χ g * f (g⁻¹ * h) * χ h) := by
  have hsplit :
      f 1 * χ 1 + ∑ u ∈ Finset.univ.erase (1 : G), f u * χ u =
        ∑ u : G, f u * χ u :=
    Finset.add_sum_erase Finset.univ (fun u => f u * χ u) (Finset.mem_univ (1 : G))
  have hoff_ge :
      -(ε * ∑ u ∈ Finset.univ.erase (1 : G), |χ u|) ≤
        ∑ u ∈ Finset.univ.erase (1 : G), f u * χ u := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hne : u ≠ 1 := (Finset.mem_erase.mp hu).1
    have habs : |f u * χ u| ≤ ε * |χ u| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_off u hne) (abs_nonneg (χ u))
    exact (abs_le.mp habs).1
  have hlow :
      d * M₀ - ε * (∑ u ∈ Finset.univ.erase (1 : G), |χ u|) ≤ ∑ u : G, f u * χ u := by
    rw [hf1, hχ1, mul_comm M₀ d] at hsplit
    linarith [hsplit, hoff_ge]
  refine ⟨hlow, fun hlt => ?_⟩
  rw [group_convolution_quadratic_form_eq_isotypic f χ hschur]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) / d :=
    div_pos (Nat.cast_pos.mpr Fintype.card_pos) hd
  exact mul_pos hG_pos (by linarith)

/-- **General Entrywise Stepanov Correspondence Sign-Flip Above Threshold**:
for any finite group `G`, real Schur character `χ : G → ℝ` (`χ 1 = d > 0`), main term `M₀ > 0`,
and off-identity entrywise bound `ε > 0`, whenever `d * M₀ < ε * ∑_{u ≠ 1} |χ u|`, there exists
`f : G → ℝ` satisfying `f 1 = M₀` and `∀ u ≠ 1, |f u| ≤ ε` whose `|G| × |G|` correspondence
quadratic form `∑_{g, h} χ g * f (g⁻¹ * h) * χ h` is strictly negative. -/
theorem entrywise_stepanov_correspondence_sign_flip {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (χ : G → ℝ) {d M₀ ε : ℝ}
    (hd : 0 < d) (hχ1 : χ 1 = d) (_hM : 0 < M₀) (hε : 0 < ε)
    (hschur : ∀ u : G, ∑ g : G, χ g * χ (g * u) = ((Fintype.card G : ℝ) / d) * χ u)
    (hthresh : d * M₀ < ε * ∑ u ∈ Finset.univ.erase (1 : G), |χ u|) :
    ∃ f : G → ℝ,
      f 1 = M₀ ∧
      (∀ u : G, u ≠ 1 → |f u| ≤ ε) ∧
      (∑ g : G, ∑ h : G, χ g * f (g⁻¹ * h) * χ h) < 0 := by
  let f : G → ℝ := fun u => if u = 1 then M₀ else -ε * realSign (χ u)
  refine ⟨f, by simp [f], ?_, ?_⟩
  · intro u hu
    simp only [f, hu, ↓reduceIte, abs_mul, abs_neg, abs_of_pos hε]
    nlinarith [abs_realSign_le_one (χ u)]
  · rw [group_convolution_quadratic_form_eq_isotypic f χ hschur]
    have hsplit :
        f 1 * χ 1 + ∑ u ∈ Finset.univ.erase (1 : G), f u * χ u =
          ∑ u : G, f u * χ u :=
      Finset.add_sum_erase Finset.univ (fun u => f u * χ u) (Finset.mem_univ (1 : G))
    have hoff :
        (∑ u ∈ Finset.univ.erase (1 : G), f u * χ u) =
          -ε * ∑ u ∈ Finset.univ.erase (1 : G), |χ u| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u ≠ 1 := (Finset.mem_erase.mp hu).1
      simp only [f, hne, ↓reduceIte]
      calc (-ε * realSign (χ u)) * χ u
          = -ε * (realSign (χ u) * χ u) := by ring
        _ = -ε * |χ u| := by rw [realSign_mul_self]
    have hsum_val :
        (∑ u : G, f u * χ u) = d * M₀ - ε * ∑ u ∈ Finset.univ.erase (1 : G), |χ u| := by
      rw [← hsplit, hoff, hχ1]
      simp [f]
      ring
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) / d :=
      div_pos (Nat.cast_pos.mpr Fintype.card_pos) hd
    rw [hsum_val]
    exact mul_neg_of_pos_of_neg hG_pos (by linarith)

/-- Conjugacy-class cardinalities `(1, 15, 20, 12, 12)` of `A₅` on `(1, 2A, 3A, 5A, 5B)`. -/
def a5ConjClassCard : Fin 5 → ℤ := ![1, 15, 20, 12, 12]

/-- Rational `4`-dimensional irreducible character `χ₄ = ![4, 0, 1, -1, -1]` of `A₅`. -/
def a5QuarticCharVal : Fin 5 → ℤ := ![4, 0, 1, -1, -1]

/-- Exact conjugacy-class intersection counts `|H ∩ C_c|` across all 9 conjugacy classes of
subgroups `H ≤ A₅` (`C₁, C₂, C₃, V₄, C₅, S₃, D₁₀, A₄, A₅`). -/
def a5SubgroupClassInter : Fin 9 → Fin 5 → ℤ
  | ⟨0, _⟩ => ![1, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![1, 1, 0, 0, 0]
  | ⟨2, _⟩ => ![1, 0, 2, 0, 0]
  | ⟨3, _⟩ => ![1, 3, 0, 0, 0]
  | ⟨4, _⟩ => ![1, 0, 0, 2, 2]
  | ⟨5, _⟩ => ![1, 3, 2, 0, 0]
  | ⟨6, _⟩ => ![1, 5, 0, 2, 2]
  | ⟨7, _⟩ => ![1, 3, 8, 0, 0]
  | ⟨8, _⟩ => ![1, 15, 20, 12, 12]

/-- **Icosahedral Quartic Positivity Below `M₀ / 11`**:
using the `A₅` class sizes `(1, 15, 20, 12, 12)` and rational quartic character
`χ₄ = ![4, 0, 1, -1, -1]`, **every** class function `f : Fin 5 → ℝ` with `f 0 = M₀` and off-identity
entries bounded by `|f c| ≤ ε` (`c ≠ 0`) satisfies
`4 * M₀ - (20 + 12 + 12) * ε ≤ ∑ c : Fin 5, |C_c| * f c * χ₄(c)`, and therefore has **strictly
positive** `χ₄`-isotypic sum whenever `ε < (1 / 11) * M₀`. -/
theorem a5_correspondence_quartic_pos_below_one_eleventh {M₀ ε : ℝ}
    (f : Fin 5 → ℝ) (hf0 : f 0 = M₀) (hf_off : ∀ c : Fin 5, c ≠ 0 → |f c| ≤ ε) :
    4 * M₀ - (20 + 12 + 12) * ε ≤
      (∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ)) ∧
    (ε < (1 / 11 : ℝ) * M₀ →
      0 < ∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ)) := by
  have h2 := abs_le.mp (hf_off 2 (by decide))
  have h3 := abs_le.mp (hf_off 3 (by decide))
  have h4 := abs_le.mp (hf_off 4 (by decide))
  have hlow :
      4 * M₀ - (20 + 12 + 12) * ε ≤
        ∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ) := by
    simp [Fin.sum_univ_five, a5ConjClassCard, a5QuarticCharVal, hf0]
    linarith
  exact ⟨hlow, fun hlt => by linarith⟩

/-- **Icosahedral Subfield-Positivity vs. Quartic-Indefiniteness in the Window `M₀ / 11 < ε < M₀ / 5`**:
for any main term `M₀ > 0` and any uniform off-identity error budget `ε` in the tested range
`(1 / 11) * M₀ < ε < (1 / 5) * M₀`, the explicit `A₅` class perturbation `f = ![M₀, ε, -ε, ε, ε]`
satisfies `|f c| ≤ ε` for all `c ≠ 0` and keeps **every** subgroup / subfield Weil sum strictly
positive (`∀ t : Fin 9, 0 < ∑ c, |H_t ∩ C_c| * f c`), while making the `χ₄`-isotypic correspondence
sum `∑ c, |C_c| * f c * χ₄(c) = 4 * M₀ - 44 * ε` **strictly negative** (complementing
`a5_correspondence_quartic_pos_below_one_eleventh`, which ensures strict positivity for all
`|f c| ≤ ε < M₀ / 11`). -/
theorem a5_correspondence_all_subgroups_pos_yet_quartic_neg {M₀ ε : ℝ}
    (_hM : 0 < M₀) (hlo : (1 / 11 : ℝ) * M₀ < ε) (hhi : ε < (1 / 5 : ℝ) * M₀) :
    let f : Fin 5 → ℝ := ![M₀, ε, -ε, ε, ε]
    f 0 = M₀ ∧
    (∀ c : Fin 5, c ≠ 0 → |f c| ≤ ε) ∧
    (∀ t : Fin 9, 0 < ∑ c : Fin 5, (a5SubgroupClassInter t c : ℝ) * f c) ∧
    (∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ)) < 0 := by
  have hε_pos : 0 < ε := by linarith
  intro f
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro c hc
    fin_cases c
    · exact absurd rfl hc
    all_goals
      simp [f, abs_of_pos hε_pos]
  · intro t
    fin_cases t <;>
    · simp [f, a5SubgroupClassInter, Fin.sum_univ_five]
      linarith
  · simp [f, a5ConjClassCard, a5QuarticCharVal, Fin.sum_univ_five]
    linarith

end CorrespondenceMatrixBarrier

end TruthMines.ArtinGRHStepanovBarriers
