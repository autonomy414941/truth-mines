import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Defs
import TruthMines.LonelyRunnerOpenRegime.Defs

set_option autoImplicit false

/-!
# Structural Reductions and Coprime-Modulus Extension for Lonely Runner

This module establishes the classical invariance and reduction theorems for the Lonely
Runner Conjecture, together with the coprime-modulus extension lemma central to
minimal-counterexample analyses in the `n ≥ 8` open regime:

* `hasLonelyGap_neg_iff`, `hasLonelyGap_abs_iff`, `hasLonelyGap_scale_iff`,
  `hasLonelyGap_comp_equiv`: sign, absolute-value, dilation, and permutation invariances.
* `rational_to_positive_integer_reduction`: Wills' reduction from nonzero rational speeds
  to positive integer speeds.
* `primitive_gcd_reduction`: reduction of positive integer speeds to primitive speeds with
  `gcd = 1`.
* `gcd_extension_lonely`: if `d ≥ 2` divides all speeds except `w i₀` and
  `Nat.Coprime (w i₀) d`, then any lonely time for the remaining `k` runners at gap
  `δ ≤ (d - 1) / (2 * d)` extends to all `k + 1` runners at gap `δ`.
-/

namespace TruthMines.LonelyRunnerOpenRegime

lemma isLonelyAt_neg_iff {k : ℕ} (v : Fin k → ℝ) (δ t : ℝ) :
    IsLonelyAt (fun i => -v i) δ t ↔ IsLonelyAt v δ t := by
  simp only [IsLonelyAt, neg_mul, fracDist_neg]

theorem hasLonelyGap_neg_iff {k : ℕ} (v : Fin k → ℝ) (δ : ℝ) :
    HasLonelyGap (fun i => -v i) δ ↔ HasLonelyGap v δ := by
  simp only [HasLonelyGap, isLonelyAt_neg_iff]

theorem hasLonelyGap_abs_iff {k : ℕ} (v : Fin k → ℝ) (δ : ℝ) :
    HasLonelyGap (fun i => |v i|) δ ↔ HasLonelyGap v δ := by
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, fun i => ?_⟩
  · have hi := ht i
    dsimp only at hi
    rcases le_or_gt 0 (v i) with h | h
    · rwa [abs_of_nonneg h] at hi
    · rwa [abs_of_neg h, neg_mul, fracDist_neg] at hi
  · dsimp only
    rcases le_or_gt 0 (v i) with h | h
    · rw [abs_of_nonneg h]; exact ht i
    · rw [abs_of_neg h, neg_mul, fracDist_neg]; exact ht i

theorem hasLonelyGap_scale_iff {k : ℕ} (v : Fin k → ℝ) {c : ℝ} (hc : c ≠ 0) (δ : ℝ) :
    HasLonelyGap (fun i => c * v i) δ ↔ HasLonelyGap v δ := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨c * t, fun i => ?_⟩
    simpa [mul_assoc, mul_left_comm] using ht i
  · rintro ⟨t, ht⟩
    refine ⟨t / c, fun i => ?_⟩
    have hmul : c * v i * (t / c) = v i * t := by field_simp [hc]
    rw [hmul]
    exact ht i

theorem hasLonelyGap_comp_equiv {k : ℕ} (v : Fin k → ℝ) (e : Fin k ≃ Fin k) (δ : ℝ) :
    HasLonelyGap (v ∘ e) δ ↔ HasLonelyGap v δ := by
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, fun i => ?_⟩
  · simpa using ht (e.symm i)
  · exact ht (e i)

/-- **Wills' Rational-to-Positive-Integer Reduction**: any nonzero rational speed vector `v`
is equivalent (for `HasLonelyGap` at every `δ`) to a positive integer speed vector `w`
obtained by taking absolute values and clearing the product of denominators. -/
theorem rational_to_positive_integer_reduction {k : ℕ} (v : Fin k → ℚ) (hv : ∀ i, v i ≠ 0) :
    ∃ (w : Fin k → ℕ) (D : ℕ), 0 < D ∧ (∀ i, 0 < w i) ∧
      (∀ i, |v i| = (w i : ℚ) / (D : ℚ)) ∧
      (∀ δ : ℝ, HasLonelyGap (fun i => (v i : ℝ)) δ ↔
        HasLonelyGap (fun i => (w i : ℝ)) δ) := by
  let D : ℕ := ∏ i : Fin k, (v i).den
  have hD_pos : 0 < D :=
    Finset.prod_induction (fun j => (v j).den) (fun x => 0 < x)
      (fun _ _ ha hb => Nat.mul_pos ha hb) Nat.one_pos (fun i _ => (v i).pos)
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let w : Fin k → ℕ := fun i => (v i).num.natAbs * (D / (v i).den)
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    have hnum : (v i).num ≠ 0 := Rat.num_ne_zero.mpr (hv i)
    have h1 : 0 < (v i).num.natAbs := Int.natAbs_pos.mpr hnum
    have hdvd : (v i).den ∣ D :=
      ⟨∏ j ∈ Finset.univ.erase i, (v j).den,
        (Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)).symm⟩
    have h2 : 0 < D / (v i).den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (v i).pos
    exact Nat.mul_pos h1 h2
  have h_eq : ∀ i, |v i| = (w i : ℚ) / (D : ℚ) := by
    intro i
    have hdvd : (v i).den ∣ D :=
      ⟨∏ j ∈ Finset.univ.erase i, (v j).den,
        (Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)).symm⟩
    have hden_pos : (0 : ℚ) < ((v i).den : ℚ) := Nat.cast_pos.mpr (v i).pos
    have hden_ne : ((v i).den : ℚ) ≠ 0 := hden_pos.ne'
    have hq_pos : 0 < D / (v i).den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (v i).pos
    have hq_ne : ((D / (v i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have h_abs : |v i| = ((v i).num.natAbs : ℚ) / ((v i).den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (v i)]
      rw [abs_div, abs_of_pos hden_pos, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [h_abs]
    dsimp [w]
    have hmul : ((v i).den * (D / (v i).den) : ℕ) = D := Nat.mul_div_cancel' hdvd
    have hmul_q : ((v i).den : ℚ) * ((D / (v i).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    push_cast
    rw [← hmul_q]
    field_simp [hden_ne, hq_ne]
  refine ⟨w, D, hD_pos, hw_pos, h_eq, fun δ => ?_⟩
  rw [← hasLonelyGap_abs_iff (fun i => (v i : ℝ)) δ]
  have h_real : (fun i => |(v i : ℝ)|) = (fun i => (D : ℝ)⁻¹ * (w i : ℝ)) := by
    ext i
    have hi := congrArg (fun q : ℚ => (q : ℝ)) (h_eq i)
    simp only [Rat.cast_abs, Rat.cast_div, Rat.cast_natCast] at hi
    rw [hi, div_eq_inv_mul]
  rw [h_real]
  exact hasLonelyGap_scale_iff (fun i => (w i : ℝ)) (inv_ne_zero hD_ne) δ

/-- **Primitive GCD=1 Reduction**: dividing a nonempty positive integer speed vector by its
overall `gcd` preserves `HasLonelyGap` and yields a primitive speed vector with `gcd = 1`. -/
theorem primitive_gcd_reduction {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ (w' : Fin k → ℕ) (g : ℕ), 0 < g ∧ (∀ i, 0 < w' i) ∧
      (∀ i, w i = g * w' i) ∧ Finset.univ.gcd w' = 1 ∧
      (∀ δ : ℝ, HasLonelyGap (fun i => (w i : ℝ)) δ ↔
        HasLonelyGap (fun i => (w' i : ℝ)) δ) := by
  let g : ℕ := Finset.univ.gcd w
  have i0 : Fin k := ⟨0, hk⟩
  have hg_dvd : ∀ i, g ∣ w i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (hg_dvd i0) (hw i0)
  let w' : Fin k → ℕ := fun i => w i / g
  have hw'_pos : ∀ i, 0 < w' i := fun i =>
    Nat.div_pos (Nat.le_of_dvd (hw i) (hg_dvd i)) hg_pos
  have h_mul : ∀ i, w i = g * w' i := fun i => (Nat.mul_div_cancel' (hg_dvd i)).symm
  have hg_one : Finset.univ.gcd w' = 1 := by
    let g' := Finset.univ.gcd w'
    have hg'_dvd : ∀ i, g' ∣ w' i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have hgg' : g * g' ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      rw [h_mul i]
      exact mul_dvd_mul_left g (hg'_dvd i)
    have hle : g * g' ≤ g := Nat.le_of_dvd hg_pos hgg'
    have hg'_pos : 0 < g' := Nat.pos_of_dvd_of_pos (hg'_dvd i0) (hw'_pos i0)
    nlinarith
  refine ⟨w', g, hg_pos, hw'_pos, h_mul, hg_one, fun δ => ?_⟩
  have h_real : (fun i => (w i : ℝ)) = (fun i => (g : ℝ) * (w' i : ℝ)) := by
    ext i
    exact_mod_cast h_mul i
  rw [h_real]
  exact hasLonelyGap_scale_iff (fun i => (w' i : ℝ)) (Nat.cast_ne_zero.mpr hg_pos.ne') δ

/-- **Modular Circle Spacing Lemma**: for any `x : ℝ`, `d ≥ 2`, and `a : ℕ` coprime to `d`,
there exists `m < d` such that `fracDist (x + m * a / d) ≥ (d - 1) / (2 * d)`. -/
theorem exists_nat_lt_fracDist_add_mul_div_ge (x : ℝ) {d a : ℕ} (hd : 2 ≤ d)
    (hcop : Nat.Coprime a d) :
    ∃ m : ℕ, m < d ∧ ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ fracDist (x + (m : ℝ) * (a : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let r : ℤ := ⌊(d : ℝ) / 2 - (d : ℝ) * x + 1 / 2⌋
  have hr_lo : (d : ℝ) / 2 - (d : ℝ) * x - 1 / 2 < (r : ℝ) := by
    linarith [Int.lt_floor_add_one ((d : ℝ) / 2 - (d : ℝ) * x + 1 / 2)]
  have hr_hi : (r : ℝ) ≤ (d : ℝ) / 2 - (d : ℝ) * x + 1 / 2 := Int.floor_le _
  let z : ℝ := x + (r : ℝ) / (d : ℝ)
  have hz_lo : 1 / 2 - 1 / (2 * (d : ℝ)) ≤ z := by
    have : ((d : ℝ) - 1) / 2 ≤ (d : ℝ) * x + (r : ℝ) := by linarith
    have : (((d : ℝ) - 1) / 2) / (d : ℝ) ≤ ((d : ℝ) * x + (r : ℝ)) / (d : ℝ) :=
      div_le_div_of_nonneg_right this hd_pos.le
    have h1 : (((d : ℝ) - 1) / 2) / (d : ℝ) = 1 / 2 - 1 / (2 * (d : ℝ)) := by
      field_simp [hd_ne]
    have h2 : ((d : ℝ) * x + (r : ℝ)) / (d : ℝ) = z := by
      dsimp [z]; field_simp [hd_ne]
    linarith
  have hz_hi : z ≤ 1 / 2 + 1 / (2 * (d : ℝ)) := by
    have : (d : ℝ) * x + (r : ℝ) ≤ ((d : ℝ) + 1) / 2 := by linarith
    have : ((d : ℝ) * x + (r : ℝ)) / (d : ℝ) ≤ (((d : ℝ) + 1) / 2) / (d : ℝ) :=
      div_le_div_of_nonneg_right this hd_pos.le
    have h1 : (((d : ℝ) + 1) / 2) / (d : ℝ) = 1 / 2 + 1 / (2 * (d : ℝ)) := by
      field_simp [hd_ne]
    have h2 : ((d : ℝ) * x + (r : ℝ)) / (d : ℝ) = z := by
      dsimp [z]; field_simp [hd_ne]
    linarith
  have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hz_nonneg : 0 ≤ z := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hz_lt_one : z < 1 := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hz_fract : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz_nonneg, hz_lt_one⟩
  have hfrac_z : ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ fracDist z := by
    have hbound : ((d : ℝ) - 1) / (2 * (d : ℝ)) = 1 / 2 - 1 / (2 * (d : ℝ)) := by
      field_simp [hd_ne]
    rw [hbound]
    unfold fracDist
    rw [hz_fract]
    exact le_min hz_lo (by linarith)
  have hbez : (Nat.gcd a d : ℤ) = (a : ℤ) * Nat.gcdA a d + (d : ℤ) * Nat.gcdB a d :=
    Nat.gcd_eq_gcd_ab a d
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let m_int : ℤ := (Nat.gcdA a d * r) % (d : ℤ)
  have hm_nonneg : 0 ≤ m_int := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
  have hm_lt : m_int < (d : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < d))
  let m : ℕ := m_int.toNat
  have hm_cast : (m : ℤ) = m_int := Int.toNat_of_nonneg hm_nonneg
  have hm_lt_nat : m < d := by omega
  let q : ℤ := (Nat.gcdA a d * r) / (d : ℤ)
  have h_mod_eq : m_int = Nat.gcdA a d * r - (d : ℤ) * q := by
    have := Int.mul_ediv_add_emod (Nat.gcdA a d * r) (d : ℤ)
    dsimp [m_int, q]
    linarith
  let K : ℤ := -r * Nat.gcdB a d - (a : ℤ) * q
  have h_int_comb : (m : ℤ) * (a : ℤ) = r + (d : ℤ) * K := by
    rw [hm_cast, h_mod_eq]
    have h1 : (Nat.gcdA a d * r - (d : ℤ) * q) * (a : ℤ) =
        r * ((a : ℤ) * Nat.gcdA a d) - (d : ℤ) * ((a : ℤ) * q) := by ring
    have h2 : (a : ℤ) * Nat.gcdA a d = 1 - (d : ℤ) * Nat.gcdB a d := by linarith [hbez]
    rw [h1, h2]
    dsimp [K]
    ring
  have h_real_eq : x + (m : ℝ) * (a : ℝ) / (d : ℝ) = z + (K : ℝ) := by
    have h_int_r : (m : ℝ) * (a : ℝ) = (r : ℝ) + (d : ℝ) * (K : ℝ) := by
      exact_mod_cast h_int_comb
    dsimp [z]
    field_simp [hd_ne]
    linarith
  refine ⟨m, hm_lt_nat, ?_⟩
  rw [h_real_eq, fracDist_add_int]
  exact hfrac_z

/-- **Coprime-Modulus / GCD-Extension Lemma**: if `d ≥ 2` divides all speeds except `w i₀`
and `Nat.Coprime (w i₀) d`, then any lonely time for the remaining `k` runners at gap
`δ ≤ (d - 1) / (2 * d)` extends to all `k + 1` runners at the same gap `δ`. -/
theorem gcd_extension_lonely {k : ℕ} (w : Fin (k + 1) → ℕ) (i₀ : Fin (k + 1))
    {d : ℕ} (hd : 2 ≤ d) (hdvd : ∀ i : Fin (k + 1), i ≠ i₀ → d ∣ w i)
    (hcop : Nat.Coprime (w i₀) d) {δ : ℝ} (hδ : δ ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)))
    (hrest : HasLonelyGap (fun j : Fin k => (w (i₀.succAbove j) : ℝ)) δ) :
    HasLonelyGap (fun i : Fin (k + 1) => (w i : ℝ)) δ := by
  obtain ⟨t₀, ht₀⟩ := hrest
  obtain ⟨m, _, hm⟩ :=
    exists_nat_lt_fracDist_add_mul_div_ge ((w i₀ : ℝ) * t₀) hd hcop
  let t : ℝ := t₀ + (m : ℝ) / (d : ℝ)
  refine ⟨t, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    have hmul : (w i : ℝ) * t = (w i : ℝ) * t₀ + (m : ℝ) * (w i : ℝ) / (d : ℝ) := by
      dsimp [t]; ring
    rw [hmul]
    exact le_trans hδ hm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨q, hq⟩ := hdvd (i₀.succAbove j) (Fin.succAbove_ne i₀ j)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_r : (w (i₀.succAbove j) : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hmul : (w (i₀.succAbove j) : ℝ) * t =
        (w (i₀.succAbove j) : ℝ) * t₀ + (((m * q : ℕ) : ℤ) : ℝ) := by
      dsimp [t]
      calc (w (i₀.succAbove j) : ℝ) * (t₀ + (m : ℝ) / (d : ℝ))
          = (w (i₀.succAbove j) : ℝ) * t₀ + (w (i₀.succAbove j) : ℝ) * ((m : ℝ) / (d : ℝ)) := by ring
        _ = (w (i₀.succAbove j) : ℝ) * t₀ + ((d : ℝ) * (q : ℝ)) * ((m : ℝ) / (d : ℝ)) := by rw [hq_r]
        _ = (w (i₀.succAbove j) : ℝ) * t₀ + (((m * q : ℕ) : ℤ) : ℝ) := by
          field_simp [hd_ne]; push_cast; ring
    rw [hmul, fracDist_add_int]
    exact ht₀ j

/-- **Minimal Counterexample Codimension-1 Coprime-GCD Exclusion**: for `k ≥ 3` (`n = k + 1 ≥ 4`
total runners, including the open regime `n ≥ 8`), if `w : Fin (k + 1) → ℕ` fails LRC at
`1 / (k + 2)` while its `k`-runner subconfiguration satisfies LRC at `1 / (k + 1)`, then no
`d ≥ 2` can divide all speeds except `w i₀` while being coprime to `w i₀`. -/
theorem minimal_counterexample_no_codim1_gcd {k : ℕ} (hk : 3 ≤ k) (w : Fin (k + 1) → ℕ)
    (hfail : ¬ HasLonelyGap (fun i : Fin (k + 1) => (w i : ℝ)) (1 / ((k + 2 : ℕ) : ℝ)))
    (i₀ : Fin (k + 1))
    (hsub : HasLonelyGap (fun j : Fin k => (w (i₀.succAbove j) : ℝ)) (1 / ((k + 1 : ℕ) : ℝ)))
    {d : ℕ} (hd : 2 ≤ d) (hdvd : ∀ i : Fin (k + 1), i ≠ i₀ → d ∣ w i) :
    ¬ Nat.Coprime (w i₀) d := by
  intro hcop
  have hδ_le : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_le_div_iff₀ hk2_pos (by positivity)]
    have hk2_eq : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [hk2_eq]
    nlinarith
  have hsub' : HasLonelyGap (fun j : Fin k => (w (i₀.succAbove j) : ℝ)) (1 / ((k + 2 : ℕ) : ℝ)) := by
    obtain ⟨t, ht⟩ := hsub
    refine ⟨t, fun j => le_trans ?_ (ht j)⟩
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ k + 2)
    exact one_div_le_one_div_of_le h1 h2
  exact hfail (gcd_extension_lonely w i₀ hd hdvd hcop hδ_le hsub')

end TruthMines.LonelyRunnerOpenRegime
