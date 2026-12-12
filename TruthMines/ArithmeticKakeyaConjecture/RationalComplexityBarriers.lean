import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.ArithmeticKakeyaConjecture.Defs

/-!
# Rational Complexity and Finite-Slope Lower-Bound Barriers

Formalizes two fundamental lower-bound barriers for the Katz–Tao Arithmetic Kakeya Conjecture:
1. **Finite-slope digit-splitting obstruction** (Hu, `arXiv:2609.05652` Proposition 2.8): for any
   finite slope set $T \subset \mathbb{Q}$ of cardinality $K \ge 2$, $\kappa(T) \ge K / (K - 1)$.
   In particular, no finite slope set can achieve $\kappa(T) = 1$, and singletons fail for every
   exponent.
2. **Tao's rational complexity injectivity barriers** (`arXiv:2511.15135` Theorem 1.3):
   - Coprime grid injectivity: $\pi_{a/b}$ is injective on $\{0, \dots, N-1\}^2$ for
     $N = \max(|a|, b)$.
   - Polynomial-height separation: any slope $s \notin P / P$ separates $P \times P$ injectively.
-/

set_option autoImplicit false

namespace TruthMines.ArithmeticKakeyaConjecture

section FiniteSlopeBarrier

/-- Base-$B$ evaluation $\sum_{r : \text{Fin } k} x(r) B^r$ is injective on `Fin k → Fin B` for
every $B \ge 1$. -/
theorem base_eval_injective (k B : ℕ) (hB : 0 < B) :
    Function.Injective (fun x : Fin k → Fin B => ∑ r : Fin k, (x r : ℕ) * B ^ (r : ℕ)) := by
  induction k with
  | zero =>
    intro x y _
    ext r
    exact r.elim0
  | succ k ih =>
    intro x y hxy
    dsimp only at hxy
    have hsplit : ∀ z : Fin (k + 1) → Fin B,
        (∑ r : Fin (k + 1), (z r : ℕ) * B ^ (r : ℕ)) =
          (z 0 : ℕ) + B * (∑ r : Fin k, (z r.succ : ℕ) * B ^ (r : ℕ)) := by
      intro z
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    rw [hsplit x, hsplit y] at hxy
    have hx0 : (x 0 : ℕ) < B := (x 0).isLt
    have hy0 : (y 0 : ℕ) < B := (y 0).isLt
    have hmod : (x 0 : ℕ) = (y 0 : ℕ) := by
      have h1 := congrArg (· % B) hxy
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] using h1
    have hdiv :
        (∑ r : Fin k, (x r.succ : ℕ) * B ^ (r : ℕ)) =
          (∑ r : Fin k, (y r.succ : ℕ) * B ^ (r : ℕ)) := by
      have h1 : B * (∑ r : Fin k, (x r.succ : ℕ) * B ^ (r : ℕ)) =
          B * (∑ r : Fin k, (y r.succ : ℕ) * B ^ (r : ℕ)) := by
        omega
      exact Nat.mul_left_cancel hB h1
    have htail : (fun r : Fin k => x r.succ) = (fun r : Fin k => y r.succ) := ih hdiv
    ext r
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · exact hmod
    · exact congrArg Fin.val (congrFun htail j)

/-- **Singleton-slope impossibility**: No singleton slope set $\{t\}$ admits any exponent
$\alpha \in \mathbb{R}$. -/
theorem admitsSlopeExponent_singleton_false (t : ℚ) (α : ℝ) :
    ¬ AdmitsSlopeExponent {t} α := by
  rintro ⟨_, C, hC, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans hC hN
    exact_mod_cast this
  let B : Finset ℚ := (Finset.range N).image (fun k : ℕ => (k : ℚ))
  have hBne : B.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hNpos, rfl⟩⟩
  have hBcard : B.card = N :=
    Finset.card_image_of_injective _ Nat.cast_injective |>.trans (Finset.card_range N)
  let G : Finset (ℚ × ℚ) := B.image (fun b => (-t * b, b))
  have hspec := card_image_slopeProj_fiber t B hBne
  rcases hspec with ⟨hG, hGcard, himgcard⟩
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos, hGcard, hBcard]
    exact hNpos
  rcases hbound G hG hGne with ⟨s, hs, hle⟩
  rw [Finset.mem_singleton] at hs
  rw [hs] at hle
  change (G.card : ℝ) ≤ C * ((G.image (slopeProj t)).card : ℝ) ^ α at hle
  rw [hGcard, hBcard, himgcard] at hle
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith

/-- **Finite-slope digit-splitting lower bound** (Proposition 2.8 of Hu, `arXiv:2609.05652`):
For every finite slope set $T \subset \mathbb{Q}$ with $|T| \ge 2$, any admissible exponent
$\alpha$ satisfies $\alpha \ge |T| / (|T| - 1)$. -/
theorem finite_slope_digit_splitting_barrier {T : Finset ℚ} {α : ℝ}
    (hTcard : 2 ≤ T.card) (hExp : AdmitsSlopeExponent T α) :
    (T.card : ℝ) / ((T.card : ℝ) - 1) ≤ α := by
  by_contra hlt
  push Not at hlt
  rcases hExp with ⟨_, C, hC, hbound⟩
  let K : ℕ := T.card
  have hK2 : 2 ≤ K := hTcard
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hdelta_pos : 0 < (K : ℝ) - ((K : ℝ) - 1) * α := by
    have hmul : ((K : ℝ) - 1) * α < ((K : ℝ) - 1) * ((K : ℝ) / ((K : ℝ) - 1)) :=
      mul_lt_mul_of_pos_left hlt hKm1_pos
    have hdiv : ((K : ℝ) - 1) * ((K : ℝ) / ((K : ℝ) - 1)) = (K : ℝ) :=
      mul_div_cancel₀ _ (ne_of_gt hKm1_pos)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdelta_pos
  let d : ℕ := n + 1
  have hd_pos : (0 : ℝ) < d := by positivity
  have h_inv_d : (1 : ℝ) / d < (K : ℝ) - ((K : ℝ) - 1) * α := by
    simpa [d] using hn
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let M : ℕ := max m 2
  have hM_gt_C : C < M := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 2)
  have hM2 : 2 ≤ M := le_max_right m 2
  let B : ℕ := M ^ d
  have hB2 : 2 ≤ B := by
    calc 2 ≤ M := hM2
      _ = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
  have hBpos : 0 < B := by omega
  let e : Fin K ≃ T := (T.equivFin).symm
  let tVec : Fin K → ℚ := fun r => (e r).1
  let bFun : (Fin K → Fin B) → ℚ :=
    fun x => ((∑ r : Fin K, (x r : ℕ) * B ^ (r : ℕ) : ℕ) : ℚ)
  let aFun : (Fin K → Fin B) → ℚ :=
    fun x => -∑ r : Fin K, tVec r * ((x r : ℕ) : ℚ) * ((B : ℚ) ^ (r : ℕ))
  let pts : (Fin K → Fin B) → ℚ × ℚ := fun x => (aFun x, bFun x)
  have hb_inj : Function.Injective bFun := by
    intro x y hxy
    have hnat : (∑ r : Fin K, (x r : ℕ) * B ^ (r : ℕ)) =
        (∑ r : Fin K, (y r : ℕ) * B ^ (r : ℕ)) := Nat.cast_injective hxy
    exact base_eval_injective K B hBpos hnat
  have hpts_inj : Function.Injective pts := by
    intro x y hxy
    exact hb_inj (Prod.mk.inj hxy).2
  let G : Finset (ℚ × ℚ) := Finset.univ.image pts
  have hG : IsArithmeticKakeyaGraph G := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨x₂, _, rfl⟩
    dsimp [inftyProj, pts] at heq
    rw [hb_inj heq]
  have hGcard : G.card = B ^ K := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos, hGcard]
    exact pow_pos hBpos K
  rcases hbound G hG hGne with ⟨t, htT, hcard_le⟩
  let j : Fin K := e.symm ⟨t, htT⟩
  have htj : tVec j = t := by
    simp [tVec, j]
  let drop : (Fin K → Fin B) → ({r : Fin K // r ≠ j} → Fin B) := fun x r => x r.1
  let projFromDrop : ({r : Fin K // r ≠ j} → Fin B) → ℚ :=
    fun y => ∑ r : {r : Fin K // r ≠ j}, (t - tVec r.1) * ((y r : ℕ) : ℚ) * ((B : ℚ) ^ (r.1 : ℕ))
  have hproj_eq : ∀ x : Fin K → Fin B, slopeProj t (pts x) = projFromDrop (drop x) := by
    intro x
    dsimp [slopeProj, pts, aFun, bFun, projFromDrop, drop]
    push_cast
    have hsum :
        -(∑ r : Fin K, tVec r * ((x r : ℕ) : ℚ) * (B : ℚ) ^ (r : ℕ)) +
          t * (∑ r : Fin K, ((x r : ℕ) : ℚ) * (B : ℚ) ^ (r : ℕ)) =
          ∑ r : Fin K, (t - tVec r) * ((x r : ℕ) : ℚ) * (B : ℚ) ^ (r : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    rw [hsum]
    have hzero : (t - tVec j) * ((x j : ℕ) : ℚ) * (B : ℚ) ^ (j : ℕ) = 0 := by
      rw [htj, sub_self, zero_mul, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hzero, zero_add]
    exact Finset.sum_subtype (Finset.univ.erase j) (p := (· ≠ j))
      (by intro r; simp [Finset.mem_erase])
      (fun r => (t - tVec r) * ((x r : ℕ) : ℚ) * (B : ℚ) ^ (r : ℕ))
  have himg_sub : G.image (slopeProj t) ⊆ Finset.univ.image projFromDrop := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    rw [hproj_eq x]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have himg_card_le : (G.image (slopeProj t)).card ≤ B ^ (K - 1) := by
    calc (G.image (slopeProj t)).card
        ≤ (Finset.univ.image projFromDrop).card := Finset.card_le_card himg_sub
      _ ≤ (Finset.univ : Finset ({r : Fin K // r ≠ j} → Fin B)).card := Finset.card_image_le
      _ = B ^ (Fintype.card {r : Fin K // r ≠ j}) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      _ = B ^ (K - 1) := by
          congr 1
          rw [Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq, Fintype.card_fin]
  have hB_posR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have himgR : ((G.image (slopeProj t)).card : ℝ) ≤ (B : ℝ) ^ ((K : ℝ) - 1) := by
    have hnatR : ((G.image (slopeProj t)).card : ℝ) ≤ ((B ^ (K - 1) : ℕ) : ℝ) := by
      exact_mod_cast himg_card_le
    refine le_trans hnatR ?_
    push_cast
    rw [← Real.rpow_natCast (B : ℝ) (K - 1)]
    have hKm1_eq : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      have : 1 ≤ K := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hKm1_eq]
  have halpha_nn : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    have himg_pos : (1 : ℝ) ≤ ((G.image (slopeProj t)).card : ℝ) := by
      exact_mod_cast (Finset.Nonempty.card_pos (hGne.image (slopeProj t)))
    have hrpow_le : ((G.image (slopeProj t)).card : ℝ) ^ α ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos himg_pos hneg.le
    have hGC : (B ^ K : ℝ) ≤ C := by
      have h1 : (G.card : ℝ) ≤ C * 1 := le_trans hcard_le (mul_le_mul_of_nonneg_left hrpow_le hC.le)
      rw [hGcard] at h1
      push_cast at h1
      linarith
    have hBK_ge : (M : ℝ) ≤ (B ^ K : ℝ) := by
      have hMK : M ≤ B ^ K := by
        calc M ≤ M ^ d := Nat.le_self_pow (Nat.succ_ne_zero n) M
          _ = B := rfl
          _ ≤ B ^ K := Nat.le_self_pow (by omega) B
      exact_mod_cast hMK
    linarith
  have hpow_le : ((G.image (slopeProj t)).card : ℝ) ^ α ≤ (B : ℝ) ^ (((K : ℝ) - 1) * α) := by
    calc ((G.image (slopeProj t)).card : ℝ) ^ α
        ≤ ((B : ℝ) ^ ((K : ℝ) - 1)) ^ α := Real.rpow_le_rpow (by positivity) himgR halpha_nn
      _ = (B : ℝ) ^ (((K : ℝ) - 1) * α) := (Real.rpow_mul hB_posR.le _ _).symm
  have hBK_le : (B : ℝ) ^ (K : ℝ) ≤ C * (B : ℝ) ^ (((K : ℝ) - 1) * α) := by
    have h1 : (G.card : ℝ) ≤ C * (B : ℝ) ^ (((K : ℝ) - 1) * α) :=
      le_trans hcard_le (mul_le_mul_of_nonneg_left hpow_le hC.le)
    rw [hGcard] at h1
    push_cast at h1
    rwa [← Real.rpow_natCast (B : ℝ) K] at h1
  have hBexp_gt : C < (B : ℝ) ^ ((K : ℝ) - ((K : ℝ) - 1) * α) := by
    have hMpos : (1 : ℝ) ≤ M := by
      have : 1 ≤ M := by omega
      exact_mod_cast this
    have hB_eq : (B : ℝ) = (M : ℝ) ^ (d : ℝ) := by
      simp [B, Real.rpow_natCast]
    have h1 : (M : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / d) := by
      rw [hB_eq, ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hd_pos),
        Real.rpow_one]
    have hB1 : (1 : ℝ) ≤ B := by
      have : 1 ≤ B := by omega
      exact_mod_cast this
    have h2 : (B : ℝ) ^ ((1 : ℝ) / d) ≤ (B : ℝ) ^ ((K : ℝ) - ((K : ℝ) - 1) * α) :=
      Real.rpow_le_rpow_of_exponent_le hB1 h_inv_d.le
    linarith
  have hmul_pos : 0 < (B : ℝ) ^ (((K : ℝ) - 1) * α) := Real.rpow_pos_of_pos hB_posR _
  have hsplit_exp : (B : ℝ) ^ (K : ℝ) =
      (B : ℝ) ^ ((K : ℝ) - ((K : ℝ) - 1) * α) * (B : ℝ) ^ (((K : ℝ) - 1) * α) := by
    rw [← Real.rpow_add hB_posR]
    congr 1
    ring
  rw [hsplit_exp] at hBK_le
  have hgt : C * (B : ℝ) ^ (((K : ℝ) - 1) * α) <
      (B : ℝ) ^ ((K : ℝ) - ((K : ℝ) - 1) * α) * (B : ℝ) ^ (((K : ℝ) - 1) * α) :=
    mul_lt_mul_of_pos_right hBexp_gt hmul_pos
  linarith

/-- **No finite slope set achieves exponent $1$**: For every finite slope set $T \subset \mathbb{Q}$,
`¬ AdmitsSlopeExponent T 1`. Thus the Katz–Tao Arithmetic Kakeya Conjecture genuinely requires
$|T(\varepsilon)| \to \infty$ as $\varepsilon \to 0^+$. -/
theorem no_finite_slope_exponent_one (T : Finset ℚ) :
    ¬ AdmitsSlopeExponent T 1 := by
  intro h
  rcases h.1 with ⟨t₀, ht₀⟩
  by_cases hcard : T.card = 1
  · rcases Finset.card_eq_one.mp hcard with ⟨t, rfl⟩
    exact admitsSlopeExponent_singleton_false t 1 h
  · have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t₀, ht₀⟩
    have hge2 : 2 ≤ T.card := by omega
    have hbd := finite_slope_digit_splitting_barrier hge2 h
    have hKm1_pos : (0 : ℝ) < (T.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ T.card := by exact_mod_cast hge2
      linarith
    have hmul : (T.card : ℝ) ≤ (T.card : ℝ) - 1 := by
      calc (T.card : ℝ) = ((T.card : ℝ) / ((T.card : ℝ) - 1)) * ((T.card : ℝ) - 1) :=
            (div_mul_cancel₀ _ (ne_of_gt hKm1_pos)).symm
        _ ≤ 1 * ((T.card : ℝ) - 1) := mul_le_mul_of_nonneg_right hbd hKm1_pos.le
        _ = (T.card : ℝ) - 1 := one_mul _
    linarith

end FiniteSlopeBarrier

section RationalComplexity

/-- **Tao's Coprime Grid Injectivity Barrier** (`arXiv:2511.15135`, Theorem 1.3(i)):
For coprime $a \in \mathbb{Z} \setminus \{0\}$ and $b \in \mathbb{N}$ ($b \ge 1$) with
$N = \max(|a|, b)$, the slope projection $\pi_{a/b}(x, y) = x + (a/b) y$ is injective on the
integer square $\{0, \dots, N-1\}^2 \subset \mathbb{Q}^2$. -/
theorem slopeProj_coprime_injOn_square {a : ℤ} {b : ℕ} (ha : a ≠ 0) (hb : 1 ≤ b)
    (hcop : Int.gcd a b = 1) :
    let N : ℕ := max a.natAbs b
    Function.Injective
      (fun p : Fin N × Fin N => slopeProj ((a : ℚ) / (b : ℚ)) ((p.1 : ℚ), (p.2 : ℚ))) := by
  intro N p₁ p₂ heq
  dsimp [slopeProj] at heq
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hq : ((p₁.1 : ℤ) - (p₂.1 : ℤ) : ℚ) * (b : ℚ) =
      (a : ℚ) * ((p₂.2 : ℤ) - (p₁.2 : ℤ) : ℚ) := by
    field_simp [hb0] at heq ⊢
    linear_combination heq
  have hz : ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (b : ℤ) = a * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) := by
    exact_mod_cast hq
  have hcop_ab : IsCoprime (b : ℤ) a := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    rw [Int.gcd_comm]
    exact hcop
  have hcop_ba : IsCoprime a (b : ℤ) := hcop_ab.symm
  have hdvd_y : (b : ℤ) ∣ ((p₂.2 : ℤ) - (p₁.2 : ℤ)) := by
    refine hcop_ab.dvd_of_dvd_mul_left ?_
    exact ⟨(p₁.1 : ℤ) - (p₂.1 : ℤ), by linear_combination -hz⟩
  have hdvd_x : a ∣ ((p₁.1 : ℤ) - (p₂.1 : ℤ)) := by
    refine hcop_ba.dvd_of_dvd_mul_right ?_
    exact ⟨(p₂.2 : ℤ) - (p₁.2 : ℤ), hz⟩
  have hN_cases : N = a.natAbs ∨ N = b := max_choice a.natAbs b
  rcases hN_cases with hN | hN
  · have hx_lt : ((p₁.1 : ℤ) - (p₂.1 : ℤ)).natAbs < a.natAbs := by
      have hp1 : (p₁.1 : ℕ) < a.natAbs := hN ▸ p₁.1.isLt
      have hp2 : (p₂.1 : ℕ) < a.natAbs := hN ▸ p₂.1.isLt
      omega
    have ha_dvd_nat : a.natAbs ∣ ((p₁.1 : ℤ) - (p₂.1 : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_x
    have hx_abs0 : ((p₁.1 : ℤ) - (p₂.1 : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt ha_dvd_nat hx_lt
    have hx_eq : (p₁.1 : ℤ) = (p₂.1 : ℤ) := by omega
    have hy_eq : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by
      have hmul : a * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = 0 := by
        rw [← hz, hx_eq, sub_self, zero_mul]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)).symm
    ext <;> omega
  · have hy_lt : ((p₂.2 : ℤ) - (p₁.2 : ℤ)).natAbs < b := by
      have hp1 : (p₁.2 : ℕ) < b := hN ▸ p₁.2.isLt
      have hp2 : (p₂.2 : ℕ) < b := hN ▸ p₂.2.isLt
      omega
    have hb_dvd_nat : b ∣ ((p₂.2 : ℤ) - (p₁.2 : ℤ)).natAbs := by
      exact Int.natCast_dvd.mp hdvd_y
    have hy_abs0 : ((p₂.2 : ℤ) - (p₁.2 : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hb_dvd_nat hy_lt
    have hy_eq : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by omega
    have hx_eq : (p₁.1 : ℤ) = (p₂.1 : ℤ) := by
      have hb_nz : (b : ℤ) ≠ 0 := by omega
      have hmul : ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (b : ℤ) = 0 := by
        rw [hz, hy_eq, sub_self, mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb_nz)
    ext <;> omega

/-- **Tao's Rational Complexity Separation Criterion** (`arXiv:2511.15135`, Theorem 1.3(ii)):
For any finite nonempty grid $P \subset \mathbb{Q}$, if $s \in \mathbb{Q}$ does not lie in the
difference-quotient set $\{(p_1 - p_2) / (q_2 - q_1) : p_1, p_2, q_1, q_2 \in P,\; q_1 \ne q_2\}$,
then $\pi_s$ is injective on $P \times P$ (so $|\pi_s(P \times P)| = |P|^2$). -/
theorem slopeProj_injective_of_not_mem_ratio_set (P : Finset ℚ) (s : ℚ)
    (hsep : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ q₁ ∈ P, ∀ q₂ ∈ P, q₁ ≠ q₂ →
      s ≠ (p₁ - p₂) / (q₂ - q₁)) :
    Set.InjOn (slopeProj s) ((P ×ˢ P : Finset (ℚ × ℚ)) : Set (ℚ × ℚ)) := by
  intro x hx y hy heq
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
  dsimp [slopeProj] at heq
  by_cases h2 : x.2 = y.2
  · have h1 : x.1 = y.1 := by linear_combination heq - s * h2
    exact Prod.ext h1 h2
  · exfalso
    have hdiff : s * (y.2 - x.2) = x.1 - y.1 := by linear_combination -heq
    have hne : y.2 - x.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have hs_eq : s = (x.1 - y.1) / (y.2 - x.2) := eq_div_of_mul_eq hne hdiff
    exact hsep x.1 hx1 y.1 hy1 x.2 hx2 y.2 hy2 h2 hs_eq

end RationalComplexity

end TruthMines.ArithmeticKakeyaConjecture
