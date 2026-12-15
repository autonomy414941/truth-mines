module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import TruthMines.TwinPrimeParityBarrier.QuarterRoughLiouvilleReduction

/-!
# Linnik Bilinear Dispersion and `ZMod M` Spectral Cancellation for Shifted Correlations

In the one-quarter roughness regime (`QuarterRoughLiouvilleReduction.lean` &
`PascadiQuarterRoughBudget.lean`), `TwinPrimeConjecture` reduces to obtaining any non-extremal
cancellation in the shifted Liouville sum $\sum_{p \in \mathcal{S}} \lambda(p + 2)$ below the
certified positive budget $|\mathcal{S}| - 2|\mathcal{S}_{\Omega=3}| > 0$. Likewise, in the
non-negative envelope signed split (`SignedPrimePowerBounds.lean`), prime-pair existence reduces to
bounding oscillatory shifted correlations.

This module establishes two load-bearing parity-breaking cancellation engines:

1. **Linnik Bilinear Dispersion & Off-Diagonal 2-Point Affine Liouville Reduction
   (`bilinearCorrelation_sq_le_diagonal_add_offDiagonal`,
    `bilinearShiftedLiouville_sq_le_of_bounded_weights`,
    `abs_bilinearShiftedLiouville_le_of_offDiagonal_saving`)**:
   Applies Cauchy–Schwarz in the `v` variable of any Type-II bilinear correlation
   $\sum_{u \in U} \sum_{v \in V} \alpha(u) \beta(v) f(u v)$ to separate the diagonal
   $u_1 = u_2$ (which saves a factor of $1 / |U|$ automatically) from off-diagonal 2-point
   correlations $u_1 \neq u_2$. Specializing to $f(n) = \lambda(n + h)$ (`liouvilleSign (n + h)`)
   proves that any saving $1 - \eta$ ($\eta \in (0, 1]$) on the off-diagonal Chowla-type sum
   $\sum_{u_1 \neq u_2} \alpha(u_1) \alpha(u_2) \sum_{v \in V} \lambda(u_1 v + h)\lambda(u_2 v + h)$
   yields the strict sub-trivial bound
   $\left|\sum_{u \in U} \sum_{v \in V} \alpha(u)\beta(v)\lambda(u v + h)\right|
   \le \sqrt{1 - \eta(1 - 1/|U|)}\,|U|\,|V| < |U|\,|V|$.

2. **Exact `ZMod M` Discrete Fourier Transform Plancherel & Major/Minor-Arc Spectral Bound
   (`sum_zmodExp_eq`, `zmodShiftedCorrelation_eq_dft`, `sum_normSq_zmodDFT_eq`,
    `norm_zmodShiftedCorrelation_sub_majorArc_le`)**:
   Embedding any finite window $[0, N + h]$ without wrap-around into `ZMod M` ($M > N + h$), proves
   exact character orthogonality, the exact shifted convolution Fourier identity, Plancherel's
   identity $\sum_\xi \|\widehat{a}(\xi)\|^2 = M \sum_x \|a(x)\|^2$, and the scale-exact
   major/minor-arc spectral bound
   $\left\|\sum_x a(x)\overline{b(x + h)} - \frac{1}{M}\sum_{\xi \in \mathcal{M}} \widehat{a}(\xi)
   \overline{\widehat{b}(\xi)} e(\xi h / M)\right\|
   \le \sqrt{\sum_x \|a(x)\|^2} \cdot \sqrt{\frac{1}{M}\sum_{\xi \notin \mathcal{M}} \|\widehat{b}(\xi)\|^2}$.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ComplexConjugate

/-! ### Part 1: Linnik Bilinear Dispersion & Off-Diagonal Affine Liouville Saving -/

/-- General Type-II bilinear multiplicative correlation `∑_{u ∈ U} ∑_{v ∈ V} α(u) β(v) f(u * v)`. -/
def bilinearCorrelation (U V : Finset ℕ) (α β f : ℕ → ℝ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ V, α u * β v * f (u * v)

/-- **Linnik Bilinear Cauchy–Schwarz Dispersion Decomposition**:
Separates the diagonal `u₁ = u₂` from off-diagonal pairs `u₂ ∈ U.erase u₁` after Cauchy–Schwarz
in `v ∈ V`. -/
theorem bilinearCorrelation_sq_le_diagonal_add_offDiagonal
    (U V : Finset ℕ) (α β f : ℕ → ℝ) :
    (bilinearCorrelation U V α β f) ^ 2 ≤
      (∑ v ∈ V, (β v) ^ 2) *
        ((∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) +
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁,
            α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v)) := by
  classical
  have hswap : bilinearCorrelation U V α β f =
      ∑ v ∈ V, β v * (∑ u ∈ U, α u * f (u * v)) := by
    unfold bilinearCorrelation
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hswap]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq V β (fun v => ∑ u ∈ U, α u * f (u * v))
  refine hcs.trans (le_of_eq ?_)
  congr 1
  have hexp : (∑ v ∈ V, (∑ u ∈ U, α u * f (u * v)) ^ 2) =
      ∑ u₁ ∈ U, ∑ u₂ ∈ U, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v) := by
    calc
      (∑ v ∈ V, (∑ u ∈ U, α u * f (u * v)) ^ 2)
          = ∑ v ∈ V, ∑ u₁ ∈ U, ∑ u₂ ∈ U, (α u₁ * f (u₁ * v)) * (α u₂ * f (u₂ * v)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₁ _ => Finset.mul_sum U _ _
      _ = ∑ u₁ ∈ U, ∑ v ∈ V, ∑ u₂ ∈ U, (α u₁ * f (u₁ * v)) * (α u₂ * f (u₂ * v)) :=
        Finset.sum_comm
      _ = ∑ u₁ ∈ U, ∑ u₂ ∈ U, ∑ v ∈ V, (α u₁ * f (u₁ * v)) * (α u₂ * f (u₂ * v)) :=
        Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
      _ = ∑ u₁ ∈ U, ∑ u₂ ∈ U, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v) := by
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
  rw [hexp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  rw [← Finset.add_sum_erase U _ hu₁]
  congr 1
  have hsq_u : ∑ v ∈ V, f (u₁ * v) * f (u₁ * v) = ∑ v ∈ V, (f (u₁ * v)) ^ 2 :=
    Finset.sum_congr rfl fun v _ => (sq _).symm
  rw [hsq_u]
  ring

lemma liouvilleSign_cast_sq (m : ℕ) : ((liouvilleSign m : ℝ)) ^ 2 = 1 := by
  unfold liouvilleSign
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Shifted-Liouville Type-II Dispersion Inequality**:
For `1`-bounded weights `|α(u)| ≤ 1`, `|β(v)| ≤ 1` and shift `h`, bounds the squared Type-II
shifted Liouville sum by the `1 / |U|`-saving diagonal `|U| |V|^2` plus the off-diagonal 2-point
affine Liouville correlation. -/
theorem bilinearShiftedLiouville_sq_le_of_bounded_weights
    (U V : Finset ℕ) (α β : ℕ → ℝ) (h : ℕ)
    (hα : ∀ u ∈ U, |α u| ≤ 1) (hβ : ∀ v ∈ V, |β v| ≤ 1) :
    (bilinearCorrelation U V α β (fun n => (liouvilleSign (n + h) : ℝ))) ^ 2 ≤
      (V.card : ℝ) *
        ((U.card : ℝ) * (V.card : ℝ) +
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁,
            α u₁ * α u₂ *
              ∑ v ∈ V, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ)) := by
  classical
  let f : ℕ → ℝ := fun n => (liouvilleSign (n + h) : ℝ)
  have hbase := bilinearCorrelation_sq_le_diagonal_add_offDiagonal U V α β f
  have hβ_sum : (∑ v ∈ V, (β v) ^ 2) ≤ (V.card : ℝ) := by
    calc
      (∑ v ∈ V, (β v) ^ 2) ≤ ∑ _v ∈ V, (1 : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hβ v hv)
      _ = (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiag : (∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) ≤
      (U.card : ℝ) * (V.card : ℝ) := by
    calc
      (∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2)
          = ∑ u ∈ U, (α u) ^ 2 * (V.card : ℝ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        calc
          (∑ v ∈ V, (f (u * v)) ^ 2) = ∑ _v ∈ V, (1 : ℝ) :=
            Finset.sum_congr rfl fun v _ => liouvilleSign_cast_sq (u * v + h)
          _ = (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _u ∈ U, 1 * (V.card : ℝ) := by
        refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hα u hu)
      _ = (U.card : ℝ) * (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, one_mul]
  have hinner_nn : 0 ≤ (∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) +
      ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v) := by
    -- Equals ∑_{v ∈ V} (∑_{u ∈ U} α u * f (u * v))^2 ≥ 0
    have heq : (∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) +
        (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v)) =
        ∑ v ∈ V, (∑ u ∈ U, α u * f (u * v)) ^ 2 := by
      symm
      calc
        (∑ v ∈ V, (∑ u ∈ U, α u * f (u * v)) ^ 2)
            = ∑ u₁ ∈ U, ∑ u₂ ∈ U, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v) := by
          calc
            (∑ v ∈ V, (∑ u ∈ U, α u * f (u * v)) ^ 2)
                = ∑ v ∈ V, ∑ u₁ ∈ U, ∑ u₂ ∈ U, (α u₁ * f (u₁ * v)) * (α u₂ * f (u₂ * v)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun u₁ _ => Finset.mul_sum U _ _
            _ = ∑ u₁ ∈ U, ∑ v ∈ V, ∑ u₂ ∈ U, (α u₁ * f (u₁ * v)) * (α u₂ * f (u₂ * v)) :=
              Finset.sum_comm
            _ = ∑ u₁ ∈ U, ∑ u₂ ∈ U, ∑ v ∈ V, (α u₁ * f (u₁ * v)) * (α u₂ * f (u₂ * v)) :=
              Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
            _ = ∑ u₁ ∈ U, ∑ u₂ ∈ U, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v) := by
              refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
        _ = (∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) +
              ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
          rw [← Finset.add_sum_erase U _ hu₁]
          congr 1
          have hsq_u : ∑ v ∈ V, f (u₁ * v) * f (u₁ * v) = ∑ v ∈ V, (f (u₁ * v)) ^ 2 :=
            Finset.sum_congr rfl fun v _ => (sq _).symm
          rw [hsq_u]
          ring
    rw [heq]
    exact Finset.sum_nonneg fun v _ => sq_nonneg _
  refine hbase.trans ?_
  calc
    (∑ v ∈ V, (β v) ^ 2) *
        ((∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) +
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v))
        ≤ (V.card : ℝ) *
          ((∑ u ∈ U, (α u) ^ 2 * ∑ v ∈ V, (f (u * v)) ^ 2) +
            ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v)) :=
      mul_le_mul_of_nonneg_right hβ_sum hinner_nn
    _ ≤ (V.card : ℝ) *
          ((U.card : ℝ) * (V.card : ℝ) +
            ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * ∑ v ∈ V, f (u₁ * v) * f (u₂ * v)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiag (le_refl _)) (Nat.cast_nonneg _)

/-- **Quantitative Sub-Trivial Shifted-Liouville Bound from Off-Diagonal Saving**:
When `|U| ≥ 2`, `|V| ≥ 1`, and the off-diagonal 2-point affine Liouville sum saves a fraction
`η ∈ (0, 1]` below `|U|(|U| - 1)|V|`, the Type-II shifted Liouville sum is strictly smaller than
the trivial bound `|U| |V|` by factor `√(1 - η(1 - 1/|U|)) < 1`. -/
theorem abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving
    (U V : Finset ℕ) (α β : ℕ → ℝ) (h : ℕ) {η : ℝ}
    (hU : 2 ≤ U.card) (hV : 1 ≤ V.card) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hα : ∀ u ∈ U, |α u| ≤ 1) (hβ : ∀ v ∈ V, |β v| ≤ 1)
    (hoff : (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁,
        α u₁ * α u₂ *
          ∑ v ∈ V, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ)) ≤
      (1 - η) * (U.card : ℝ) * ((U.card : ℝ) - 1) * (V.card : ℝ)) :
    |bilinearCorrelation U V α β (fun n => (liouvilleSign (n + h) : ℝ))| ≤
      Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ) ∧
    Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ) <
      (U.card : ℝ) * (V.card : ℝ) := by
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
  have hU2 : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU
  have hsq_le := bilinearShiftedLiouville_sq_le_of_bounded_weights U V α β h hα hβ
  have hrad_nn : 0 ≤ 1 - η * (1 - 1 / (U.card : ℝ)) := by
    have h1 : 1 - 1 / (U.card : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (U.card : ℝ) := by positivity
      linarith
    have h2 : 0 ≤ 1 - 1 / (U.card : ℝ) := by
      rw [sub_nonneg, div_le_one hU_pos]
      linarith
    nlinarith
  have hrad_lt1 : 1 - η * (1 - 1 / (U.card : ℝ)) < 1 := by
    have hpos : 0 < 1 - 1 / (U.card : ℝ) := by
      rw [sub_pos, div_lt_one hU_pos]
      linarith
    nlinarith
  have halg : (V.card : ℝ) *
      ((U.card : ℝ) * (V.card : ℝ) +
        (1 - η) * (U.card : ℝ) * ((U.card : ℝ) - 1) * (V.card : ℝ)) =
      (1 - η * (1 - 1 / (U.card : ℝ))) * ((U.card : ℝ) * (V.card : ℝ)) ^ 2 := by
    have hU_ne : (U.card : ℝ) ≠ 0 := hU_pos.ne'
    field_simp [hU_ne]
    ring
  have hcomb : (bilinearCorrelation U V α β (fun n => (liouvilleSign (n + h) : ℝ))) ^ 2 ≤
      (Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ)) ^ 2 := by
    calc
      (bilinearCorrelation U V α β (fun n => (liouvilleSign (n + h) : ℝ))) ^ 2
          ≤ (V.card : ℝ) *
              ((U.card : ℝ) * (V.card : ℝ) +
                (1 - η) * (U.card : ℝ) * ((U.card : ℝ) - 1) * (V.card : ℝ)) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hoff) hV_pos.le)
      _ = (1 - η * (1 - 1 / (U.card : ℝ))) * ((U.card : ℝ) * (V.card : ℝ)) ^ 2 := halg
      _ = (Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ)) ^ 2 := by
        rw [mul_assoc (Real.sqrt _), mul_pow (Real.sqrt _), Real.sq_sqrt hrad_nn]
  constructor
  · exact abs_le_of_sq_le_sq hcomb (by positivity)
  · have hsqrt_lt1 : Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) < 1 :=
      (Real.sqrt_lt_sqrt hrad_nn hrad_lt1).trans_eq Real.sqrt_one
    have hUV_pos : 0 < (U.card : ℝ) * (V.card : ℝ) := mul_pos hU_pos hV_pos
    calc
      Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ)
          = Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * ((U.card : ℝ) * (V.card : ℝ)) :=
        mul_assoc _ _ _
      _ < 1 * ((U.card : ℝ) * (V.card : ℝ)) :=
        mul_lt_mul_of_pos_right hsqrt_lt1 hUV_pos
      _ = (U.card : ℝ) * (V.card : ℝ) := one_mul _
/-- **Window Quarter-Rough Twin-Prime Existence from Type-II Bilinear Off-Diagonal Dispersion**:
Connects `abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving` directly to
`exists_twinPrime_inWindow_of_quarterRough_liouville_defect` when the shifted Liouville sum on
`siftedTwinCandidates z D N` (`N + 2 < z^4`) decomposes into a Type-II bilinear correlation on
`U × V` plus a remainder `E_rem` bounded below the net candidate-minus-triprime budget. -/
theorem exists_twinPrime_inWindow_of_bilinear_quarterRough_dispersion
    {z D N : ℕ} (hzD : z ≤ D) (hrough4 : N + 2 < z ^ 4)
    (U V : Finset ℕ) (α β : ℕ → ℝ) {η E_rem : ℝ}
    (hU : 2 ≤ U.card) (hV : 1 ≤ V.card) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hα : ∀ u ∈ U, |α u| ≤ 1) (hβ : ∀ v ∈ V, |β v| ≤ 1)
    (hoff : (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁,
        α u₁ * α u₂ *
          ∑ v ∈ V, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)) ≤
      (1 - η) * (U.card : ℝ) * ((U.card : ℝ) - 1) * (V.card : ℝ))
    (hdecomp : |((∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2) : ℤ) : ℝ) -
        bilinearCorrelation U V α β (fun n => (liouvilleSign (n + 2) : ℝ))| ≤ E_rem)
    (hbudget : Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ) + E_rem <
        ((siftedTwinCandidates z D N).card : ℝ) -
          2 * ((siftedTriprimeShifts z D N).card : ℝ)) :
    ∃ p ∈ Finset.Ioc D N, Nat.Prime p ∧ Nat.Prime (p + 2) := by
  have hbil := (abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving
    U V α β 2 hU hV hη0 hη1 hα hβ hoff).1
  have hsum_le : ((∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2) : ℤ) : ℝ) ≤
      Real.sqrt (1 - η * (1 - 1 / (U.card : ℝ))) * (U.card : ℝ) * (V.card : ℝ) + E_rem := by
    have h1 := (abs_le.mp hdecomp).2
    have h2 := le_abs_self (bilinearCorrelation U V α β (fun n => (liouvilleSign (n + 2) : ℝ)))
    linarith
  have hlt_real : ((∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2) : ℤ) : ℝ) <
      ((((siftedTwinCandidates z D N).card : ℤ) -
        2 * ((siftedTriprimeShifts z D N).card : ℤ) : ℤ) : ℝ) := by
    push_cast at hsum_le ⊢
    linarith
  exact exists_twinPrime_inWindow_of_quarterRough_liouville_defect hzD hrough4
    (by exact_mod_cast hlt_real)

/-- **Macro-Scale `twinSieveScale`-Calibrated Bilinear Dispersion Criterion for `TwinPrimeConjecture`**:
Requires the post-dispersion net margin (after subtracting both the bilinear off-diagonal bound and
the non-bilinear remainder `E_rem N`) to be at least `c₀ * twinSieveScale C₂ N` (`c₀ > 0`,
`β > 1 / 4`), ensuring genuine `N / (log N)^2`-scale dominance. -/
theorem twinPrimeConjecture_of_macroScale_bilinear_quarterRough
    {β_exp c₀ C₂ η : ℝ} (hβ_exp : 1 / 4 < β_exp) (hc₀ : 0 < c₀) (hC₂ : 0 < C₂)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (U V : ℕ → Finset ℕ) (α β : ℕ → ℕ → ℝ) (E_rem : ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      2 ≤ (U N).card ∧ 1 ≤ (V N).card ∧
      (∀ u ∈ U N, |α N u| ≤ 1) ∧ (∀ v ∈ V N, |β N v| ≤ 1) ∧
      (∑ u₁ ∈ U N, ∑ u₂ ∈ (U N).erase u₁,
        α N u₁ * α N u₂ *
          ∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)) ≤
        (1 - η) * ((U N).card : ℝ) * (((U N).card : ℝ) - 1) * ((V N).card : ℝ) ∧
      |((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ β_exp⌋₊ ⌊(N : ℝ) ^ β_exp⌋₊ N,
          liouvilleSign (p + 2) : ℤ) : ℝ) -
        bilinearCorrelation (U N) (V N) (α N) (β N) (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
          E_rem N ∧
      c₀ * twinSieveScale C₂ N ≤
        (((siftedTwinCandidates ⌊(N : ℝ) ^ β_exp⌋₊ ⌊(N : ℝ) ^ β_exp⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ β_exp⌋₊ ⌊(N : ℝ) ^ β_exp⌋₊ N).card : ℝ)) -
          (Real.sqrt (1 - η * (1 - 1 / ((U N).card : ℝ))) *
            ((U N).card : ℝ) * ((V N).card : ℝ) + E_rem N)) :
    TwinPrimeConjecture := by
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville hβ_exp hc₀ hC₂ ?_
  refine hfreq.mp (Filter.Eventually.of_forall fun N hN => ?_)
  rcases hN with ⟨hU, hV, hα, hβ, hoff, hdecomp, hscale⟩
  have hbil := (abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving
    (U N) (V N) (α N) (β N) 2 hU hV hη0 hη1 hα hβ hoff).1
  have h1 := (abs_le.mp hdecomp).2
  have h2 := le_abs_self (bilinearCorrelation (U N) (V N) (α N) (β N)
    (fun n => (liouvilleSign (n + 2) : ℝ)))
  linarith

/-! ### Part 2: Exact `ZMod M` Discrete Fourier Transform & Major/Minor-Arc Spectral Bound -/

/-- Canonical additive character `e(k / M) = exp(2πi k / M)` on `ZMod M`. -/
noncomputable def zmodExp (M : ℕ) (k : ZMod M) : ℂ :=
  Complex.exp (((2 * Real.pi * (k.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)

lemma zmodExp_zero (M : ℕ) : zmodExp M 0 = 1 := by
  unfold zmodExp
  simp

lemma zmodExp_add (M : ℕ) [NeZero M] (k₁ k₂ : ZMod M) :
    zmodExp M (k₁ + k₂) = zmodExp M k₁ * zmodExp M k₂ := by
  unfold zmodExp
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  let q : ℕ := (k₁.val + k₂.val) / M
  have hmod : (k₁ + k₂).val + M * q = k₁.val + k₂.val := by
    rw [ZMod.val_add]
    exact (Nat.mod_add_div (k₁.val + k₂.val) M)
  have hmod_real : ((k₁ + k₂).val : ℝ) + (M : ℝ) * (q : ℝ) = (k₁.val : ℝ) + (k₂.val : ℝ) := by
    exact_mod_cast hmod
  have harg : ((((2 * Real.pi * ((k₁ + k₂).val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) +
      (q : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) =
      ((((2 * Real.pi * (k₁.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) +
        ((((2 * Real.pi * (k₂.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    have hM_ne_r : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hdiv_r : 2 * Real.pi * ((k₁ + k₂).val : ℝ) / (M : ℝ) + (q : ℝ) * (2 * Real.pi) =
        2 * Real.pi * (k₁.val : ℝ) / (M : ℝ) + 2 * Real.pi * (k₂.val : ℝ) / (M : ℝ) := by
      field_simp [hM_ne_r]
      nlinarith [hmod_real]
    have hdiv_c : (2 * (Real.pi : ℂ) * ((k₁ + k₂).val : ℂ) / (M : ℂ) +
        (q : ℂ) * (2 * (Real.pi : ℂ))) =
        2 * (Real.pi : ℂ) * (k₁.val : ℂ) / (M : ℂ) +
          2 * (Real.pi : ℂ) * (k₂.val : ℂ) / (M : ℂ) := by
      exact_mod_cast hdiv_r
    calc
      2 * (Real.pi : ℂ) * ((k₁ + k₂).val : ℂ) / (M : ℂ) * Complex.I +
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = (2 * (Real.pi : ℂ) * ((k₁ + k₂).val : ℂ) / (M : ℂ) +
              (q : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
      _ = (2 * (Real.pi : ℂ) * (k₁.val : ℂ) / (M : ℂ) +
            2 * (Real.pi : ℂ) * (k₂.val : ℂ) / (M : ℂ)) * Complex.I := by rw [hdiv_c]
      _ = 2 * (Real.pi : ℂ) * (k₁.val : ℂ) / (M : ℂ) * Complex.I +
            2 * (Real.pi : ℂ) * (k₂.val : ℂ) / (M : ℂ) * Complex.I := by ring
  have hexp := congrArg Complex.exp harg
  rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
    Complex.exp_add] at hexp
  exact hexp

lemma norm_zmodExp (M : ℕ) (k : ZMod M) : ‖zmodExp M k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma conj_zmodExp (M : ℕ) [NeZero M] (k : ZMod M) :
    conj (zmodExp M k) = zmodExp M (-k) := by
  have hmul : zmodExp M k * zmodExp M (-k) = 1 := by
    rw [← zmodExp_add, add_neg_cancel, zmodExp_zero]
  have hnorm : zmodExp M k * conj (zmodExp M k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodExp, one_pow, Complex.ofReal_one]
  have hne : zmodExp M k ≠ 0 := fun h0 => by
    have := norm_zmodExp M k
    simp [h0] at this
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

lemma zmodExp_ne_one_of_ne_zero (M : ℕ) [NeZero M] {ξ : ZMod M} (hξ : ξ ≠ 0) :
    zmodExp M ξ ≠ 1 := by
  intro h1
  unfold zmodExp at h1
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_im, Complex.I_re, Complex.intCast_re,
    Complex.intCast_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul] at him
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hval_pos : 0 < ξ.val := by
    by_contra h0
    exact hξ ((ZMod.val_eq_zero ξ).mp (by omega))
  have hval_lt : ξ.val < M := ZMod.val_lt ξ
  have hn_eq : (n : ℝ) = (ξ.val : ℝ) / (M : ℝ) := by
    apply mul_right_cancel₀ hpi_pos.ne'
    have h1' : (ξ.val : ℝ) / (M : ℝ) * (2 * Real.pi) = 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) := by
      ring
    linarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by
    rw [hn_eq]
    exact div_pos (by exact_mod_cast hval_pos) hM_pos
  have hn_lt1_r : (n : ℝ) < 1 := by
    rw [hn_eq, div_lt_one hM_pos]
    exact_mod_cast hval_lt
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos_r
  have hn_lt1 : n < (1 : ℤ) := by exact_mod_cast hn_lt1_r
  omega

/-- **Exact Character Orthogonality on `ZMod M`**:
`∑_{x : ZMod M} e(ξ x / M)` equals `M` if `ξ = 0` and `0` otherwise. -/
theorem sum_zmodExp_eq (M : ℕ) [NeZero M] (ξ : ZMod M) :
    (∑ x : ZMod M, zmodExp M (ξ * x)) = if ξ = 0 then (M : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [zmodExp_zero, ZMod.card M]
  · simp only [hξ, ↓reduceIte]
    set S : ℂ := ∑ x : ZMod M, zmodExp M (ξ * x)
    have hshift : zmodExp M ξ * S = S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod M)) _ _ fun x => ?_
      dsimp
      rw [← zmodExp_add]
      congr 1
      ring
    have hsub : (zmodExp M ξ - 1) * S = 0 := by linear_combination hshift
    rcases mul_eq_zero.mp hsub with h1 | hS
    · exact absurd (sub_eq_zero.mp h1) (zmodExp_ne_one_of_ne_zero M hξ)
    · exact hS

/-- Discrete Fourier transform `f̂(ξ) = ∑_{x : ZMod M} f(x) e(-ξ x / M)` on `ZMod M`. -/
noncomputable def zmodDFT (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ x : ZMod M, f x * zmodExp M (-(ξ * x))

/-- **Exact Shifted Convolution Fourier Identity on `ZMod M`**:
`∑_{x} a(x) conj(b(x + h)) = (1 / M) ∑_{ξ} â(ξ) conj(b̂(ξ)) e(-ξ h / M)`. -/
theorem zmodShiftedCorrelation_eq_dft (M : ℕ) [NeZero M] (a b : ZMod M → ℂ) (h : ZMod M) :
    (∑ x : ZMod M, a x * conj (b (x + h))) =
      ((M : ℂ))⁻¹ *
        ∑ ξ : ZMod M, zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h)) := by
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  unfold zmodDFT
  have hrhs : (∑ ξ : ZMod M,
      (∑ x : ZMod M, a x * zmodExp M (-(ξ * x))) *
        conj (∑ y : ZMod M, b y * zmodExp M (-(ξ * y))) * zmodExp M (-(ξ * h))) =
      (M : ℂ) * ∑ x : ZMod M, a x * conj (b (x + h)) := by
    calc
      (∑ ξ : ZMod M,
          (∑ x : ZMod M, a x * zmodExp M (-(ξ * x))) *
            conj (∑ y : ZMod M, b y * zmodExp M (-(ξ * y))) * zmodExp M (-(ξ * h)))
          = ∑ ξ : ZMod M, ∑ x : ZMod M, ∑ y : ZMod M,
              a x * conj (b y) * zmodExp M ((y - (x + h)) * ξ) := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, conj_zmodExp, neg_neg]
        have hexp_prod : zmodExp M (-(ξ * x)) * zmodExp M (ξ * y) * zmodExp M (-(ξ * h)) =
            zmodExp M ((y - (x + h)) * ξ) := by
          rw [← zmodExp_add, ← zmodExp_add]
          congr 1
          ring
        calc
          a x * zmodExp M (-(ξ * x)) * (conj (b y) * zmodExp M (ξ * y)) * zmodExp M (-(ξ * h))
              = a x * conj (b y) *
                  (zmodExp M (-(ξ * x)) * zmodExp M (ξ * y) * zmodExp M (-(ξ * h))) := by ring
          _ = a x * conj (b y) * zmodExp M ((y - (x + h)) * ξ) := by rw [hexp_prod]
      _ = ∑ x : ZMod M, ∑ ξ : ZMod M, ∑ y : ZMod M,
            a x * conj (b y) * zmodExp M ((y - (x + h)) * ξ) := Finset.sum_comm
      _ = ∑ x : ZMod M, ∑ y : ZMod M,
            a x * conj (b y) * ∑ ξ : ZMod M, zmodExp M ((y - (x + h)) * ξ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = (M : ℂ) * ∑ x : ZMod M, a x * conj (b (x + h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinner : (∑ y : ZMod M,
            a x * conj (b y) * ∑ ξ : ZMod M, zmodExp M ((y - (x + h)) * ξ)) =
            ∑ y : ZMod M, if y = x + h then (M : ℂ) * (a x * conj (b y)) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sum_zmodExp_eq]
          simp only [sub_eq_zero]
          split_ifs
          · ring
          · ring
        rw [hinner, Finset.sum_ite_eq']
        simp
  rw [hrhs, inv_mul_cancel_left₀ hM_ne]

/-- **Exact Plancherel Identity on `ZMod M`**:
`∑_{ξ : ZMod M} ‖â(ξ)‖^2 = M * ∑_{x : ZMod M} ‖a(x)‖^2`. -/
theorem sum_normSq_zmodDFT_eq (M : ℕ) [NeZero M] (a : ZMod M → ℂ) :
    (∑ ξ : ZMod M, ‖zmodDFT M a ξ‖ ^ 2) = (M : ℝ) * ∑ x : ZMod M, ‖a x‖ ^ 2 := by
  have hid := zmodShiftedCorrelation_eq_dft M a a 0
  simp only [add_zero, mul_zero, neg_zero, zmodExp_zero, mul_one] at hid
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hid' : (M : ℂ) * (∑ x : ZMod M, a x * conj (a x)) =
      ∑ ξ : ZMod M, zmodDFT M a ξ * conj (zmodDFT M a ξ) := by
    rw [hid, mul_inv_cancel_left₀ hM_ne]
  have hre := congrArg Complex.re hid'
  have hconv : ∀ f : ZMod M → ℂ, (∑ u : ZMod M, f u * conj (f u)).re = ∑ u : ZMod M, ‖f u‖ ^ 2 := by
    intro f
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    hconv a, hconv (zmodDFT M a)] at hre
  exact hre.symm

/-- **Scale-Exact Major/Minor-Arc Spectral Cancellation Bound on `ZMod M`**:
For any major-arc subset `𝓜 ⊆ ZMod M`, the minor-arc remainder of the shifted correlation is
bounded by `√(∑_x ‖a(x)‖^2) * √((1 / M) ∑_{ξ ∉ 𝓜} ‖b̂(ξ)‖^2)` (with zero extra `√M` loss). -/
theorem norm_zmodShiftedCorrelation_sub_majorArc_le
    (M : ℕ) [NeZero M] (a b : ZMod M → ℂ) (h : ZMod M) (𝓜 : Finset (ZMod M)) :
    ‖(∑ x : ZMod M, a x * conj (b (x + h))) -
        ((M : ℂ))⁻¹ *
          ∑ ξ ∈ 𝓜, zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h))‖ ≤
      Real.sqrt (∑ x : ZMod M, ‖a x‖ ^ 2) *
        Real.sqrt (((M : ℝ))⁻¹ * ∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M b ξ‖ ^ 2) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [zmodShiftedCorrelation_eq_dft M a b h, ← mul_sub]
  have hsplit : (∑ ξ : ZMod M, zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h))) -
      (∑ ξ ∈ 𝓜, zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h))) =
      ∑ ξ ∈ Finset.univ \ 𝓜, zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h)) :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ 𝓜) |>.symm
  rw [hsplit, norm_mul, norm_inv, Complex.norm_natCast]
  have htri : ‖∑ ξ ∈ Finset.univ \ 𝓜,
      zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h))‖ ≤
      ∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M a ξ‖ * ‖zmodDFT M b ξ‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_zmodExp, mul_one]
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ 𝓜)
    (fun ξ => ‖zmodDFT M a ξ‖) (fun ξ => ‖zmodDFT M b ξ‖)
  have ha_sub : (∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M a ξ‖ ^ 2) ≤
      (M : ℝ) * ∑ x : ZMod M, ‖a x‖ ^ 2 := by
    rw [← sum_normSq_zmodDFT_eq M a]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hprod_le : ((M : ℝ)⁻¹ * ∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M a ξ‖ * ‖zmodDFT M b ξ‖) ^ 2 ≤
      (Real.sqrt (∑ x : ZMod M, ‖a x‖ ^ 2) *
        Real.sqrt (((M : ℝ))⁻¹ * ∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M b ξ‖ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hM_pos.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    calc
      ((M : ℝ)⁻¹) ^ 2 * (∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M a ξ‖ * ‖zmodDFT M b ξ‖) ^ 2
          ≤ ((M : ℝ)⁻¹) ^ 2 *
              ((∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M a ξ‖ ^ 2) *
                (∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M b ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg _)
      _ ≤ ((M : ℝ)⁻¹) ^ 2 *
            (((M : ℝ) * ∑ x : ZMod M, ‖a x‖ ^ 2) *
              (∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M b ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (sq_nonneg _)
      _ = (∑ x : ZMod M, ‖a x‖ ^ 2) *
            (((M : ℝ))⁻¹ * ∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M b ξ‖ ^ 2) := by
        have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
        field_simp [hM_ne]
  have h1 : (M : ℝ)⁻¹ *
      ‖∑ ξ ∈ Finset.univ \ 𝓜, zmodDFT M a ξ * conj (zmodDFT M b ξ) * zmodExp M (-(ξ * h))‖ ≤
      (M : ℝ)⁻¹ * ∑ ξ ∈ Finset.univ \ 𝓜, ‖zmodDFT M a ξ‖ * ‖zmodDFT M b ξ‖ :=
    mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hM_pos.le)
  exact h1.trans (abs_le_of_sq_le_sq' hprod_le (by positivity) |>.2)

end TruthMines.TwinPrimeParityBarrier
